import EvaluationTool.Session
import EvaluationTool.Media

/-! Evaluate one input and replay saved observations offline. -/

namespace EvaluationTool
open Lean System Gamelib.Evaluation

structure Config where
  panel : Panel := []
  timeout : Nat := 120
  isolate : Bool := false
  strict : Bool := false
  quoteWords : Option (Nat × Nat) := none
  resume : Bool := false
  excerpts : Option FilePath := none

def checkQuoteWords (strict : Bool) (limits : Option (Nat × Nat)) : IO Unit := do
  if let some (lo, hi) := limits then
    ensure strict "Use --quote-words with --strict"
    ensure (0 < lo && lo ≤ hi) "Expected 1 ≤ MIN ≤ MAX for --quote-words"

private def isImage (s : String) := [".png", ".jpg", ".jpeg", ".webp"].contains s

private def extension (file : FilePath) : String :=
  "." ++ (file.extension.getD "").toLower

private def load (path : FilePath) (limit : Option Nat) : IO ByteArray := do
  let info ← path.metadata
  ensure (info.type == .file) "Expected a regular file"
  if let some n := limit then
    ensure (info.byteSize.toNat ≤ n) s!"Input exceeds {n} bytes"
  let data ← IO.FS.readBinFile path
  ensure (!data.isEmpty && limit.all (data.size ≤ ·)) "Invalid input size"
  return data

private def prepare (req : Request) (file : FilePath) (data : ByteArray) (timeout : Nat)
    (isolated : Bool) (excerpts : Option Json) : IO Input := do
  let suffix := extension file
  let input : Input := {data, suffix, isolate := isolated, excerpts}
  if suffix == ".txt" then
    let some text := String.fromUTF8? data | throw (IO.userError "Expected UTF-8 text")
    if let some obj := excerpts then
      ensure isolated "Excerpts require isolated questions"
      checkExcerpts req text obj
    return {input with text := some text}
  ensure excerpts.isNone "Excerpts require text"
  if isImage suffix then return {input with images := #[file]}
  ensure (Media.supports suffix) "Unsupported input format"
  let (summary, frames) ← Media.describe file timeout
  let measurements := file.withFileName "measurements.txt"
  IO.FS.writeFile measurements summary
  let hashes ← (measurements :: frames.toList).mapM fun path => do
    return (path.fileName.getD "", Json.str (← digest path))
  return {input with images := frames, text := some summary, samples := some (Json.mkObj hashes)}

private def newFolder (path : FilePath) : IO Unit := do
  if let some dir := path.parent then IO.FS.createDirAll dir
  -- Create the private directory atomically for a new run.
  discard <| IO.Process.run {cmd := "mkdir", args := #["-m", "700", "--", path.toString]}

abbrev Version := String → Nat → IO String

private def versionInfo (panel : Panel) (version : String → IO String) : IO Json := do
  let engines := (panel.map (·.2.1)).eraseDups
  let values ← engines.mapM fun engine => do
    let v ← version engine
    ensure (!isBlank v) "Missing CLI version"
    return (engine, v)
  return Json.mkObj (panel.map fun (id, engine, model) => (id, Json.mkObj [
    ("provider", engine), ("model", toJson model), ("version", toJson (values.lookup engine))]))

private def readVersions (folder : FilePath) (panel : Panel) : IO (Option Json) := do
  let path := folder / "versions.json"
  unless ← path.pathExists do return none
  let info ← readJson path
  let expected ← versionInfo panel fun engine => do
    let some (id, _) := panel.find? (·.2.1 == engine) | throw (IO.userError "Unknown provider")
    IO.ofExcept ((info.getObjValD id).getObjValAs? String "version")
  ensure (expected == info) "Invalid provider metadata"
  return some info

private def readRound (folder : FilePath) (timeout : Nat) : IO (Request × Input) := do
  let source ← readRequest (← readJson (folder / "source.json"))
  let panel ← readPanel source (← readJson (folder / "judges.json"))
  let versions ← readVersions folder panel
  let entries ← folder.readDir
  let [entry] := entries.toList.filter (·.fileName.startsWith "input.") |
    throw (IO.userError "Expected one saved input")
  let suffix := extension entry.path
  let clip := Media.supports suffix
  let data ← load entry.path (if clip then some Media.maxBytes else none)
  let isolated ← (folder / "isolate").pathExists
  let strict ← (folder / "strict").pathExists
  ensure (!strict || suffix == ".txt") "Strict citations require text"
  let limits := folder / "quote-words.json"
  let quoteWords ← if ← limits.pathExists then do
    let value ← readJson limits
    let bounds : Nat × Nat ← IO.ofExcept (fromJson? value)
    ensure (value == toJson bounds) "Invalid saved word limits"
    pure (some bounds)
  else pure none
  checkQuoteWords strict quoteWords
  let path := folder / "excerpts.json"
  let excerpts ← if ← path.pathExists then some <$> readJson path else pure none
  IO.FS.withTempDir fun temp => do
    let file := temp / entry.fileName
    if clip then IO.FS.writeBinFile file data
    let raw ← prepare source file data timeout isolated excerpts
    let input := {raw with
      versions, strict, quoteWords, images := raw.images.map fun p => folder / p.fileName.getD ""}
    if let some hashes := input.samples then
      let samples := entries.filter fun e => e.fileName.startsWith "sample-" && e.fileName.endsWith ".png"
      ensure (samples.size == input.images.size) "Saved frame count differs"
      for (name, hash) in (← IO.ofExcept hashes.getObj?).toList do
        ensure (toJson (← digest (folder / name)) == hash) s!"Saved sample differs: {name}"
    let current ← bind source panel input
    ensure (toJson current == (← readJson (folder / "request.json"))) "Revision mismatch"
    return (current, input)

private def readReport (folder : FilePath) (current : Request) (input : Input) : IO Report := do
  let batch ← IO.ofExcept (fromJson? (← readJson (folder / "evidence.json")))
  let report ← decide current input batch
  ensure (toJson report == (← readJson (folder / "report.json"))) "Saved report differs"
  return report

def replay (folder : FilePath) (timeout := 120) : IO (Request × Report) := do
  let (current, input) ← readRound folder timeout
  return (current, ← readReport folder current input)

-- A stopped process can leave a temporary file. Only a rename publishes a complete answer.
private def publish (file : FilePath) (value : Json) : IO Unit := do
  let tmp := file.withExtension s!"{← IO.rand 0 0xffffffffffffffff}.tmp"
  IO.FS.withFile tmp .writeNew fun handle => do
    handle.putStr (value.compress ++ "\n")
    handle.flush
  IO.FS.rename tmp file

private def collectSaved (folder : FilePath) (ask : Ask) (current : Request) (cfg : Config)
    (input : Input) : IO (List Evidence) := do
  let keys := current.criteria.map (·.key)
  let slot := fun id key =>
    folder / s!"{current.policy.evaluators.idxOf id}-{keys.idxOf key}.json"
  let wrap := fun id key (send : Ask) engine prompt schema model timeout images => do
    let file := slot id key
    if ← file.pathExists then
      ensure ((← file.symlinkMetadata).type == .file) "Expected a regular checkpoint file"
      readJson file
    else send engine prompt schema model timeout images
  let save := fun id key answer => do
    let file := slot id key
    unless ← file.pathExists do publish file answer
  collect ask current cfg.panel input cfg.timeout wrap save

private def finish (folder : FilePath) (ask : Ask) (cfg : Config) (current : Request)
    (input : Input) : IO Report := do
  if ← (folder / "report.json").pathExists then return ← readReport folder current input
  let batch ← if cfg.resume then collectSaved (folder / "checkpoints") ask current cfg input
    else collect ask current cfg.panel input cfg.timeout
  let report ← decide current input batch
  publish (folder / "evidence.json") (toJson batch)
  publish (folder / "report.json") (toJson report)
  return report

def evaluate (ask : Ask) (cfg : Config) (source artifact out : FilePath)
    (version : Version := fun _ _ => pure "injected") : IO Report := do
  let req ← readRequest (← readJson source)
  checkPanel req cfg.panel
  ensure (cfg.timeout > 0) "Use a positive timeout"
  checkQuoteWords cfg.strict cfg.quoteWords
  let ext := extension artifact
  let clip := Media.supports ext
  let suffix := if isImage ext || clip then ext else ".txt"
  ensure (!cfg.strict || suffix == ".txt") "Strict citations require text"
  let excerpts ← cfg.excerpts.mapM readJson
  let data ← load artifact (if clip then some Media.maxBytes else none)
  let isolated := cfg.isolate || excerpts.isSome
  let folder := out / "round-0"
  let cache := folder / "checkpoints"
  let existing ← out.pathExists
  if existing then
    ensure cfg.resume "Use a new output directory"
    for path in [out, folder, cache] do
      ensure ((← path.symlinkMetadata).type == .dir) "Expected a checkpoint directory"
  let versions ← versionInfo cfg.panel (version · cfg.timeout)
  let (current, input) ← if existing then do
    let (current, input) ← readRound folder cfg.timeout
    let expected ← bind req cfg.panel {input with
      data, suffix, isolate := isolated,
      excerpts, versions := some versions, strict := cfg.strict, quoteWords := cfg.quoteWords}
    ensure (current == expected) "Checkpoint inputs or provider versions differ"
    pure (current, input)
  else do
    newFolder out
    IO.FS.createDir folder
    let file := folder / ("input" ++ suffix)
    IO.FS.writeBinFile file data
    let raw ← prepare req file data cfg.timeout isolated excerpts
    let input := {raw with versions := some versions, strict := cfg.strict, quoteWords := cfg.quoteWords}
    let current ← bind req cfg.panel input
    if isolated then IO.FS.writeFile (folder / "isolate") ""
    if cfg.strict then IO.FS.writeFile (folder / "strict") ""
    if let some bounds := cfg.quoteWords then writeJson (folder / "quote-words.json") (toJson bounds)
    if let some obj := excerpts then writeJson (folder / "excerpts.json") obj
    writeJson (folder / "source.json") (toJson req)
    writeJson (folder / "judges.json") (panelJson cfg.panel)
    writeJson (folder / "versions.json") versions
    writeJson (folder / "request.json") (toJson current)
    if cfg.resume then IO.FS.createDir cache
    pure (current, input)
  IO.FS.withFile (folder / "request.json") .read fun lock => do
    ensure (← lock.tryLock) "Evaluation in progress"
    try finish folder ask cfg current input finally lock.unlock

end EvaluationTool
