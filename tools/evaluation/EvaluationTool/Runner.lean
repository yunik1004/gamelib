import EvaluationTool.Session
import EvaluationTool.Media

/-! Evaluate one input and replay saved observations offline. -/

namespace EvaluationTool
open Lean System Gamelib.Evaluation

structure Config where
  panel : Panel := []
  timeout : Nat := 120
  isolate : Bool := false
  excerpts : Option FilePath := none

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
  -- Create the private directory atomically. Never reuse a previous run.
  discard <| IO.Process.run {cmd := "mkdir", args := #["-m", "700", "--", path.toString]}

def evaluate (ask : Ask) (cfg : Config) (source artifact out : FilePath) : IO Report := do
  let req ← readRequest (← readJson source)
  checkPanel req cfg.panel
  ensure (cfg.timeout > 0) "Use a positive timeout"
  let ext := extension artifact
  let clip := Media.supports ext
  let suffix := if isImage ext || clip then ext else ".txt"
  let excerpts ← cfg.excerpts.mapM readJson
  let data ← load artifact (if clip then some Media.maxBytes else none)
  let isolated := cfg.isolate || excerpts.isSome
  newFolder out
  let folder := out / "round-0"
  IO.FS.createDir folder
  let file := folder / ("input" ++ suffix)
  IO.FS.writeBinFile file data
  let input ← prepare req file data cfg.timeout isolated excerpts
  let current ← bind req cfg.panel input
  if isolated then IO.FS.writeFile (folder / "isolate") ""
  if let some obj := excerpts then writeJson (folder / "excerpts.json") obj
  writeJson (folder / "source.json") (toJson req)
  writeJson (folder / "judges.json") (panelJson cfg.panel)
  writeJson (folder / "request.json") (toJson current)
  let batch ← collect ask current cfg.panel input cfg.timeout
  writeJson (folder / "evidence.json") (toJson batch)
  let report ← decide current input batch
  writeJson (folder / "report.json") (toJson report)
  return report

def replay (folder : FilePath) (timeout := 120) : IO (Request × Report) := do
  let source ← readRequest (← readJson (folder / "source.json"))
  let panel ← readPanel source (← readJson (folder / "judges.json"))
  let entries ← folder.readDir
  let [entry] := entries.toList.filter (·.fileName.startsWith "input.") |
    throw (IO.userError "Expected one saved input")
  let suffix := extension entry.path
  let clip := Media.supports suffix
  let data ← load entry.path (if clip then some Media.maxBytes else none)
  let isolated ← (folder / "isolate").pathExists
  let path := folder / "excerpts.json"
  let excerpts ← if ← path.pathExists then some <$> readJson path else pure none
  IO.FS.withTempDir fun temp => do
    let file := temp / entry.fileName
    if clip then IO.FS.writeBinFile file data
    let input ← prepare source file data timeout isolated excerpts
    if let some hashes := input.samples then
      let samples := entries.filter fun e => e.fileName.startsWith "sample-" && e.fileName.endsWith ".png"
      ensure (samples.size == input.images.size) "Saved frame count differs"
      for (name, hash) in (← IO.ofExcept hashes.getObj?).toList do
        ensure (toJson (← digest (folder / name)) == hash) s!"Saved sample differs: {name}"
    let current ← bind source panel input
    ensure (toJson current == (← readJson (folder / "request.json"))) "Revision mismatch"
    let batch ← IO.ofExcept (fromJson? (← readJson (folder / "evidence.json")))
    let report ← decide current input batch
    ensure (toJson report == (← readJson (folder / "report.json"))) "Saved report differs"
    return (current, report)

end EvaluationTool
