import EvaluationTool.Runner
import EvaluationTool.Compare

/-! Check text and image observations with local substitutes. -/

namespace Tests.Workflow
open EvaluationTool Gamelib.Evaluation Lean System

private def initial := "The sword is red. Private note. The grip is left."
private def revised := "The sword is blue. Private note. The grip is left."
private def request : Request :=
  ⟨"loadout", "v1", "blade.txt",
    [⟨"color", "Blade hue?", ["red", "blue"], ["blue"]⟩,
     ⟨"hand", "Which hand?", ["left", "right"], ["left"]⟩], ⟨["one","two"], 2⟩⟩
private def basic : Config :=
  {panel := [("one","codex",none), ("two","claude",none)]}

private def reject (action : IO α) (reason : String) : IO Unit := do
  try
    discard action
  catch err =>
    ensure (err.toString.contains reason) s!"Unexpected error: {err}"
    return
  throw (IO.userError s!"Expected rejection: {reason}")

private structure Mock where
  isolated : Bool := false
  excerpts : Bool := false
  change : Evidence → Evidence := id

private def respond (calls : IO.Ref (List String)) (mock : Mock) : Ask :=
    fun engine prompt schema model timeout images => do
  ensure (images.isEmpty && timeout == 120) "Unexpected request options"
  let payload ← parseJson ((prompt.splitOn "\n").getLast?.getD "")
  let text ← IO.ofExcept (payload.getObjValAs? String "text")
  ensure model.isNone "Unexpected model"
  ensure (!prompt.contains "\"accepted\"" && !prompt.contains "\"minVotes\"" &&
    !schema.compress.contains "\"accepted\"") "Observer saw private policy"
  let task := payload.getObjValD "task"
  let voter ← IO.ofExcept (task.getObjValAs? String "evaluator")
  let revision ← IO.ofExcept (task.getObjValAs? String "revision")
  let criteria ← IO.ofExcept ((task.getObjValD "criteria").getArr?)
  ensure (voter == (if engine == "codex" then "one" else "two")) "Unexpected judge"
  ensure (criteria.size == (if mock.isolated then 1 else 2)) "Unexpected number of questions"
  calls.modify (· ++ [voter])
  let mut observations := []
  for criterion in criteria do
    let key ← IO.ofExcept (criterion.getObjValAs? String "key")
    let color := key == "color"
    let word := if color then (if text.contains "blue" then "blue" else "red") else "left"
    if mock.isolated then
      ensure (!prompt.contains (if color then "Which hand?" else "Blade hue?")) "Question leaked"
      ensure (!schema.compress.contains (if color then "right" else "blue")) "Choice leaked"
    if mock.excerpts then
      ensure (text == (if color then "The sword is red." else "The grip is left.")) "Wrong excerpt"
      ensure (!prompt.contains "Private note") "Full text leaked"
    observations := observations ++ [Observation.mk key .observed word "Visible word." word]
  return toJson (mock.change ⟨request.requestId, revision, request.artifact, voter, observations⟩)

private def evaluateAt (dir : FilePath) (name : String) (cfg : Config) (mock : Mock)
    (expected : List String) (sourceText := initial) : IO Report := do
  let calls ← IO.mkRef []
  let report ← evaluate (respond calls mock) cfg (dir / "source") (dir / "blade.txt") (dir / name)
  ensure ((← calls.get) == expected) s!"Wrong call sequence for {name}"
  ensure ((← IO.FS.readFile (dir / "blade.txt")) == sourceText) "The source changed"
  ensure ((← (dir / name).readDir).size == 1) "Expected one round"
  return report

private def textCases (dir : FilePath) : IO Unit := do
  let failed ← evaluateAt dir "red" basic {} ["one","two"]
  let first := dir / "red" / "round-0"
  ensure (failed.verdict == .failed && (← replay first).2 == failed) "Expected a failed round"
  IO.FS.writeFile (dir / "blade.txt") revised
  let passed ← evaluateAt dir "blue" basic {} ["one","two"] revised
  let second := dir / "blue" / "round-0"
  ensure (passed.verdict == .passed && passed.revision != failed.revision &&
    (← replay second).2 == passed) "A new input needs a new verdict and revision"
  ensure ((← IO.FS.readFile (first / "input.txt")) == initial &&
    (← IO.FS.readFile (second / "input.txt")) == revised) "Unexpected round files"
  IO.FS.writeFile (second / "input.txt") initial
  reject (replay second) "Revision mismatch"
  writeJson (first / "report.json") (toJson passed)
  reject (replay first) "Saved report differs"
  IO.FS.writeFile (dir / "blade.txt") initial

-- A one-pixel RGB PNG with a red sample.
private def pixel := ByteArray.mk #[
  137,80,78,71,13,10,26,10,0,0,0,13,73,72,68,82,0,0,0,1,
  0,0,0,1,8,2,0,0,0,144,119,83,222,0,0,0,12,73,68,65,
  84,120,156,99,248,207,192,0,0,3,1,1,0,201,254,146,239,0,0,0,
  0,73,69,78,68,174,66,96,130]

private def imageCase (dir : FilePath) : IO Unit := do
  let file := dir / "pixel.PNG"
  let out := dir / "image"
  let folder := out / "round-0"
  let source := dir / "image-request"
  let req := {request with artifact := "pixel.PNG", criteria := request.criteria.take 1}
  writeJson source (toJson req)
  IO.FS.writeBinFile file pixel
  let calls ← IO.mkRef []
  let ask : Ask := fun engine prompt _ _ _ images => do
    calls.modify (· ++ [engine])
    ensure (images == #[folder / "input.png"] && (← IO.FS.readBinFile images[0]!) == pixel)
      "The observer did not receive the original PNG"
    let payload ← parseJson ((prompt.splitOn "\n").getLast?.getD "")
    let task := payload.getObjValD "task"
    let revision ← IO.ofExcept (task.getObjValAs? String "revision")
    let voter ← IO.ofExcept (task.getObjValAs? String "evaluator")
    return toJson (Evidence.mk req.requestId revision req.artifact voter
      [⟨"color", .observed, "red", "The pixel is red.", "Center"⟩])
  reject (evaluate ask {basic with strict := true} source file out) "Strict citations require text"
  let result ← evaluate ask basic source file out
  ensure (result.verdict == .failed && (← replay folder).2 == result) "Expected a failed PNG round"
  ensure ((← calls.get) == ["codex","claude"] && (← out.readDir).size == 1)
    "A failed image caused extra calls or rounds"
  ensure ((← IO.FS.readBinFile file) == pixel && (← IO.FS.readBinFile (folder / "input.png")) == pixel)
    "A failed image changed the input bytes"

private def scopes (dir : FilePath) : IO Unit := do
  let isolated := {basic with isolate := true}
  let calls := ["one","one","two","two"]
  let full ← evaluateAt dir "all" basic {} ["one", "two"]
  let single ← evaluateAt dir "single" isolated {isolated := true} calls
  ensure (single.revision != full.revision && single.results == full.results)
    "Isolation must affect the revision and keep both answers"
  let path := dir / "scopes.json"
  let cfg := {basic with excerpts := some path}
  let mock : Mock := {isolated := true, excerpts := true}
  writeJson path (Json.mkObj [("color","The sword is red."),("hand","The grip is left.")])
  let limited ← evaluateAt dir "limited" cfg mock calls
  let folder := dir / "limited" / "round-0"
  ensure (limited.revision != single.revision && (← replay folder).2 == limited) "Excerpt replay failed"
  let cross := fun (ev : Evidence) => {ev with observations := ev.observations.map fun row =>
    {row with reference := if row.key == "color" then "left" else "red"}}
  let callsMade ← IO.mkRef []
  let invalid := respond callsMade {mock with change := cross}
  reject (evaluate invalid cfg (dir / "source") (dir / "blade.txt") (dir / "cross")) "Invalid quote"
  ensure ((← callsMade.get) == ["one"]) "A bad citation triggered another provider call"
  let evidence : List Evidence ← IO.ofExcept (fromJson? (← readJson (folder / "evidence.json")))
  writeJson (folder / "evidence.json") (toJson (evidence.map cross))
  reject (replay folder) "Invalid quote"
  IO.FS.removeFile (folder / "isolate")
  reject (replay folder) "Excerpts require isolated questions"
  writeJson path (Json.mkObj [("color","Absent"),("hand","left")])
  reject (evaluateAt dir "absent" cfg mock []) "Invalid excerpt"
  let space := String.singleton (Char.ofNat 0x3000)
  reject (endpoint ("codex:" ++ space)) "Invalid model"
  let judges := panelJson [("one", "codex", some space), ("two", "claude", none)]
  reject (readPanel request judges) "Invalid saved judge"
  let blank := Json.mkObj [("color", toJson space), ("hand", "left")]
  reject (checkExcerpts request (initial ++ space) blank) "Invalid excerpt"

private def badResponses (dir : FilePath) : IO Unit := do
  let uncertain ← evaluateAt dir "uncertain" basic {change := fun ev =>
    {ev with observations := ev.observations.map fun o =>
      {o with status := .uncertain, value := "", reference := ""}}} ["one","two"]
  ensure (uncertain.verdict == .inconclusive) "Expected inconclusive observations"
  reject (evaluateAt dir "wrong" basic {change := fun ev =>
    {ev with evaluator := "two"}} []) "Evaluator mismatch"
  reject (evaluateAt dir "stale" basic {change := fun ev =>
    {ev with revision := "v0"}} []) "revision mismatch"
  reject (evaluateAt dir "duplicate" basic {change := fun ev =>
    {ev with observations := ev.observations ++ ev.observations}} []) "duplicate observation"
  reject (evaluateAt dir "judges" {basic with panel := [("one","codex",none),("two","codex",none)]}
    {} []) "Duplicate provider"
  reject (evaluateAt dir "time" {basic with timeout := 0} {} []) "positive timeout"
  IO.FS.writeBinFile (dir / "blade.txt") (ByteArray.mk #[255])
  reject (evaluateAt dir "invalid" basic {} []) "Expected UTF-8"

private def resumeCase (dir : FilePath) (isolated : Bool) : IO Unit := do
  let cfg := {basic with isolate := isolated, resume := true, strict := true}
  let source := dir / "source"
  let artifact := dir / "blade.txt"
  let out := dir / (if isolated then "parts" else "whole")
  let round := out / "round-0"
  let cache := round / "checkpoints"
  let slot := cache / "0-0.json"
  let calls ← IO.mkRef []
  let mock := respond calls {isolated}
  let broken : Ask := fun engine prompt schema model timeout images => do
    let answer ← mock engine prompt schema model timeout images
    if (← calls.get).length == 2 then
      let ev : Evidence ← IO.ofExcept (fromJson? answer)
      return toJson {ev with observations := ev.observations.map fun (o : Observation) => {o with reference := "."}}
    return answer
  let version : Version := fun engine _ => pure (engine ++ " 1")
  let upgrade : Version := fun engine _ => pure (engine ++ " 2")
  reject (evaluate broken cfg source artifact out version) "Invalid strict citation"
  ensure ((← cache.readDir).size == 1 && (← slot.pathExists)) "Expected only one validated call"
  let saved ← readJson slot
  let metadata ← readJson (round / "versions.json")
  ensure (metadata.getObjValD "one" == Json.mkObj [
    ("version","codex 1"), ("provider","codex"), ("model",.null)]) "Missing provider metadata"
  calls.set []
  let run := fun config => evaluate mock config source artifact out version
  reject (run {cfg with resume := false}) "new output"
  reject (run {cfg with strict := false}) "Checkpoint inputs"
  reject (run {cfg with quoteWords := some (1,2)}) "Checkpoint inputs"
  reject (run {cfg with isolate := !isolated}) "Checkpoint inputs"
  reject (run {cfg with panel := [("one","codex",some "fixed"), ("two","claude",none)]})
    "Checkpoint inputs"
  reject (evaluate mock cfg source artifact out upgrade) "Checkpoint inputs"
  IO.FS.writeFile artifact revised
  reject (run cfg) "Checkpoint inputs"
  IO.FS.writeFile artifact initial
  writeJson source (toJson {request with revision := "changed"})
  reject (run cfg) "Checkpoint inputs"
  writeJson source (toJson request)
  writeJson slot (saved.setObjVal! "evaluator" "two")
  reject (run cfg) "Evaluator mismatch"
  let ev : Evidence ← IO.ofExcept (fromJson? saved)
  writeJson slot (toJson {ev with observations := ev.observations.map fun (o : Observation) => {o with reference := "."}})
  reject (run cfg) "Invalid strict citation"
  writeJson slot saved
  ensure (← calls.get).isEmpty "Invalid checkpoints caused new calls"
  let report ← run cfg
  ensure ((← calls.get) == (if isolated then ["one","two","two"] else ["two"]))
    "Resume repeated a validated call or omitted a failed call"
  calls.set []
  ensure ((← replay round).2 == report && (← run cfg) == report && (← calls.get).isEmpty)
    "Completed round called a provider"
  let other := dir / (if isolated then "upgrade-parts" else "upgrade-whole")
  let changed ← evaluate mock cfg source artifact other upgrade
  ensure (report.results == changed.results && report.revision != changed.revision)
    "A CLI version change must change the revision"
  reject (compareRounds (fun path => replay path) [round, other / "round-0"] none) "CLI versions"
  IO.FS.removeFile (round / "versions.json")
  reject (replay round) "Revision mismatch"

private def wordLimits (dir : FilePath) : IO Unit := do
  let cfg := {basic with strict := true, quoteWords := some (2,3), resume := true}
  let source := dir / "source"
  let artifact := dir / "blade.txt"
  let out := dir / "words"
  let round := out / "round-0"
  let file := round / "quote-words.json"
  let calls ← IO.mkRef []
  let cite := fun (color : String) => respond calls {change := fun ev =>
    {ev with observations := ev.observations.map fun o =>
      {o with reference := if o.key == "color" then color else "grip is left."}}}
  let valid : Ask := fun engine prompt schema model timeout images => do
    ensure (prompt.contains "2 to 3 whitespace-separated words") "Missing word limits in prompt"
    cite "is red." engine prompt schema model timeout images
  reject (evaluate valid {cfg with strict := false} source artifact out) "with --strict"
  reject (evaluate valid {cfg with quoteWords := some (0,2)} source artifact out) "MIN"
  reject (evaluate (cite "red.") cfg source artifact out) "Quote length outside"
  reject (evaluate (cite "The sword is red.") cfg source artifact out) "Quote length outside"
  ensure ((← calls.get) == ["one","one"] && (← (round / "checkpoints").readDir).isEmpty)
    "Invalid citations triggered retries or saved checkpoints"
  let report ← evaluate valid cfg source artifact out
  ensure ((← calls.get) == ["one","one","one","two"] && (← replay round).2 == report &&
    (← readJson file) == toJson (2,3)) "Expected inclusive word limits and replay"
  reject (evaluate valid {cfg with quoteWords := none} source artifact out) "Checkpoint inputs"
  writeJson file (toJson (3,2))
  reject (replay round) "MIN"
  writeJson file (toJson (1,4))
  reject (replay round) "Revision mismatch"
  IO.FS.removeFile file
  reject (replay round) "Revision mismatch"

private def interruptedExcerpts (dir : FilePath) : IO Unit := do
  let source := dir / "source"
  let artifact := dir / "blade.txt"
  let out := dir / "interrupted"
  let path := dir / "passages.json"
  let passages := Json.mkObj [("color","The sword is red."),("hand","The grip is left.")]
  writeJson path passages
  let cfg := {basic with resume := true, excerpts := some path}
  let calls ← IO.mkRef []
  let mock := respond calls {isolated := true, excerpts := true}
  let interrupted : Ask := fun engine prompt schema model timeout images => do
    if (← calls.get).length == 3 then throw (IO.userError "Interrupted")
    mock engine prompt schema model timeout images
  reject (evaluate interrupted cfg source artifact out) "Interrupted"
  calls.set []
  writeJson path (passages.setObjVal! "hand" "left")
  reject (evaluate mock cfg source artifact out) "Checkpoint inputs"
  writeJson path passages
  let report ← evaluate mock cfg source artifact out
  ensure ((← calls.get) == ["two"] && (← replay (out / "round-0")).2 == report)
    "Expected only the last excerpt to require a new call"

private def modelSelection (dir : FilePath) : IO Unit := do
  let cfg := {basic with panel := [("one","codex",some "first"), ("two","codex",some "second")]}
  let out := dir / "models"
  let round := out / "round-0"
  let calls ← IO.mkRef []
  let models ← IO.mkRef []
  let ask : Ask := fun engine prompt schema model timeout images => do
    ensure (engine == "codex") "Unexpected provider"
    models.modify (· ++ [model])
    let voter := if model == some "first" then "codex" else "claude"
    respond calls {} voter prompt schema none timeout images
  let probes ← IO.mkRef []
  let version : Version := fun engine _ => do
    probes.modify (· ++ [engine])
    return "v2"
  let report ← evaluate ask cfg (dir / "source") (dir / "blade.txt") out version
  ensure ((← replay round).2 == report && (← probes.get) == ["codex"] &&
    (← models.get) == [some "first", some "second"]) "Expected one version lookup per CLI"
  let file := round / "versions.json"
  let info ← readJson file
  let second := info.getObjValD "two"
  ensure (second.getObjValD "model" == "second") "Missing requested model"
  writeJson file (info.setObjVal! "two" (second.setObjVal! "model" "first"))
  reject (replay round) "Invalid provider metadata"

def run : IO Unit := IO.FS.withTempDir fun dir => do
  writeJson (dir / "source") (toJson request)
  IO.FS.writeFile (dir / "blade.txt") initial
  textCases dir
  imageCase dir
  scopes dir
  resumeCase dir false
  resumeCase dir true
  wordLimits dir
  interruptedExcerpts dir
  modelSelection dir
  badResponses dir

end Tests.Workflow
