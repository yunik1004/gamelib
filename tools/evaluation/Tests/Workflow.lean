import EvaluationTool.Runner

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

def run : IO Unit := IO.FS.withTempDir fun dir => do
  writeJson (dir / "source") (toJson request)
  IO.FS.writeFile (dir / "blade.txt") initial
  textCases dir
  imageCase dir
  scopes dir
  badResponses dir

end Tests.Workflow
