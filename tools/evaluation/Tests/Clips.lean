import EvaluationTool.Runner

/-! Exercise the runner, isolated questions and saved clip verification without a provider. -/

namespace Tests.Clips
open EvaluationTool Lean System Gamelib.Evaluation

private def config : Config := {panel := [("reader", "offline", none)], timeout := 10}

private def request (dir : FilePath) (keys : List String) : IO FilePath := do
  let criteria := keys.map fun key =>
    Criterion.mk key s!"Does the clip show {key}?" ["yes","no"] ["yes"]
  let req : Request := ⟨"intro","v1","clip",criteria,⟨["reader"],1⟩⟩
  let file := dir / "source.json"
  writeJson file (toJson req)
  return file

private def clip (file : FilePath) (args : Array String) : IO Unit := do
  discard <| IO.Process.run {
    cmd := "ffmpeg"
    env := #[("LD_LIBRARY_PATH",none),("FFREPORT",none)]
    args := #["-loglevel","error","-nostdin","-threads","1","-filter_threads","1"] ++
      args ++ #[file.toString] }

private def expectError {α : Type} (action : IO α) (message : String) : IO Unit := do
  try
    discard action
  catch e =>
    ensure (e.toString.contains message) s!"Unexpected error: {e}"
    return
  throw <| IO.userError s!"Expected an error containing '{message}'"

private def respond (count : Nat) (answer : String → String → IO String) : Ask :=
    fun engine prompt _ _ _ images => do
  ensure (engine == "offline" && images.size == count) "Unexpected provider or sample count"
  for i in [:images.size] do
    let path := images[i]!
    ensure (path.fileName == some s!"sample-0{i+1}.png" && (← path.pathExists)) "Missing frame"
  let data ← parseJson ((prompt.splitOn "\n").getLast?.getD "")
  let task := data.getObjValD "task"
  let criteria ← IO.ofExcept (task.getObjValD "criteria").getArr?
  ensure (criteria.size == 1) "Expected one question per call"
  let key ← IO.ofExcept (criteria[0]!.getObjValAs? String "key")
  let text ← IO.ofExcept (data.getObjValAs? String "text")
  let ref ← answer key text
  let row : Observation := ⟨key,.observed,"yes","The fixture matches the requested property.",ref⟩
  let fields := ["requestId","revision","artifact","evaluator"].map fun k => (k,task.getObjValD k)
  return Json.mkObj (("observations",toJson [row]) :: fields)

private def verified (out : FilePath) (report : Report) : IO FilePath := do
  let round := out / "round-0"
  ensure (report.verdict == .passed && (← replay round).2 == report) "Replay changed the report"
  return round

private def audio : IO Unit := IO.FS.withTempDir fun dir => do
  let source ← request dir ["silence"]
  let file := dir / "silence.wav"
  clip file #["-f","lavfi","-i","anullsrc=r=48000:cl=mono:d=0.25"]
  let ask := fun ref => respond 0 fun _ text => do
    ensure (text.contains "Sample peak -inf dBFS" && text.contains "0.000-0.250") "Wrong audio levels"
    return ref
  expectError (evaluate (ask "Sample peak -6 dBFS") config source file (dir / "wrong"))
    "Invalid quote"
  let out := dir / "out"
  let report ← evaluate (ask "Sample peak -inf dBFS") config source file out
  let round ← verified out report
  IO.FS.writeFile (round / "measurements.txt") "No sound."
  expectError (replay round) "measurements.txt"

private def video : IO Unit := IO.FS.withTempDir fun dir => do
  let source ← request dir ["a test pattern"]
  let file := dir / "movie.mp4"
  clip file #["-f","lavfi","-i","testsrc2=size=64x48:rate=4:duration=1",
    "-f","lavfi","-i","sine=frequency=300:duration=1","-c:v","mpeg4","-c:a","aac"]
  let ask := fun ref => respond 4 fun _ text => do
    ensure (text.contains "Audio:" && text.contains "2 at 0.250000 s") "Missing track or timestamp"
    return ref
  let invisible := String.singleton (Char.ofNat 0x200b)
  for ref in ["Sample peak +45 dBFS at Frame 99","Frame 5, upper left","Frame 4,",
      "Frame 4, " ++ invisible] do
    expectError (evaluate (ask ref) config source file (dir / ref)) "Invalid quote"
  let out := dir / "out"
  let report ← evaluate (ask "Frame 2, upper left") config source file out
  let round ← verified out report
  IO.FS.writeBinFile (round / "sample-02.png") (← IO.FS.readBinFile (round / "sample-01.png"))
  expectError (replay round) "sample-02.png"

private def animation : IO Unit := IO.FS.withTempDir fun dir => do
  let source ← request dir ["a test pattern","a duration of 1.5 seconds"]
  let file := dir / "motion.gif"
  clip file #["-f","lavfi","-i","testsrc2=size=64x48:rate=10:duration=1.5"]
  let calls ← IO.mkRef #[]
  let ask := respond 8 fun key text => do
    calls.modify (·.push key)
    ensure (text.contains "Container duration: 1.500 s" && !text.contains "Audio:") text
    for i in [:8] do
      ensure (text.contains s!"{i+1} at {i/5}.{i%5*2}00000 s") text
    return if key == "a test pattern" then "Frame 8, right edge" else "Container duration: 1.500 s"
  let out := dir / "out"
  let report ← evaluate ask {config with isolate := true} source file out
  ensure ((← calls.get) == #["a test pattern","a duration of 1.5 seconds"]) "Wrong question order"
  discard <| verified out report

def run : IO Unit := do
  audio
  video
  animation

end Tests.Clips
