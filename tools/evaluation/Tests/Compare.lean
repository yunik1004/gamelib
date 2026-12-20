import Tests.Support
import EvaluationTool.Compare
import EvaluationTool.Runner

/-! Construct offline rounds and compare choices after replay. -/

namespace Tests.Compare
open Lean System Gamelib.Evaluation EvaluationTool

private def source : Request :=
  ⟨"loadout", "v1", "sword",
   [⟨"hand", "Which hand holds the sword?", ["left", "right"], ["left"]⟩,
    ⟨"color", "What color is the sword?", ["red", "blue"], ["blue"]⟩],
   ⟨["a", "b"], 1⟩⟩

private def panel : Panel := [("a", "offline", some "first"), ("b", "offline", some "second")]

private def saveRound (dir : FilePath) (name : String) (answers : List String := ["red","red"])
    (text := "A red sword in the right hand.") (request := source) : IO FilePath := do
  let folder := dir / name
  IO.FS.createDir folder
  let input : Input := {data := text.toUTF8, text := some text, suffix := ".txt"}
  let req ← EvaluationTool.bind request panel input
  let batch := (req.policy.evaluators.zip answers).map fun (evaluator,color) =>
    let status : Status := match color with
      | "missing" => .missing
      | "uncertain" => .uncertain
      | _ => .observed
    let value := if status == .observed then color else ""
    let why := s!"Observation in {name}."
    Evidence.mk req.requestId req.revision req.artifact evaluator
      [⟨"color", status, value, why, text⟩, ⟨"hand", .observed, "right", why, text⟩]
  let report ← decide req input batch
  IO.FS.writeFile (folder / "input.txt") text
  for (key, value) in [("source", toJson request), ("request", toJson req),
      ("judges", panelJson panel), ("evidence", toJson batch), ("report", toJson report)] do
    writeJson (folder / (key ++ ".json")) value
  return folder

private def compareFiles (folders : List FilePath) (expected : Option FilePath := none) :=
  compareRounds (fun folder => replay folder) folders expected

private def check (folders : List FilePath) (ok : Bool) (fields : List (String × Json))
    (expected : Option FilePath := none) : IO Json := do
  let (passed, result) ← compareFiles folders expected
  ensure (passed == ok) "Unexpected comparison result"
  for (field,value) in ("ok", toJson ok) :: fields do
    ensure (result.getObjValD field == value) s!"Incorrect {field}: {result.compress}"
  return result

def run : IO Unit := IO.FS.withTempDir fun dir => do
  let a ← saveRound dir "a"
  let b ← saveRound dir "b"
  let stable ← check [a,b] true [("observed", toJson 8), ("unstable", toJson 0),
                                  ("rounds", toJson [a,b])]
  ensure (stable.getObjVal? "wrong").toOption.isNone "No accuracy without expected choices"

  let file := dir / "expected.json"
  let truth := Json.mkObj [("hand", "right"), ("color", "red")]
  writeJson file truth
  ensure ((← replay a).2.verdict == .failed) "The design rejects the red sword"
  let _ ← check [a] true [("correct", toJson 4)] (some file)
  writeJson file (truth.setObjVal! "color" "blue")
  let _ ← check [a] false [("wrong", toJson 2), ("correct", toJson 2)] (some file)
  writeJson file truth

  let split ← saveRound dir "split" ["blue","red"]
  let conflict := Json.mkObj [("key","color"), ("roundIndex",toJson 1)]
  let agreement ← parseJson r#"[
    {"roundIndex":0,"unanimous":2,"byChoice":{"right":1,"red":1},"split":0,"incomplete":0},
    {"roundIndex":1,"unanimous":1,"byChoice":{"right":1},"split":1,"incomplete":0}
  ]"#
  let result ← check [a,split] false [("unstable", toJson 1), ("wrong", toJson 1),
      ("disagreements", toJson [conflict]), ("agreement", agreement)] (some file)
  let rows ← IO.ofExcept (result.getObjValD "rows").getArr?
  let [row] := rows.toList.filter (·.getObjValD "unstable" == toJson true) |
    throw <| IO.userError "Expected one changed observation"
  ensure (row.getObjValD "key" == toJson "color" && row.getObjValD "evaluator" == toJson "a")
    "Wrong evaluator or key"
  let samples ← IO.ofExcept (row.getObjValD "samples").getArr?
  ensure (samples.toList.map (·.getObjValD "value") == [toJson "red", toJson "blue"])
    "Changed sample order"
  let splitAgain ← saveRound dir "split-again" ["blue","red"]
  let _ ← check [split,splitAgain] false [("unstable", toJson 0)]
  let both ← saveRound dir "both" ["blue","blue"]
  let _ ← check [a,both] false [("unstable", toJson 2), ("disagreements", Json.arr #[])]

  let uncertain ← saveRound dir "uncertain" ["missing","uncertain"]
  let absent ← saveRound dir "absent" ["red"]
  let incomplete ← parseJson r#"[
    {"roundIndex":0,"unanimous":1,"byChoice":{"right":1},"split":0,"incomplete":1},
    {"roundIndex":1,"unanimous":0,"byChoice":{},"split":0,"incomplete":2}
  ]"#
  let gaps ← check [uncertain,absent] false [("observed",toJson 4), ("gaps",toJson 4),
    ("wrong",toJson 0), ("agreement", incomplete)] (some file)
  let cells ← IO.ofExcept (gaps.getObjValD "rows").getArr?
  let mut statuses := []
  for cell in cells do
    for item in ← IO.ofExcept (cell.getObjValD "samples").getArr? do
      if item.getObjValD "value" == Json.null then
        statuses := (← IO.ofExcept (item.getObjValAs? String "status")) :: statuses
  ensure (statuses.mergeSort == ["absent","absent","missing","uncertain"]) "Wrong gap categories"

  for rounds in [[], [a]] do
    expectError (compareFiles rounds none) "Supply two rounds"
  expectError (compareFiles [a,a / "."] none) "distinct round directories"
  let changed ← saveRound dir "different" (text := "A blue sword.")
  let revised ← saveRound dir "new-request" (request := {source with revision := "v2"})
  for other in [changed, revised] do
    expectError (compareFiles [a,other] none) "same request"
  for (bad, reason) in [(Json.null, "object expected"), (Json.arr #[], "object expected"),
      (Json.mkObj [("color","red")], "one expected answer"),
      (truth.setObjVal! "extra" "x", "one expected answer"),
      (truth.setObjVal! "color" "pink", "Unknown expected choice"),
      (truth.setObjVal! "hand" true, "String expected")] do
    writeJson file bad
    expectError (compareFiles [a] (some file)) reason
  IO.FS.writeFile file r#"{"hand":"left","hand":"right","color":"red"}"#
  expectError (compareFiles [a] (some file)) "duplicate object key"
  IO.FS.writeFile (a / "input.txt") "Changed"
  expectError (compareFiles [a,b] none) "Revision mismatch"

end Tests.Compare
