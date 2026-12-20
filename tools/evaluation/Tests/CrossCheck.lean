import EvaluationTool.CrossCheck

/-! Test citations and independent review without calling a provider. -/

namespace Tests.CrossCheck
open EvaluationTool Gamelib.Evaluation Lean System
#guard !substantive ["Retries are forbidden."] "."
#guard !substantive ["foo","bar"] "foo\nbar"
#guard substantive ["score := 2"] "score := 2"
#guard substantive ["点数"] "点数"
#guard substantive ["+"] "+" true
#guard !substantive ["…"] "…"
#guard substantive (citationPassages "go.reviewed = true") "reviewed = true"
#guard !substantive (citationPassages ".review \"long .review example\nnot a rule\"\nreal rule") "not a rule"
#guard !substantive ["left\u2028right"] "left\u2028right"
#guard substantive (citationPassages ".review \"check\"\ractual") "actual"
#guard !substantive ["．"] "．"
#guard !substantive ["；"] "；"
#guard !substantive [" . "] " . " true
#guard quoteLength "  left\t hand　only  " == 3
#guard quoteLength "  " == 0

-- Reject the instruction but retain the rules on both sides of it.
private def separates (instruction : String) : Bool :=
  let lines := citationPassages ("Start at camp.\n" ++ instruction ++ "\nThe gate opens.")
  substantive lines "Start at camp." && !substantive lines "Check retries" &&
    substantive lines "The gate opens."

#guard separates "[.review \"One\", .review \"Two\nCheck retries\"]"
#guard separates ".review (\"Two\nCheck retries\")"
#guard separates ".review r#\"Say \"go\"\nCheck retries\"#"
#guard separates ".review -- timing\n  \"Check retries\""
#guard separates ".review /- timing -/\n  \"Check retries\""
#guard substantive (citationPassages "Review the result. Check retries after a loss.") "Check retries"

private def req : Request :=
  ⟨"match", "v1", "design.txt", [Criterion.designReview "retry" "Would a retry be fun?",
    Criterion.designReview "sound" "Is a sound specified?"], ⟨["first"],1⟩⟩

private def expectFailure (act : IO α) (msg : String) : IO Unit := do
  try
    discard act
  catch e =>
    ensure (e.toString.contains msg) e.toString
    return
  throw (IO.userError s!"Expected failure: {msg}")

private def fake (quote : String) : Ask := fun engine prompt _ _ _ _ => do
  let obj ← parseJson ((prompt.splitOn "\n").getLast?.getD "")
  let task := obj.getObjValD "task"
  let observations ← if engine == "codex" then
    pure [Observation.mk "retry" .observed "favorable" "Instant retries." quote,
      ⟨"sound", .missing, "", "No audio direction.", ""⟩]
  else do
    ensure (prompt.contains "Instant retries." && !prompt.contains "No audio direction." &&
      !prompt.contains "accepted" && !prompt.contains "minVotes") "Incorrect challenge"
    pure [Observation.mk "retry" .observed "contradicted" "The rule forbids retry." quote]
  let answer : Evidence := ⟨← IO.ofExcept (task.getObjValAs? String "requestId"),
    ← IO.ofExcept (task.getObjValAs? String "revision"), "design.txt",
    ← IO.ofExcept (task.getObjValAs? String "evaluator"), observations⟩
  return toJson answer

def run : IO Unit := IO.FS.withTempDir fun dir => do
  let source := dir / "source.json"
  let file := dir / "design.txt"
  writeJson source (toJson req)
  IO.FS.writeFile file "Retries are forbidden.\n.review \"Check retries\""
  let cfg : Config := {panel := [("first", "codex", none)], strict := true}
  expectFailure (evaluate (fake ".") cfg source file (dir / "dot")) "Invalid strict citation"
  expectFailure (evaluate (fake "Check retries") cfg source file (dir / "self")) "Invalid strict citation"
  let short : Input := {
    data := ByteArray.empty, suffix := ".txt", text := some ".review \"Check retries\"",
    strict := true, excerpts := some (Json.mkObj [("retry", "Check retries"), ("sound","retries")])}
  let ev : Evidence := ⟨"match","v1","design.txt","first",
    [⟨"retry",.observed,"favorable","Yes","Check retries"⟩,⟨"sound",.missing,"","None",""⟩]⟩
  expectFailure (EvaluationTool.decide req short [ev]) "Invalid strict citation"
  let borrowed := {short with
    text := some "Check retries here.\n.review \"Check retries\""
    excerpts := some (Json.mkObj [("retry",".review \"Check retries\""),("sound","here")])}
  expectFailure (EvaluationTool.decide req borrowed [ev]) "Invalid strict citation"
  let multi := {short with text := some ".review\n  \"line one\nCheck retries\"\nA rule"}
  expectFailure (EvaluationTool.decide req multi [ev]) "Invalid strict citation"
  let pair := {short with
    excerpts := none
    text := some "[.review \"One\", .review \"Two\nCheck retries\"]"}
  expectFailure (EvaluationTool.decide req pair [ev]) "Invalid strict citation"
  let first ← evaluate (fake "Retries are forbidden") cfg source file (dir / "orig")
  let round := dir / "orig" / "round-0"
  let second := dir / "second"
  let ask := fake "Retries are forbidden"
  expectFailure (crossCheck ask round "first" "other=claude" (round / "isolate").toString)
    "outside the original round"
  expectFailure (crossCheck ask round "first" "other=claude"
    (round / ".." / "round-0" / "child" / "run").toString) "outside the original round"
  expectFailure (crossCheck ask round "first" "other=codex" second.toString) "different provider"
  let report ← crossCheck ask round "first" "other=claude" second.toString
  ensure (report.verdict == .failed && report.results.length == 1) "Contradiction lost"
  ensure ((← replay (second / "round-0")).2 == report && (← replay round).2 == first)
    "Review changed the first report"
  IO.FS.removeFile (round / "strict")
  expectFailure (replay round) "Revision mismatch"

end Tests.CrossCheck
