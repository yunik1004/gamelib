import Tests.Support
import EvaluationTool.Reading

/-! Ask local substitutes about a small set of scenes. No test calls a provider. -/

namespace Tests.Reading
open EvaluationTool Lean System Gamelib.Evaluation
open Gamelib.Evaluation.Reading (Item Theme Set backwards)

private def text := "The handle moved.\nI held it.\nIt was warm."
private def draft := "The handle moved.\nIt was warm."
private def set : Set := ⟨[
  {key := "door", theme := Theme.fear, context := "Somebody is alone.", text
   plants := [backwards text "Secret note one.",⟨"explained","The handle moved because of the wind.\nI held it.\nIt was warm from my own hand.","Secret note two."⟩]
   rivals := [⟨"draft",draft,""⟩]}]⟩
private def panel : Panel := [("one","codex",none),("two","claude",some "test")]
private def plan : ReadingPlan := {mode := .pairs, panel}

/-- The lines of one version in a passage. -/
private def version (passage name : String) : String :=
  let rest := ((passage.splitOn s!"=== VERSION {name} ===\n").getD 1 "")
  ((rest.splitOn "\n===").headD "")

private structure Log where
  calls : Nat := 0
  bytes : Nat := 0

/-- A substitute for a reader. `likes` tells whether it takes the version A. -/
private def reader (log : IO.Ref Log) (likes : String → String → String → Bool) (quote : String → String := fun s => (s.splitOn "\n").headD "")
    (fail : Nat → Bool := fun _ => false) : Ask := fun engine prompt schema _ _ images => do
  ensure images.isEmpty "Unexpected image"
  let n := (← log.get).calls
  log.modify fun l => ⟨l.calls+1,l.bytes+callBytes prompt schema⟩
  if fail n then throw (IO.userError "The line broke")
  ensure (!prompt.contains "Secret note" && !prompt.contains "explained" && !prompt.contains "draft" && !prompt.contains "accepted") "The prompt shows private data"
  let (task,passage) ← promptPayload prompt
  let (a,b) := (version passage "A",version passage "B")
  let first := likes engine a b
  let criteria ← IO.ofExcept (task.getObjValD "criteria").getArr?
  ensure (criteria.size == 1) "Expected one question"
  let get := fun (j : Json) name => IO.ofExcept (j.getObjValAs? String name)
  return toJson (Evidence.mk (← get task "requestId") (← get task "revision") (← get task "artifact") (← get task "evaluator")
    [⟨← get criteria[0]! "key",.observed,if first then "A" else "B","The first line.",quote (if first then a else b)⟩])

/-- Finds the planted versions and likes the draft. -/
private def careful (_ a b : String) : Bool := if a == draft || b == draft then a == draft else a == text

private def noVersion : Version := fun _ _ => pure "fake-1"

private def expectOutcome (r : Gamelib.Evaluation.Reading.Report) (o : Gamelib.Evaluation.Reading.Outcome) : IO Unit :=
  ensure (r.rows.map (·.outcome) == [o]) s!"Unexpected outcome {reprStr (r.rows.map (·.outcome))}"

private def good (dir : FilePath) : IO Unit := do
  let log ← IO.mkRef {}
  let ask := reader log careful
  let (json,report) ← readingRun ask set plan 24 (dir / "good") "2027-01-01" noVersion
  expectOutcome report .other
  let seen ← log.get
  ensure (seen.calls == 24) "Two judges, two rounds and six questions make 24 calls"
  ensure ((← readingReplay (dir / "good")).1 == json) "The replay differs"
  ensure ((← IO.FS.readFile (dir / "good" / "opinions.txt")).contains "Outcome.other") "No Lean text for the brief"
  -- A finished run asks nobody again.
  discard <| readingRun ask set plan 24 (dir / "good") "2027-01-01" noVersion
  ensure ((← log.get).calls == 24) "A finished run called a provider"
  expectError (readingRun ask set {plan with mode := .marks} 24 (dir / "good") "2027-01-01" noVersion) "plan.json differs"
  -- A dry run shows the same bytes and calls nobody.
  let lines ← IO.mkRef []
  let (calls,bytes) ← dryReading (fun s => lines.modify (s :: ·)) set plan
  ensure (calls == 24 && bytes == seen.bytes && (← log.get).calls == 24) "The dry run differs from the real run"
  ensure ((← lines.get).any (·.contains "VERSION A") && !(← lines.get).any (·.contains "Secret note")) "The dry run shows the wrong text"
  writeJson (dir / "good" / "result.json") (json.setObjVal! "rows" (.arr #[]))
  expectError (readingReplay (dir / "good")) "saved result differs"

private def limits (dir : FilePath) : IO Unit := do
  let log ← IO.mkRef {}
  let ask := reader log careful
  expectError (readingRun ask set plan 23 (dir / "cap") "2027-01-01" noVersion) "needs 24 calls, and the cap is 23"
  expectError (readingRun ask ⟨[]⟩ plan 99 (dir / "cap") "2027-01-01" noVersion) "issues"
  expectError (readingRun ask set {plan with panel := panel.take 1} 99 (dir / "cap") "2027-01-01" noVersion) "needs 2 judges"
  ensure ((← log.get).calls == 0 && !(← (dir / "cap").pathExists)) "A refused run called a provider"
  let used ← IO.mkRef 0
  let one := capped 1 used fun _ _ _ _ _ _ => throw (IO.userError "broken")
  expectError (one "codex" "" .null none 1 #[]) "broken"
  expectError (one "codex" "" .null none 1 #[]) "cap of 1 calls"

private def breaks (dir : FilePath) : IO Unit := do
  let log ← IO.mkRef {}
  let out := dir / "broken"
  expectError (readingRun (reader log careful (fail := (· == 7))) set plan 24 out "2027-01-01" noVersion) "The line broke"
  let (_,report) ← readingRun (reader log careful) set plan 24 out "2027-01-01" noVersion
  expectOutcome report .other
  ensure ((← log.get).calls == 25) "The second run asked for saved answers again"

private def doubts (dir : FilePath) : IO Unit := do
  let log ← IO.mkRef {}
  let run := fun name ask => return (← readingRun ask set plan 24 (dir / name) "2027-01-01" noVersion).2
  expectOutcome (← run "place" (reader log fun e a b => if e == "codex" then true else careful e a b)) (.undecided (.readers 1))
  expectOutcome (← run "split" (reader log fun e a b => if e == "codex" then a == text else careful e a b)) (.undecided .split)
  -- A wrong quote does not stop the run, and the answer does not count.
  expectOutcome (← run "quote" (reader log careful fun _ => "words from nowhere")) (.undecided (.readers 0))

private def marks (dir : FilePath) : IO Unit := do
  let ask : Ask := fun _ prompt _ _ _ _ => do
    let (task,passage) ← promptPayload prompt
    let body := ((passage.splitOn "=== TEXT ===\n").getD 1 "")
    let get := fun (j : Json) name => IO.ofExcept (j.getObjValAs? String name)
    let some c := (← IO.ofExcept (task.getObjValD "criteria").getArr?)[0]? | throw (IO.userError "No question")
    let value := if body.startsWith text then "it makes me uneasy" else if body.startsWith draft then "I see that it should frighten, but it does not" else "it is calm"
    return toJson (Evidence.mk (← get task "requestId") (← get task "revision") (← get task "artifact") (← get task "evaluator") [⟨← get c "key",.observed,value,"Reason.",
      (body.splitOn "\n").headD ""⟩])
  let (_,r) ← readingRun ask set {plan with mode := .marks} 16 (dir / "marks") "2027-01-01" noVersion
  ensure (r.rows.map (fun x => (x.version,x.outcome)) == [("",.enough),("draft",.lacking)]) "Unexpected marks"
  ensure ((← readingReplay (dir / "marks")).2 == r) "The replay of the marks differs"

-- An answer that nobody can read gets a second try if the cap has room. Else it is missing evidence, and the run goes on.
private def malformedOnes (dir : FilePath) : IO Unit := do
  let log ← IO.mkRef {}
  let good : Ask := reader log careful
  let first ← IO.mkRef true
  let once : Ask := fun e q s m t i => do if ← first.get then first.set false; malformed (throw (IO.userError "no object")) else good e q s m t i
  let need := plan.calls set
  let (_,r) ← readingRun once set plan (need+1) (dir / "second") "2027-01-01" noVersion
  ensure ((← log.get).calls == need && r.missed.isEmpty) "The second try did not help"
  first.set true
  let (_,r) ← readingRun once set plan need (dir / "none") "2027-01-01" noVersion
  ensure ((← log.get).calls == 2*need-1 && !r.missed.isEmpty) "A hole left no trace"
  ensure ((← readingReplay (dir / "none")).2 == r) "The replay of a hole differs"
  -- A valid object for another task is no answer.
  let wrong : Ask := fun e q s m t i => do return (← good e q s m t i).setObjVal! "requestId" "other"
  let (_,r) ← readingRun wrong set plan need (dir / "wrong") "2027-01-01" noVersion
  ensure (r.trusted.all (·.2.isEmpty)) "An answer to another task counts"

private def line (dir : FilePath) : IO Unit := do
  let log ← IO.mkRef {}
  let file := (dir / "set.json").toString
  writeJson file (toJson set)
  let call := fun args => readingMain (reader log careful) noVersion (fun _ => pure ()) .pairs args (pure "2027-01-01")
  let judges := ["--judge","one=codex","--judge","two=claude:test"]
  ensure ((← call ([file,"--dry-run"] ++ judges)) == 0 && (← log.get).calls == 0) "The dry run failed"
  ensure ((← call ([file,"--max-calls","24","--out",(dir / "line").toString] ++ judges)) == 0) "The run failed"
  ensure ((← call ["--replay",(dir / "line").toString]) == 0 && (← log.get).calls == 24) "The replay failed"
  expectError (call ([file,"--out","x"] ++ judges)) "needs --out and --max-calls"
  expectError (call [file,"--dry-run"]) "evaluate pairs|read"
  expectError (call ["--replay","x","--dry-run"]) "Use --replay alone"
  expectError (call ([file,"--max-calls","0"] ++ judges)) "positive number"
  expectError (call ([file,"--bad"] ++ judges)) "Unknown or incomplete option"
  writeJson file ((toJson set).setObjVal! "extra" 1)
  expectError (call ([file,"--dry-run"] ++ judges)) "unknown fields"

def run : IO Unit := IO.FS.withTempDir fun dir => do
  good dir
  limits dir
  breaks dir
  doubts dir
  marks dir
  malformedOnes dir
  line dir

end Tests.Reading
