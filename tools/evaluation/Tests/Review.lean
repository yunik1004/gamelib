import Tests.Support
import EvaluationTool.Review

/-! Review a small brief with a local substitute for the provider. No test calls a provider. -/

namespace Tests.Review
open EvaluationTool EvaluationTool.Review Lean System Gamelib.Evaluation.Review
open Gamelib.DesignDoc.Brief (Export)

private def hall : Export := {name := "Hall", rows := [
  {key := "1",title := "The hall",aim := "Feels small in a large hall.",links := ["hall"]},
  {key := "2",title := "The words",aim := "Wonders who was here before.",links := ["words"]}], items := [⟨"hall","def hall := 12",[]⟩,⟨"words","def words := [\"The door is warm.\"]",[]⟩]}

private def found (row quote wrong : String) (severity := "medium") : Json :=
  .mkObj [("row",row),("topic","fear"),("severity",severity),("quote",quote),("wrong",wrong),("hurts","The aim fails."),("change","Add a window.")]
private def answer (l : List Json) : Json := .mkObj [("findings",toJson l),("strengths",.arr #[.mkObj [("row","2"),("quote","The door is warm."),("good","Short.")],.mkObj [("row","2"),("quote",
  "Never written."),("good","Invented.")]])]
private def verdicts (l : List (String × String)) (old : List (String × String) := []) : Json :=
  let one (x : String × String) (rest : List (String × Json)) := Json.mkObj ([("id",Json.str x.1),("verdict",Json.str x.2),("reason","A reason.")] ++ rest)
  .mkObj [("verdicts",toJson (l.map (one · [("sameAs","")]))),("earlier",toJson (old.map (one · [])))]

/-- The kind of a call, from its prompt. -/
private def kind (prompt : String) : String :=
  if prompt.contains "Several readers reviewed" then "join" else if prompt.contains "Your task is to refute" then "check" else
  if prompt.contains "=== OVERVIEW" then (if prompt.contains "# Row 1: The hall\nAim: the player … Feels small" then "whole" else "control") else "part"

/-- Answer by kind. A missing kind means that the provider is away. An answer `null` is malformed. -/
private def mock (asked : IO.Ref (List String)) (answers : List (String × List Json)) : IO Ask := do
  let left ← IO.mkRef answers
  return fun _ prompt _ _ _ images => do
    ensure images.isEmpty "Unexpected image"
    let k := kind prompt
    asked.modify (· ++ [k])
    let x :: rest := ((← left.get).lookup k).getD [] | throw (IO.userError "The line broke")
    left.modify fun l => (k,rest) :: l.filter (·.1 != k)
    if x.isNull then malformed (throw (IO.userError "no object")) else return x

private def usual : List (String × List Json) := [
  ("part",[answer [found "1" "def hall := 12" "The hall is empty." "high",found "2" "A cold door" "Invented.",found "2" "The door is warm." "A taste."]]),
  ("whole",[answer [found "1" "Feels small in a large hall." "No row makes it large."]]),
  ("control",[answer [found "1" "Wonders who was here before." "Another aim."]]),
  ("check",[verdicts [("F1","stands"),("F2","refuted"),("F3","stands")]])]

private def noVersion : Version := fun _ _ => pure "fake-1"

private structure Bench where
  call : Ask → List String → (x : Export := hall) → IO UInt32
  asked : IO.Ref (List String)
  said : IO.Ref (List String)
  out : FilePath

private def bench (dir : FilePath) (name : String) : IO Bench := do
  IO.FS.writeFile (dir / "lakefile.toml") ""
  IO.FS.writeFile (dir / "Hall.lean") ""
  let said ← IO.mkRef []
  let out := dir / name
  return {asked := ← IO.mkRef [], said, out
          call := fun ask args x => Review.main ask noVersion (fun s => said.modify (· ++ [s])) ([(dir / "Hall.lean").toString,"--out",out.toString] ++ args) (pure "2026-01-01") fun _ _ => pure x}

private def load (dir : FilePath) : IO Report := do IO.ofExcept (fromJson? (← readJson (dir / "review.json")))

private def whole (dir : FilePath) : IO Unit := do
  let b ← bench dir "whole"
  let reader := ["--reader","codex","--checker","claude:test"]
  ensure ((← b.call (← mock b.asked usual) reader) == 0) "The review failed"
  ensure ((← b.asked.get) == ["part","whole","control","check"]) s!"Unexpected calls {← b.asked.get}"
  -- The size and the cap stand before the first answer.
  let sizes := (← b.said.get).filter (·.startsWith "At most 4 calls")
  ensure (sizes.length == 1 && sizes.all (·.contains "Cap: 6 calls.")) "The size is missing"
  let r ← load (b.out / "1")
  ensure (r.findings.map (·.finding.wrong) == ["The hall is empty.","No row makes it large."] && r.control == some true && r.unread.isEmpty) s!"Unexpected findings {reprStr r}"
  ensure (r.dropped.map (·.2) == [.noQuote,.refuted] && r.strengths.map (·.good) == ["Short."]) "An invented quote passed"
  ensure ((← IO.FS.readFile (b.out / "1" / "review.md")).contains "1. [high, fear] row 1 (The hall): The hall is empty.") "No report"
  -- The same brief costs nothing again.
  ensure ((← b.call (← mock b.asked []) reader) == 0 && (← b.asked.get).length == 4) "The same brief was asked again"
  ensure ((← Review.main (← mock b.asked []) noVersion (fun _ => pure ()) ["--replay",(b.out / "1").toString] (pure "")) == 0) "The replay failed"
  -- A changed brief gets another review, and the checker says what was fixed.
  let better : Export := {hall with items := hall.items.map fun i => if i.name == "hall" then {i with text := "def hall := 40"} else i}
  let next := [("part",[answer []]),("whole",[answer []]),("control",[answer []]),("check",[verdicts [] [("O1","fixed"),("O2","open")]])]
  ensure ((← b.call (← mock b.asked next) reader better) == 0) "The second review failed"
  let r ← load (b.out / "2")
  ensure (r.number == 2 && r.control == some false && r.since.map (·.2) == [.fixed "A reason.",.open_ "A reason."]) s!"Unexpected change {reprStr r.since}"
  ensure (r.open_.map (·.wrong) == ["No row makes it large."]) "A fixed finding stays open"
  writeJson (b.out / "1" / "review.json") .null
  expectError (replayReview (b.out / "1")) "saved review differs"

private def faults (dir : FilePath) : IO Unit := do
  let b ← bench dir "faults"
  let reader := ["--reader","codex"]
  -- The provider goes away after two calls. The same command goes on and asks only the rest.
  expectError (b.call (← mock b.asked (usual.take 2)) reader) "The line broke"
  ensure ((← b.call (← mock b.asked (usual.drop 2)) reader) == 0) "The review did not go on"
  ensure ((← b.asked.get) == ["part","whole","control","control","check"]) "A saved call was asked again"
  -- One malformed answer gets a second try. Two of them leave a hole that the report names.
  let b ← bench dir "malformed"
  let bad := usual.map fun (k,l) => if k == "whole" then (k,Json.null :: l) else if k == "part" then (k,[.null,.mkObj [("findings","none")]]) else if k == "check" then (k,[verdicts [("F1",
    "stands")]]) else (k,l)
  ensure ((← b.call (← mock b.asked bad) (reader ++ ["--max-calls","7"])) == 1) "A hole passed"
  let r ← load (b.out / "1")
  ensure (r.unread == ["rows 1, 2"] && r.findings.length == 1 && (← b.asked.get).take 4 == ["part","part","whole","whole"]) s!"Unexpected hole {← b.asked.get}"
  ensure ((← replayReview (b.out / "1")) == r) "The replay of a hole differs"
  -- Without spare calls there is no second try, and a low cap stops before the first call.
  let b ← bench dir "tight"
  ensure ((← b.call (← mock b.asked bad) (reader ++ ["--max-calls","4"])) == 1 && (← b.asked.get).length ≤ 4) "The cap is broken"
  let b ← bench dir "low"
  expectError (b.call (← mock b.asked usual) (reader ++ ["--max-calls","3"])) "the cap is 3"
  ensure (← b.asked.get).isEmpty "A call came before the check of the cap"

private def line (dir : FilePath) : IO Unit := do
  let b ← bench dir "line"
  ensure ((← b.call (← mock b.asked []) ["--dry-run"]) == 0 && (← b.asked.get).isEmpty && !(← b.out.pathExists)) "The dry run did more than show"
  ensure (((← b.said.get).filter (·.startsWith "--- call")).length == 3 && (← b.said.get).getLast? == some "Dry run. Nothing was sent.") "The dry run hides a call"
  expectError (b.call (← mock b.asked []) []) "Name the provider"
  expectError (b.call (← mock b.asked []) ["--reader","robot"]) "Expected codex or claude"
  expectError (b.call (← mock b.asked []) ["--dry-run","--what"]) "Unknown or incomplete option"
  expectError (EvaluationTool.Review.options ["--replay","x","--dry-run"] {}) "Use --replay alone"
  expectError (locate (dir / "None.lean")) "Expected a Lean file"
  let s ← locate (dir / "Hall.lean")
  ensure (s.module == "Hall") s!"Wrong module {s.module}"
  -- The copy keeps the text, silences the guards and writes the brief at the end.
  let c ← copyOf s "import A.B\n\n/-! Hall. -/\n#guard false\n" "out.json" "M1"
  ensure (c.startsWith "import Gamelib.Tactic.Brief.Export\nimport A.B\n" && c.contains "Quiet\n/-! Hall. -/" && c.trimAscii.toString.endsWith "Hall \"M1\"") c

def run : IO Unit := IO.FS.withTempDir fun dir => do
  whole dir
  faults dir
  line dir

end Tests.Review
