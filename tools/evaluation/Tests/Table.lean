import Tests.Support
import EvaluationTool.Table

/-! Play a small game with secret roles with a local substitute for the provider. No test calls a provider. -/

namespace Tests.Table
open EvaluationTool EvaluationTool.Table Lean System
open Gamelib.World.Rules.People.Table (Party)

private def party : Party := {
  name := "Evening", rules := "Find the thief before the thief is as strong as all others.", bad := ["thieves"]
  parts := [{name := "thief",team := "thieves",text := "Takes one seat out of the game each night.",acts := ["strike"]},{name := "guest",team := "town",text := "Has no power.",count := 4}]
  ends := [⟨"no thief is left","town","thieves"⟩,⟨"the thief is as strong as the town","thieves",""⟩]}

/-- Speak a plain line, and vote for nobody. The prompts stay in `log`. `bad` tells which calls fail. -/
private def mock (log : IO.Ref (List String)) (bad : Nat → Option String := fun _ => none) : Ask := fun _ prompt schema _ _ images => do
  ensure images.isEmpty "Unexpected image"
  let n := (← log.get).length
  log.modify (· ++ [prompt])
  match bad n with
  | some "away" => throw (IO.userError "The line broke")
  | some _ => malformed (throw (IO.userError "no object"))
  | none => pure ()
  for k in ["vote","target"] do if ((schema.getObjValD "properties").getObjVal? k).isOk then return .mkObj [(k,"")]
  return .mkObj [("to",""),("words",s!"I heard nothing in the night {n}."),("acts",.arr #[])]

private def noVersion : Version := fun _ _ => pure "fake-1"
private def plan : Plan := {seats := [(1,("codex",none)),(2,("claude",some "test"))], seed := 3}

private def whole (dir : FilePath) : IO Unit := do
  let log ← IO.mkRef []
  let j ← play (mock log) party plan 48 9 (dir / "whole") noVersion
  let calls := (← log.get).length
  ensure (0 < calls && calls ≤ plan.calls party && !(j.getObjValD "won").isNull) s!"Unexpected game {calls}"
  ensure ((← replayTable (dir / "whole")) == j && (← log.get).length == calls) "The replay differs"
  -- A seat learns its own role and no other one.
  for p in ← log.get do
    let seat ← parseJson ((p.splitOn "\n").getLastD "")
    let facts := seat.getObjValD "facts"
    let list (k : String) := ((seat.getObjValD k).getArr?.toOption.getD #[]).toList
    -- It is sure only of itself and of the seats that have left. All else is a claim of somebody.
    let alive := (list "alive").filterMap (·.getStr?.toOption)
    let sure := (list "knows").filter fun k => k.getObjValD "sure" == toJson true
    let secret := sure.filter fun k => alive.any fun x => x != (seat.getObjValAs? String "name").toOption.getD "" &&
      ((k.getObjValAs? String "topic").toOption.getD "").endsWith s!":{(x.drop 5).toString}"
    ensure ((facts.getObjVal? "role").isOk && !seat.compress.contains "suspect" && !sure.isEmpty && secret.isEmpty) "A seat sees the cards"
  ensure ((← IO.FS.readFile (dir / "whole" / "script.txt")).contains "I heard nothing in the night ") "No script"
  -- The thief of this seed has a provider, so the provider also gets the question for the power.
  ensure ((← log.get).any (·.contains "You have the power 'strike'.")) "No question in the night"
  writeJson (dir / "whole" / "record.json") .null
  expectError (replayTable (dir / "whole")) "record.json differs"

private def faults (dir : FilePath) : IO Unit := do
  let log ← IO.mkRef []
  -- A malformed answer uses one try. After a failure and at the cap, the same directory goes on.
  let out := dir / "faults"
  expectError (play (mock log fun n => if n == 0 then some "bad" else if n == 3 then some "away" else none) party plan 48 9 out noVersion) "The line broke"
  expectError (play (mock log) party plan 1 9 out noVersion) "cap of 1 calls"
  ensure ((← log.get)[1]?.any (·.contains "The rules refused your last answer.")) "No second try"
  let j ← play (mock log) party plan 48 9 out noVersion
  ensure ((← savedCalls out) == (← log.get).length-1 && !(j.getObjValD "won").isNull) "The game did not go on"
  ensure ((← replayTable out) == j) "The replay after a stop differs"
  expectError (play (mock log) party {plan with seed := 6} 48 9 out noVersion) "plan.json differs"

private def line (dir : FilePath) : IO Unit := do
  let log ← IO.mkRef []
  let file := (dir / "game.json").toString
  writeJson file (toJson party)
  let call := fun args => Table.main (mock log) noVersion (fun _ => pure ()) args
  let seats := ["--seat","1=codex","--seat","3=claude"]
  ensure ((← call ([file,"--dry-run"] ++ seats)) == 0 && (← log.get).isEmpty) "The dry run called a provider"
  let (calls,bytes) ← dryRun (fun _ => pure ()) party plan
  ensure (0 < calls && 1000 < bytes) "The dry run shows no call"
  ensure ((← call ([file,"--max-calls","48","--out",(dir / "line").toString] ++ seats)) == 0) "The game failed"
  ensure ((← call ["--replay",(dir / "line").toString]) == 0) "The replay failed"
  expectError (call ([file] ++ seats)) "needs --out and --max-calls"
  expectError (call [file,"--dry-run","--seat","9=codex"]) "The seats have the numbers 1 to 5"
  expectError (call [file,"--dry-run","--seat","1=codex","--seat","1=claude"]) "each seat one time"
  expectError (call [file,"--dry-run","--seat","king=codex"]) "natural number"
  expectError (call [file,"--dry-run"]) "evaluate roles"
  writeJson file (toJson {party with ends := []})
  expectError (call ([file,"--dry-run"] ++ seats)) "The game has issues"

def run : IO Unit := IO.FS.withTempDir fun dir => do
  whole dir
  faults dir
  line dir

end Tests.Table
