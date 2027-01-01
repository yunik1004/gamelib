import Gamelib.Verification.Evaluation.Json
import Gamelib.Verification.Evaluation.Reading.Result

/-! Sets and results of readings as JSON, and the questions as an `Evaluation.Request` with one passage for each key. -/

namespace Gamelib.Evaluation.Reading
open Lean

deriving instance ToJson, FromJson for Theme, Version, Item, Set, Mode, Rule, Answer, Doubt, Outcome, Problem, Opinion
deriving instance ToJson for Row, Issue

/-- Read a set. All fields must be present, and unknown fields are errors. -/
def Set.ofJson (j : Json) : Except String Set := do
  let s : Set ← fromJson? j
  unless toJson s == j do throw "the set has missing or unknown fields"
  return s
def Set.toText (s : Set) : String := (toJson s).pretty

private def share (x : Option Rat) : Json := match x with | some x => toJson s!"{x.num}/{x.den}" | none => Json.null
def Report.toJson (r : Report) : Json := Json.mkObj [
  ("opinion","These are opinions of readers about one exact text. They are no measurement and no play test."),
  ("rows",Lean.toJson r.rows),
  ("trusted",Json.mkObj (r.trusted.map fun (t,l) => (t,Lean.toJson l))),
  ("missed",Lean.toJson (r.missed.map fun (j,i,v) => Json.mkObj [("judge",Lean.toJson j),("item",Lean.toJson i),("version",Lean.toJson v)])),
  ("invalid",Lean.toJson (r.invalid.map fun (j,n,k,p) => Json.mkObj [("judge",Lean.toJson j),("round",Lean.toJson n),("key",Lean.toJson k),("problem",Lean.toJson p)])),
  ("sameInRepeats",share r.repeats),("sameInBothOrders",share r.orders),("sameBetweenJudges",share r.between)]

/-- One request for all questions of a set. The identifiers are neutral, so they tell a reader nothing about the game. Ask each question alone, with its passage from `Set.passages`. -/
def Set.request (s : Set) (mode : Mode) (judges : List String) : Request :=
  ⟨"reading","v1","text",(s.asks mode).map (·.criterion),⟨judges,1⟩⟩
def Set.passages (s : Set) (mode : Mode) : List (String × String) := (s.asks mode).map fun a => (a.criterion.key,a.passage)

/-- The answers of one round. A missing or an uncertain observation gives an empty value. -/
def answers (round : Nat) (batch : List Evidence) : List Answer :=
  batch.flatMap fun e => e.observations.map fun o => ⟨e.evaluator,round,o.key,o.value,o.reference,o.reason⟩

end Gamelib.Evaluation.Reading
