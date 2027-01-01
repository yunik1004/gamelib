import Gamelib.Space.Blockout.Shape
import Gamelib.Tactic.Brief.Draft
import Gamelib.Tactic.Brief.Whole
import Gamelib.World.Rules.Walk

/-! A brief must be enough to build the game: questions, wires, units and rules from the library. -/
namespace GamelibTest.BriefWhole
open Gamelib Gamelib.DesignDoc

abbrev Cm := Nat
structure Rules where
  speed : Cm := 80
  names : List String := []
  steps : Array (Nat × Int) := #[]
  tick : Nat → Nat := id
structure Night extends Rules where
  dark : Nat := 3
structure Move where
  go : Option Nat
  use : Bool
inductive Event where | hit | fall (n : Nat)

def fast (n : Nat) : Nat := (Blockout.Vec.length ⟨n.toFloat,0,0⟩).toUInt64.toNat
def brief : List (Brief Nat) := [⟨1,"Rules",[``Rules],[.sample "A step goes on" (({} : Rules).speed == 80)]⟩,⟨2,"Slow",[``fast],[.sample "Nothing changes the speed" (fast 80 == 81),.review "Walk."]⟩]
def ask : List Brief.Question := [⟨"Camera","Where?"⟩,⟨"Look","What?"⟩]

#guard Brief.wholeIssues brief ask [("Camera",.rows [1]),("Look",.absent "It is a radio play.")] == []
#guard Brief.wholeIssues brief ask [("Camera",.rows [3])] == ["question 'Camera' names missing row '3'","question 'Look' has no answer. What?"]
#guard Brief.wholeIssues brief ask [("Camera",.rows []),("Look",.undecided " "),("Smell",.rows [1])] ==
  ["unknown question 'Smell'","question 'Camera' names no row","question 'Look' gives no reason"]
#guard Brief.wholeIssues brief ask [("Camera",.rows [1]),("Camera",.rows [2]),("Look",.rows [2])] == ["question 'Camera' has more than one answer"]
#guard Brief.wholeIssues brief [] [] == ["the list of questions is empty"]
-- The lists for one game have no title twice.
#guard let l := (Brief.Question.every ++ Brief.Question.screen ++ Brief.Question.network ++ Brief.Question.table).map (·.title); l.eraseDups == l

run_cmd guardBriefWhole brief ask [("Camera",.rows [1]),("Look",.undecided "No artist yet.")] (admitted := ["Look"])
/-- error: question 'Look' is undecided -/
#guard_msgs in run_cmd guardBriefWhole brief ask [("Camera",.rows [1]),("Look",.undecided "No artist yet.")]
/-- error: question 'Look' is listed as undecided, but it has an answer -/
#guard_msgs in run_cmd guardBriefWhole brief ask [("Camera",.rows [1]),("Look",.rows [1])] (admitted := ["Look"])

run_cmd guardBriefWires "keys" ["walk","hit","menu"] ``Move [("walk",[`go]),("hit",[`use])] (loose := [("menu","It opens the menu.")])
/--
error: keys: 'shout' has no rule in 'GamelibTest.BriefWhole.Move'. Connect it, remove it or give a reason in `loose`
keys: nobody meets 'GamelibTest.BriefWhole.Move.use'. Connect it or give a reason in `silent`
-/
#guard_msgs in run_cmd guardBriefWires "keys" ["walk","shout"] ``Move [("walk",[`go])]
run_cmd guardBriefWires "sounds" ["thud"] ``Event [("thud",[`fall])] (silent := [(`hit,"The thud of the fall covers it.")])
/--
error: sounds: unknown entry 'ring'
sounds: 'GamelibTest.BriefWhole.Event' has no part 'bell'
sounds: nobody meets 'GamelibTest.BriefWhole.Event.hit'. Connect it or give a reason in `silent`
-/
#guard_msgs in run_cmd guardBriefWires "sounds" ["thud"] ``Event [("thud",[`fall]),("ring",[`bell])]

run_cmd guardBriefUnits [``Rules] [⟨``Rules.speed,"cm in a tick","walk"⟩,⟨``Rules.steps,"ticks, cm","start and way of each step"⟩]
/-- error: 'GamelibTest.BriefWhole.Rules.speed' has no unit -/
#guard_msgs in run_cmd guardBriefUnits [``Rules] [⟨``Rules.steps,"ticks, cm","start and way of each step"⟩]
/-- error: 'GamelibTest.BriefWhole.Rules.speed' has a blank unit or meaning -/
#guard_msgs in run_cmd guardBriefUnits [``Rules] [⟨``Rules.steps,"ticks, cm","start and way of each step"⟩,⟨``Rules.speed,"","walk"⟩]

/-- error: 'GamelibTest.BriefWhole.Rules.steps' has no unit -/
#guard_msgs in run_cmd guardBriefUnits [``Night] [⟨``Night.dark,"lux","light"⟩,⟨``Rules.speed,"cm in a tick","walk"⟩]

run_cmd guardBriefBorrowed [``brief] [(`Gamelib.Space.Blockout.Shape,"The length of a way in a straight line.")]
/-- error: the design takes rules from 'Gamelib.Space.Blockout.Shape' without a word: Gamelib.Blockout.Vec.length -/
#guard_msgs in run_cmd guardBriefBorrowed [``fast] []
-- An entry is allowed, but not necessary, for a module that the design reaches only through another module or only as data.
run_cmd guardBriefBorrowed [``brief] [(`Gamelib.Space.Blockout.Shape,"The length of a way in a straight line."),(`Gamelib.Tactic.Brief,"Rows.")]
/-- error: 'Gamelib.Blockout.Vec.length' stands outside the folder of this file, so the check cannot follow it
the design takes rules from 'Gamelib.Space.Blockout.Shape' without a word: Gamelib.Blockout.Vec.length -/
#guard_msgs in run_cmd guardBriefBorrowed [``Gamelib.Blockout.Vec.length] []
/-- error: the design takes no rule from 'Gamelib.Space.Board' -/
#guard_msgs in run_cmd guardBriefBorrowed [``Rules] [(`Gamelib.Space.Board,"Steps.")]

-- The rules of a world are rules of the library too.
def moves := [World.Rules.walk]
/-- error: the design takes rules from 'Gamelib.World.Rules.Walk' without a word: Gamelib.World.Rules.walk -/
#guard_msgs in run_cmd guardBriefBorrowed [``moves] []
run_cmd guardBriefBorrowed [``moves] [(`Gamelib.World.Rules.Walk,"Legs push a body against the ground.")]

open Lean Elab Command in
/-- The message without its times. -/
def said (keys : List String) : CommandElabM (List String) := do
  let old := (← get).messages
  modify ({· with messages := {}})
  Brief.draft ``brief keys
  let l := (← get).messages.toList
  modify ({· with messages := old})
  return (← l.mapM fun m => m.data.toString).flatMap fun t => (t.splitOn "\n").drop 1 |>.map fun s => ((s.splitOn " in ").headD "")
run_cmd unless (← said ["2"]) == ["row 2, FAILED","    80 == 81 is false"] do throwError "{← said ["2"]}"
run_cmd unless (← said []) == ["row 1, passed","row 2, FAILED","    80 == 81 is false"] do throwError "{← said []}"
/-- error: 'GamelibTest.BriefWhole.brief' has no row '7'. Its keys: [1, 2] -/
#guard_msgs in run_cmd Brief.draft ``brief ["7"]
end GamelibTest.BriefWhole
