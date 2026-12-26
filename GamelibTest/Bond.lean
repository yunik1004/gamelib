import Gamelib.Simulation.Bond

namespace GamelibTest.Bond
open Gamelib Gamelib.Bond

/-! The trust of a harbor town in a smuggler, with bribes and shootings. A second meter is the water of a plant. -/

def trust : Gamelib.Bond where
  low := -20
  high := 100
  start := 10
  fade := 2
  levels := [20,50,90]
  deeds := [⟨"deliver",6,true⟩,⟨"bribe",15,false⟩,⟨"shoot",-30,false⟩]
  limits := [⟨["bribe"],1,7⟩,⟨["deliver"],2,1⟩]
#guard trust.issues == []
#guard ({trust with levels := [50,20,120],limits := [⟨["dance"],1,7⟩,⟨["bribe"],0,7⟩],deeds := trust.deeds ++ [⟨"shoot",0,true⟩]} : Gamelib.Bond).issues ==
  [.outside,.order,.repeated "shoot",.limit 0,.limit 1]

def after (days : List (List String)) : List Int := (trust.run (fun d => days.getD d []) days.length).map (·.points)
#guard after [[],["deliver"],["deliver","deliver","deliver"]] == [8,14,26]
-- A bribe does not stop the fading. The second bribe of a week does nothing, and day seven starts a new week.
#guard after [["bribe"],["bribe"]] == [23,21]
#guard after (["bribe"] :: List.replicate 6 [] ++ [["bribe"]]) == [23,21,19,17,15,13,11,24]
-- The ends hold, and an unknown deed does nothing.
#guard after [["shoot"],["shoot"],["sing"]] == [-20,-20,-20]
#guard (trust.run (fun _ => ["deliver","deliver"]) 20).getLast?.map (·.points) == some 100

#guard trust.daysTo? (fun _ => ["deliver"]) 1 == some 2 && trust.daysTo? (fun _ => []) 1 == none && trust.daysTo? (fun _ => ["deliver"]) 1 1 == none
#guard trust.pace (fun _ => ["deliver"]) 10 == [some 2,some 7,none]
#guard trust.refused (fun _ => ["bribe"]) 8 == [(1,"bribe"),(2,"bribe"),(3,"bribe"),(4,"bribe"),(5,"bribe"),(6,"bribe")]
-- One delivery in four days does not beat the fading.
#guard trust.stalls (fun d => if d % 4 == 0 then ["deliver"] else []) 28 && !trust.stalls (fun _ => ["deliver"]) 28
-- A kept level stops the fall, and the highest level stays known in both cases.
def loyal : Gamelib.Bond := {trust with keeps := true}
#guard ((loyal.run (fun d => if d < 2 then ["deliver"] else []) 30).getLast?.map fun s => (s.points,s.best)) == some (20,1)
#guard ((trust.run (fun d => if d < 2 then ["deliver"] else []) 30).getLast?.map fun s => (s.points,s.best)) == some (-20,1)

/-- The soil dries by `wear` on each day, whatever happens. -/
def fern : Gamelib.Bond := {high := 10,start := 10,wear := 3,deeds := [⟨"water",10,true⟩]}
#guard fern.emptyAt? (fun _ => []) == some 4 && fern.emptyAt? (fun d => if d % 3 == 2 then ["water"] else []) == none

example (s : Gamelib.Bond.State) (l : List String) : (trust.step s l).points ≤ 100 := (trust.step_bounds (by decide) s l).2
end GamelibTest.Bond
