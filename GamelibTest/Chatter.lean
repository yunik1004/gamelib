import Gamelib.Simulation.Chatter

namespace GamelibTest.Chatter
open Gamelib Gamelib.Chatter

/-! Calls of guards in a stealth game. A moment is the alarm level from 0 to 2, and a line fits some levels. -/

def calls : List (String × List Nat) := [("All quiet.",[0]),("Cold tonight.",[0]),("Who is there?",[1]),("I heard steps.",[1]),("Over here!",[2]),("Report to the king.",[3])]
def guards (rule : Rule) (apart : Nat := 1) : Chatter (String × List Nat) Nat := {lines := calls,fits := fun l c => l.2.contains c,apart,rule}
def night : List Nat := [0,0,0,1,1,1,2,2,2]

#guard (guards .rested).run night == [some 0,some 1,some 0,some 2,some 3,some 2,some 4,none,some 4]
#guard (guards .order 0).run night == [some 0,some 0,some 0,some 2,some 2,some 2,some 4,some 4,some 4]
-- Nobody hears the line for level three. The rule `order` hides two more.
#guard (guards .rested).never [0,1,2] == [5] && (guards .rested).never [0,1,2,3] == []
#guard (guards .order 0).unheard [(guards .order 0).run night] == [1,3,5]
#guard silences ((guards .rested).run night) == [7]
#guard (guards .rested).thin [0,1,2] 2 == [2]
#guard echo? [some 0,some 1,some 0,none,none] == some 2 && echo? [some 0,none,some 1] == none && echo? [none,none] == none
#guard lastNew ((guards .rested).run night) == 7 && lastNew [none] == 0
-- By chance, all calls that fit come up, and none comes back too soon.
def nights : List (List (Option Nat)) := (List.range 20).map fun s => (guards .chance).run night (.ofSeed s)
#guard (guards .chance).unheard nights == [5] && nights.all fun l => (echo? l).all (2 ≤ ·)
#guard ({(guards .rested) with lines := []}).run night == night.map fun _ => none

example {s : State} {d : Lab.Dice} : ((guards .chance).pick s 1 d).1 ≠ some 5 := (guards .chance).never_silent (moments := [0,1,2]) (by decide) (by decide)
end GamelibTest.Chatter
