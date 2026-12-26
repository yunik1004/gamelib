import Gamelib.Verification.Balance.Levels

/-! Tests for the review of a list of levels, with boundary cases and faulty lists. -/

namespace GamelibTest.LevelCases
open Gamelib.Lab

/-! ## New things -/
def waves : List (List String) := [["runner"],["runner","shield"],["shield","flyer","boss"],["flyer"]]
#guard debuts waves == [["runner"],["shield"],["flyer","boss"],[]]
#guard debuts waves ["runner","flyer"] == [[],["shield"],["boss"],[]]
#guard debuts [["a","a"]] == [["a"]] && debuts ([] : List (List Nat)) == []
#guard crowdedDebuts waves == [(2,["flyer","boss"])]
#guard crowdedDebuts waves 2 == [] && crowdedDebuts waves 1 ["boss"] == [] && crowdedDebuts waves 0 == [(0,["runner"]),(1,["shield"]),(2,["flyer","boss"])]

/-- The tower that stops an enemy. -/
def stops (enemy tower : String) : Bool := [("runner","arrow"),("shield","mage"),("flyer","arrow"),("boss","cannon")].contains (enemy,tower)
def towers : List (List String) := [["arrow"],["mage"],["cannon"],[]]
#guard unanswered waves towers stops == []
-- The answer comes one level late.
#guard unanswered waves [["arrow"],[],["mage","cannon"],[]] stops == [(1,"shield")]
-- With `lead` the same level is too late. Nothing can come before the first level.
#guard unanswered waves towers stops 1 == [(0,"runner"),(1,"shield"),(2,"boss")]
#guard unanswered waves [] stops == [(0,"runner"),(1,"shield"),(2,"flyer"),(2,"boss")]
example : ∃ o ∈ (towers.take 3).flatten, stops "boss" o = true :=
  unanswered_nil (threats := waves) (i := 2) (d := ["flyer","boss"]) (by decide +kernel) (by decide +kernel) (by decide)

/-! ## Rates -/
def road : List Aimed := [⟨"first",⟨9/10,1⟩,false⟩,⟨"tower",⟨3/10,6/10⟩,true⟩,⟨"meadow",⟨7/10,1⟩,false⟩]
#guard offTarget road [(98,100),(45,100),(85,100)] == []
#guard offTarget road [(98,100),(80,100),(85,100)] == [("tower",4/5,.above)]
-- The rate is right, but ten games are too few. A level without games is unsure too.
#guard offTarget road [(98,100),(5,10)] == [("tower",1/2,.unsure),("meadow",0,.unsure)]
#guard restless road [1,1/2,7/10] (15/100) == []
#guard restless road [1,1/2,64/100] (15/100) == [("tower","meadow")]
#guard restless road [1,1/2,65/100] (15/100) == []
-- The last level needs no rest.
#guard restless (road.take 2) [1,1/2] (15/100) == []
#guard unskilled ["a","b"] [1/2,1/2] [3/4,11/20] (1/10) == [("b",1/20)]
#guard average [1,2,6] == 3 && average [] == 0

/-! ## Luck: equal rates are all luck, and rates of zero and one are none. -/
#guard luckPart [1/2,1/2] == 1 && luckPart [0,1] == 0 && luckPart [1,1] == 1 && luckPart [1/4,3/4] == 3/4

/-! ## Limits -/
def games : List (Array Nat) := [#[5,3,0],#[5,4,2,1,0],#[5,5,4,3,2,2],#[5,1,1,1,0]]
#guard games.map need? == [some 2,some 4,none,some 4]
#guard scoreIn 1 games == (0,4) && scoreIn 2 games == (1,4) && scoreIn 3 games == (1,4) && scoreIn 4 games == (3,4) && scoreIn 100 games == (3,4)
#guard limitFor (3/4) games 10 == some 4 && limitFor 1 games 10 == none && limitFor 0 games 0 == some 0
#guard around 3 1 games == (1/4,1/4,3/4) && around 0 1 [#[0]] == (1,1,1)
-- With three moves, three games are lost, and two of them miss one item.
#guard nearLosses 3 1 games == 2/3 && nearLosses 3 0 games == 0 && nearLosses 4 5 [#[1,0]] == 0
-- A game that ended early keeps its last value.
#guard nearLosses 9 2 [#[5,2]] == 1 && nearLosses 9 1 [#[5,2]] == 0
example (l : List (Array Nat)) : (scoreIn 8 l).1 ≤ (scoreIn 10 l).1 := scoreIn_mono (by decide) l
end GamelibTest.LevelCases
