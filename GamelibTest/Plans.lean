import Gamelib.Verification.Balance.Plans

/-! Tests for the search for plans. The searches run against problems with a known answer and against problems without one. -/

namespace GamelibTest.PlanCases
open Gamelib.Lab

/-! ## Beam search: from one to a number by doubling and adding three -/
def moves (_ : Nat) : List Bool := [true,false]
def step (n : Nat) (double : Bool) : Option Nat := let m := if double then 2*n else n+3; if m ≤ 60 then some m else none
def to (goal wide depth : Nat) : Option (List Bool) := beam moves step (· == goal) (fun n => -((goal : Int)-n).natAbs) 1 wide depth
#guard to 1 4 0 == some []
#guard (to 25 8 6).any fun l => follow step 1 l == some 25
#guard (to 25 8 2).isNone
-- Three divides no number on the way, so the search finds none with any width.
#guard (to 27 200 8).isNone
-- The state with the best rank can be a dead end. A narrow beam misses a plan that exists.
#guard (to 20 1 5).isNone && (to 20 20 5).any (·.length == 4)
example (l : List Bool) (h : to 25 8 6 = some l) : l.length ≤ 6 := (beam_sound _ _ _ h).2

/-! ## Local search: a build order has a sum, an order and a length -/
def space : PlanSpace Nat := {choices := #[1,2,3,4,5,6,7,8,9],least := 1,most := 6,near := fun n => [n-1,n+1],ok := fun l => l.all fun n => 1 ≤ n && n ≤ 9}
/-- Zero only for the list 2, 7, 1, 8. The length and the order both count. -/
def far (l : List Nat) : Rat := (((l.zip [2,7,1,8]).map fun (a,b) => ((a : Int)-b).natAbs).sum+5*(((l.length : Int)-4).natAbs) : Nat)
#guard space.seek far 40 16 0 [9,9] == ([2,7,1,8],0)
#guard space.seek far 0 16 0 [9,9] == ([9,9],far [9,9])
-- The same seed gives the same plan, and the number of workers does not matter.
#guard space.seek far 5 16 1 [5] (.ofSeed 3) == space.seek far 5 16 1 [5] (.ofSeed 3) 1
-- All changes obey the limits.
#guard (List.range 300).all fun k => let l := (space.nudge [1,9,5] (.ofSeed k)).1; space.ok l && 1 ≤ l.length && l.length ≤ 6
#guard ((List.range 300).map fun k => (space.nudge [1,9,5] (.ofSeed k)).1.length).eraseDups.length == 3
#guard (List.range 300).all fun k => (space.nudge [4] (.ofSeed k)).1 != [] && (space.nudge [1,2,3,4,5,6] (.ofSeed k)).1.length ≤ 6
-- Two entries change places: the loss counts order only.
#guard ((List.range 300).map fun k => (space.nudge [1,9,5] (.ofSeed k)).1).contains [9,1,5]
-- Flat ground: all shorter lists have the same loss. The search still walks to the full length.
#guard (space.seek (fun l => if l.length == 6 then 0 else 1) 40 16 0 []).2 == 0
/-- A hill without a slope next to a small one. Starts by chance help here. -/
def trap (l : List Nat) : Rat := if l == [5,5] then 0 else if l.length == 1 then 1 else 2
#guard (space.seek trap 5 8 0 [3]).2 == 1
example (loss : List Nat → Rat) (start : List Nat) : (space.seek loss 9 9 9 start).2 ≤ loss start := space.seek_le ..
-- With `enough` the search stops at the first plan that answers the question. It keeps a start that is good enough, and it still finds what the full search finds.
#guard (space.seek (fun l => l.length) 9 9 9 [1,2] (enough := some 2)) == ([1,2],2)
#guard let far (l : List Nat) : Rat := (10-(l.sum : Rat)).abs; (space.seek far 60 8 2 [] (enough := some 0)).2 == (space.seek far 60 8 2 []).2

/-! ## Power -/
#guard powerOf (fun k => k%10 != 0) 20 == (18,20) && powerOf (fun k => k < 105) 10 100 == (5,10)
#guard (absence (fun _ => false) (fun k => k%10 != 0) 20).holds
-- One find on the design, a weak search and an empty test each break the claim.
#guard !(absence (· == 7) (fun _ => true) 20).holds
#guard !(absence (fun _ => false) (fun k => k%5 != 0) 20).holds
#guard !(absence (fun _ => false) (fun _ => true) 0).holds
end GamelibTest.PlanCases
