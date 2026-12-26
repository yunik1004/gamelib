import Gamelib.Simulation.Showdown

open Gamelib

namespace ShowdownTest

/-- Rock, paper and scissors with a double prize for the rock. -/
def hands : Contest Nat Nat := .zeroSum [0,1,2] [0,1,2] (fun a b => Distribution.certain (a,b)) fun (a,b) =>
  if a = b then 0 else if (a+3-b)%3 = 1 then (if a = 0 then 2 else 1) else -(if b = 0 then 2 else 1)
def even : Distribution Nat := ⟨[(0,1),(1,1),(2,1)],by decide⟩
#guard hands.pureEquilibria == []
#guard (hands.equilibria.map fun (x,_) => hands.floor? x) == [some 0]
#guard (hands.equilibria.map fun (_,y) => hands.ceiling? y) == [some 0]
-- The even mix is not the best one.
#guard (hands.floor? even).any (· < 0) && (hands.ceiling? even).any (0 < ·)
-- The learned mixes prove narrow limits.
#guard (hands.learn? 3000).any fun (x,y) => ((hands.floor? x).any (-1/20 ≤ ·)) && (hands.ceiling? y).any (· ≤ 1/20)
#guard (hands.learn? 0).isNone
/-- The same game from the seat of the other player. -/
def flip (g : Contest Nat Nat) : Contest Nat Nat := ⟨g.columns,g.rows,fun b a => ((g.payoff a b).2,(g.payoff a b).1)⟩
-- Both seats get the same worth, learn the same mixes and prove the same limits.
def lopsided (seed : Nat) : Contest Nat Nat := .zeroSum [0,1,2] [0,1,2,3] (fun a b => Distribution.certain (a,b)) fun (a,b) => (((seed+3)*(5*a+7*b+a*b*seed+1))%11 : Nat) - 5
#guard (hands :: (List.range 12).map lopsided).all fun g =>
  let sort (l : List Rat) := l.mergeSort (· ≤ ·)
  sort (g.equilibria.filterMap fun (x,_) => g.floor? x) == sort ((flip g).equilibria.filterMap fun (_,y) => ((flip g).ceiling? y).map (-·)) &&
    ((g.learn? 200).map fun (x,y) => (g.floor? x,g.ceiling? y)) == ((flip g).learn? 200).map fun (y,x) => (((flip g).ceiling? x).map (-·),((flip g).floor? y).map (-·))
#guard ((⟨[],[0],fun _ _ => (0,0)⟩ : Contest Nat Nat).learn? 5).isNone
#guard ((⟨[0],[],fun _ _ => (0,0)⟩ : Contest Nat Nat).floor? (.certain 0)).isNone

/-- Both players have three coins and place one bid in each of two rounds. The greater bid wins a point. The state holds the coins and the points. -/
def bids : Showdown (Nat × Nat × Int) Nat Nat := {
  rows := fun s => List.range (s.1+1),columns := fun s => List.range (s.2.1+1),score := fun s => s.2.2
  next := fun (a,b,p) x y => .certain (a-x,b-y,p + (if y < x then 1 else if x < y then -1 else 0))}
def states : List (Nat × Nat × Int) := (List.range 4).flatMap fun a => (List.range 4).flatMap fun b => [-2,-1,0,1,2].map fun p => (a,b,p)
def answer (s : Nat × Nat × Int) (ticks : Nat) : Rat × Rat := let t := (bids.solve states 4 50 ticks)[s]?; (t.map fun x => (x.low,x.high)).getD (9,9)
#guard answer (3,3,0) 0 == (0,0)
#guard answer (3,3,0) 1 == (0,0)
#guard answer (3,3,0) 2 == (0,0)
#guard answer (3,2,0) 1 == (1,1)
#guard answer (1,0,1) 2 == (2,2)
-- With small tables only, the limits stay limits and may be apart.
#guard let t := (bids.solve states 1 60 2)[((3,2,0) : Nat × Nat × Int)]?; t.any fun x => x.low ≤ (answer (3,2,0) 2).1 && (answer (3,2,0) 2).2 ≤ x.high
-- A final state has no choice.
#guard ((({bids with over := fun _ => true} : Showdown (Nat × Nat × Int) Nat Nat).solve states 4 50 2)[((3,2,1) : Nat × Nat × Int)]?).any fun x => x.low == 1 && x.high == 1 && x.row.isNone

end ShowdownTest
