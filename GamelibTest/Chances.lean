import Gamelib.Core.Probability.Chances
import Gamelib.Core.Probability.Evolution

open Gamelib

namespace ChancesTest

/-- A walk on the numbers zero to three. The ends hold the walker. -/
def walk (n : Nat) : Distribution Nat := if n = 0 ∨ n = 3 then .certain n else ⟨[(n-1,1),(n+1,2)],by simp⟩
def after (k : Nat) : Chances Nat := (Chances.certain 1).chain (fun _ => walk) k

#guard (after 0).chance (· = 1) == 1
#guard (after 1).chance (· = 0) == 1/3
#guard (after 2).chance (· = 3) == 4/9
#guard (after 2).chance (· = 2) == 0
-- Equal outcomes share one row, so a long chain stays small.
#guard (after 60).rows.size ≤ 4
-- The same chain with tickets gives the same chances.
#guard [0,1,2,3].all fun n => (after 9).chance (· = n) == ((Distribution.certain 1).evolve walk 9).probability (· == n)
-- The walker ends at three with the chance four of seven, and a finite chain stays below it.
#guard (after 60).chance (· = 3) < 4/7 && 4/7 - (after 60).chance (· = 3) < 1/1000000
#guard ((after 1).map (· % 2)).rows.size == 1
#guard (Chances.ofDistribution (⟨[(1,0),(2,3),(2,1)],by decide⟩ : Distribution Nat)).chance (· = 2) == 1
#guard (after 1).variance (fun n => n) == 8/9
-- The number of the step reaches the step.
#guard ((Chances.certain 0).chain (fun k n => .certain (10*n+k)) 4).chance (· = 123) == 1

example (k : Nat) (event : Nat → Bool) : (after k).chance event + (after k).chance (fun n => !event n) = 1 := Chances.chance_not ..

end ChancesTest
