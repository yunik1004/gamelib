import Gamelib.Time.Schedule.Window

/-! Check rolling event counts against an independent scan of every tick. -/

namespace GamelibTest.TimeBurst

open Gamelib.Window

#guard firstBurst? 5 1 [] == none
#guard firstBurst? 5 0 [1,2,3] == none
#guard firstBurst? 0 2 [1,1] == none
#guard firstBurst? 1 1 [4,3,1] == some 1
#guard firstBurst? 1 3 [7,0,7,7,1] == some 7
#guard firstBurst? 1 2 [1,2,3] == none
#guard firstBurst? 2 2 [1,2,3] == some 2
#guard firstBurst? 6 3 [6,2,0] == none
#guard firstBurst? 6 3 [0,2,6,7,8] == some 7
#guard firstBurst? 7 3 [6,2,0] == some 6
#guard firstBurst? 100 4 [1,2,3] == none
#guard firstBurst? 3 2 [10^30,0,10^30+1] == some (10^30+1)

example (w n : Nat) (xs : List Nat) (z : Nat) (h : firstBurst? w n xs = some z) :
    ∀ t < z, (xs.filter fun s => s ≤ t && t < s+w).length < n :=
  ((firstBurst?_eq_some w n xs z).mp h).2.2

example (w n : Nat) (xs : List Nat) (d : Nat) (hn : 0 < n)
    (h : n ≤ (xs.filter fun s => s ≤ d && d < s+w).length) :
    ∃ z, firstBurst? w n xs = some z ∧ z ≤ d :=
  (firstBurst?_by w n xs d).mpr ⟨hn,d,Nat.le_refl _,h⟩

private def oracle (w n : Nat) (xs : List Nat) : Option Nat :=
  if n == 0 then none else
    (List.range (xs.foldl max 0 + 1)).find? fun t =>
      n ≤ xs.countP (fun s => s ≤ t && t - s < w)

private def logs : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (logs k).flatMap fun tail => (List.range 4).map (· :: tail)

-- All lengths from zero through five. Include all orders and repeated ticks.
#guard (List.range 6).all fun k => (logs k).all fun xs =>
  (List.range 6).all fun w => (List.range 7).all fun n =>
    firstBurst? w n xs == oracle w n xs

#guard firstBurst? 2 3 ((List.range 100000).reverse ++ [99999]) == some 99999
#guard firstBurst? 1 100000 (List.replicate 100000 7) == some 7

end GamelibTest.TimeBurst
