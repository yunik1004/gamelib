import Gamelib.Time.Schedule.Streak

/-! Compare timed streaks with a direct scan of each candidate sequence. -/

namespace GamelibTest.TimeStreak
open Gamelib.Window

private def ten := (List.range 10).map (fun i => (i * 6,true))

#guard streakTicks [] == [[]]
#guard streakTicks [(3,true),(2,false),(1,true),(3,false)] == [[1],[3],[]]
#guard firstStreak? 10 2 [] == none
#guard firstStreak? 10 0 ten == none
#guard firstStreak? 0 1 ten == none
#guard firstStreak? 1 2 [(4,true),(4,false),(4,true)] == none
#guard firstStreak? 1 2 [(4,true),(4,true),(4,false)] == some 4
#guard firstStreak? 1 2 [(4,false),(4,true),(4,true)] == some 4
#guard firstStreak? 55 10 ten.reverse == some 54
#guard firstStreak? 54 10 ten == none
#guard firstStreak? 55 10 ((21,false) :: ten) == none
#guard firstStreak? 4 2 [(9,true),(0,true),(7,true)] == some 9
#guard firstStreak? 3 2 [(4,true),(1,false),(3,true),(1,true),(2,true)] == some 2
#guard firstStreak? 1 2 [(10^40,true),(0,true),(10^40,true)] == some (10^40)

example (w n : Nat) (events : List (Nat × Bool)) (z : Nat)
    (hit : firstStreak? w n events = some z) :
    ∀ run ∈ streakTicks events, ∀ t < z,
      (run.filter fun s => s ≤ t && t < s + w).length < n :=
  ((firstStreak?_eq_some w n events z).mp hit).2.2

example (w n : Nat) (events : List (Nat × Bool)) (d : Nat) (hn : 0 < n)
    (run : List Nat) (mem : run ∈ streakTicks events)
    (h : n ≤ (run.filter fun s => s ≤ d && d < s+w).length) :
    ∃ z, firstStreak? w n events = some z ∧ z ≤ d :=
  (firstStreak?_by w n events d).mpr ⟨hn,run,mem,d,Nat.le_refl _,h⟩

private def logs : Nat → List (List (Nat × Bool))
  | 0 => [[]]
  | k+1 => (logs k).flatMap fun tail =>
    (List.range 6).map fun i => (i / 2,i % 2 == 0) :: tail

-- The sample uses ticks zero through two. Visit them in order and preserve ties.
private def oracle (w n : Nat) (events : List (Nat × Bool)) : Option Nat := do
  guard (n > 0)
  let ordered := (List.range 3).flatMap fun t => events.filter (·.1 == t)
  (List.range ordered.length).findSome? fun i => do
    let xs := (ordered.drop i).take n
    guard (xs.length == n && xs.all Prod.snd)
    let beginTick ← xs.head?
    let lastTick ← xs.getLast?
    guard (lastTick.1 - beginTick.1 < w)
    return lastTick.1

#guard (List.range 5).all fun k => (logs k).all fun events =>
  (List.range 4).all fun w => (List.range 6).all fun n =>
    firstStreak? w n events == oracle w n events

#guard firstStreak? 1 2 (List.replicate 100000 (1,false) ++ [(1,true),(1,true)]) == some 1
#guard firstStreak? 1 100000 (List.replicate 100000 (1,true)) == some 1

end GamelibTest.TimeStreak
