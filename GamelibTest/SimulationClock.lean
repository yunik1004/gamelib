import Gamelib.Simulation.Clock

open Gamelib.System

private def timers := (Clock.countdown.pair (Clock.byTick (· + 2) : Clock Nat)).pausable

#guard timers.advance (false,3,1) 0 == (false,3,1)
#guard timers.advance (false,3,1) 3 == (false,0,7)
#guard timers.advance (false,3,1) 5 == (false,0,11)
#guard timers.advance (true,3,1) 5 == (true,3,1)

example (s : Nat × Nat) (a b : Nat) :
    timers.advance (timers.advance (false,s) a) b = timers.advance (false,s) (a+b) :=
  timers.add _ _ _

#guard Clock.countdownWithRefills? 0 0 [] == none
#guard Clock.countdownWithRefills? 8 0 [(0,8)] == none
#guard Clock.countdownWithRefills? 8 9 [(1,0)] == none
#guard Clock.countdownWithRefills? 8 8 [] == some 8
#guard Clock.countdownWithRefills? 8 8 [(7,2),(2,0)] == some 1
#guard Clock.countdownWithRefills? 8 8 [(7,2),(3,8)] == none
#guard Clock.countdownWithRefills? 8 2 [(0,100),(8,1)] == none
#guard Clock.countdownWithRefills? 8 2 [(0,100),(7,0)] == some 1
#guard Clock.countdownWithRefills? (10^80) (10^80) [(10^80-1,2)] == some 3
#guard Clock.countdownWithRefills? 2 2 (List.replicate 50000 (1,1)) == some 2

-- Compare with one tick at a time. An expired clock cannot receive a bonus.
private def reference (cap start : Nat) (events : List (Nat × Nat)) : Option Nat := do
  guard (start ∈ List.range' 1 cap)
  let mut left := start
  for (ticks,bonus) in events do
    for _ in [:ticks] do
      left := left - 1
      guard (left != 0)
    for _ in [:bonus] do
      if left < cap then left := left + 1
  return left

private def events := (List.range 4).flatMap fun d => (List.range 4).map (d, ·)
#guard (List.range 4).all fun cap => (List.range 5).all fun initial =>
  events.all fun a => events.all fun b =>
    Clock.countdownWithRefills? cap initial [a,b] == reference cap initial [a,b]

example (cap initial : Nat) (xs ys : List (Nat × Nat)) :
    Clock.countdownWithRefills? cap initial (xs ++ ys) =
      (Clock.countdownWithRefills? cap initial xs).bind (fun n =>
        Clock.countdownWithRefills? cap n ys) :=
  Clock.countdownWithRefills?_append ..

example {cap initial n : Nat} {xs : List (Nat × Nat)}
    (ok : Clock.countdownWithRefills? cap initial xs = some n) : 0 < n ∧ n ≤ cap :=
  Clock.countdownWithRefills?_bounds ok
