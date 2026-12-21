import Gamelib.Time.Schedule.Distinct

/-! Compare fixed and variable windows with a direct scan over ticks. -/

namespace GamelibTest.TimeDistinctBurst

open Gamelib

#guard Window.firstDistinctBurst? 0 1 [(3,0)] == none
#guard Window.firstDistinctBurst? 3 0 [(3,0)] == none
#guard Window.firstDistinctBurst? 3 1 ([] : List (Nat × Nat)) == none
#guard Window.firstDistinctBurst? 1 1 [(9,"a"),(0,"a")] == some 0
#guard Window.firstDistinctBurst? 1 2 [(7,"a"),(7,"a")] == none
#guard Window.firstDistinctBurst? 1 2 [(7,"a"),(7,"b")] == some 7
#guard Window.firstDistinctBurst? 3 2 [(5,"a"),(8,"b")] == none
#guard Window.firstDistinctBurst? 3 2 [(8,"b"),(6,"a"),(5,"a")] == some 8
#guard Window.firstDistinctBurst? 3 2 [(5,"a"),(8,"a"),(9,"b")] == some 9
#guard Window.firstDistinctBurst? 3 2 [(5,"a"),(9,"a"),(8,"b")] == some 9
#guard Window.firstDistinctBurst? 4 3 [(5,1),(3,2),(7,3),(9,2),(6,2)] == some 7
#guard Window.firstDistinctBurst? 2 2 [(10^30,0),(10^30+1,1),(1,0)] == some (10^30+1)

example (xs : List (Nat × Nat)) (w n stop : Nat) :
    (Window.firstDistinctBurst? w n xs).any (· < stop) ↔
      ∃ t < stop, 0 < n ∧
        n ≤ countDistinct ((xs.filter fun e => e.1 ≤ t && t < e.1+w).map Prod.snd) :=
  (Window.firstDistinctBurst?_first w n xs).before stop

private def oracle (w n : Nat) (xs : List (Nat × Nat)) :=
  if n == 0 then none else
    (List.range 3).find? fun t =>
      let labels := (xs.filter fun e => e.1 ≤ t && t - e.1 < w).map Prod.snd
      n ≤ labels.eraseDups.length

private def logs : Nat → List (List (Nat × Nat))
  | 0 => [[]]
  | k+1 => (logs k).flatMap fun tail =>
    (List.range 6).map fun i => (i / 2, i % 2) :: tail

-- All orders of up to four events from three ticks and two labels.
#guard (List.range 5).all fun k => (logs k).all fun xs =>
  (List.range 5).all fun w => (List.range 4).all fun n =>
    Window.firstDistinctBurst? w n xs == oracle w n xs

#guard Window.firstDistinctBurst? 100000 2 ((List.range 100000).map (·,0)) == none
#guard Window.firstDistinctBurst? 100000 100000
  ((List.range 100000).reverse.map fun i => (i,i)) == some 99999

-- A nested interval must not shorten the first label's lifetime.
private def nested : List (Window × String) :=
  [({start := 7, stop := 10},"b"),({start := 2, stop := 4},"a"),
   ({start := 1, stop := 8},"a")]

#guard Window.firstDistinctOverlap? 2 nested == some 7
#guard Window.firstDistinctOverlap? 3 nested == none
#guard Window.firstDistinctOverlap? 2
  [({start := 0, stop := 5},1),({start := 5, stop := 6},2)] == none
#guard Window.firstDistinctOverlap? 2
  [({start := 0, stop := 10^30},1),({start := 10^30-1, stop := 10^30},2)] == some (10^30-1)

example (xs : List (Window × Nat)) (n stop : Nat) :
    (Window.firstDistinctOverlap? n xs).any (· < stop) ↔
      ∃ t < stop, 0 < n ∧ n ≤ countDistinct ((xs.filter fun e => e.1.active t).map Prod.snd) :=
  (Window.firstDistinctOverlap?_first n xs).before stop

private def spans : List Window :=
  [⟨0,1,by decide⟩,⟨0,2,by decide⟩,⟨0,3,by decide⟩,
   ⟨1,2,by decide⟩,⟨1,3,by decide⟩,⟨2,3,by decide⟩]

private def schedules : Nat → List (List (Window × Nat))
  | 0 => [[]]
  | k+1 => (schedules k).flatMap fun tail =>
    spans.flatMap fun w => [(w,0) :: tail, (w,1) :: tail]

-- All ordered lists of up to three windows over three ticks and two labels.
#guard (List.range 4).all fun k => (schedules k).all fun xs =>
  (List.range 4).all fun n =>
    let expected := (List.range 3).find? fun t =>
      let labels := (xs.filter fun e => e.1.active t).map Prod.snd
      0 < n && n ≤ labels.eraseDups.length
    Window.firstDistinctOverlap? n xs == expected

#guard Window.firstDistinctOverlap? 2
  ((List.range 100000).map fun i => (⟨i,i+1+2*(100000-i),by omega⟩,0)) == none

-- Count only labels present at every tick, even if the source row changes.
private def held (duration count : Nat) (xs : List (Window × Nat)) : Option Nat :=
  if duration == 0 || count == 0 then none else
    (List.range 3).find? fun start =>
      let labels := [0,1].filter fun k => (List.range duration).all fun i =>
        xs.any fun (w,label) => label == k && w.start ≤ start+i && start+i < w.stop
      count ≤ labels.length

#guard (List.range 4).all fun k => (schedules k).all fun xs =>
  (List.range 5).all fun d => (List.range 4).all fun n =>
    Window.firstDistinctHold? d n xs == held d n xs

private def base : List (Window × String) :=
  [({start := 0, stop := 6},"a"),({start := 0, stop := 3},"b")]

-- A handoff keeps two labels active per tick but changes the second label.
#guard Window.firstDistinctHold? 6 2 (({start := 3, stop := 6},"c") :: base) == none
#guard Window.firstDistinctHold? 6 2 (({start := 3, stop := 6},"b") :: base) == some 0
#guard Window.firstDistinctHold? 6 2 (({start := 2, stop := 6},"b") :: base) == some 0
#guard Window.firstDistinctHold? 6 2 (({start := 4, stop := 6},"b") :: base) == none
#guard Window.firstDistinctHold? 4 2 (({start := 4, stop := 8},"b") :: base) == none
#guard Window.firstDistinctHold? 4 2 (({start := 4, stop := 8},"b") ::
  ({start := 6, stop := 8},"a") :: base) == some 4
#guard Window.firstDistinctHold? (10^30) 1 [({start := 7, stop := 10^30+7},"a")] == some 7
#guard Window.firstDistinctHold? 100000 1
  ((List.range 100000).reverse.map fun i => (⟨i,i+1,by omega⟩,0)) == some 0

example (events : List (Window × Nat)) (duration count stop : Nat) :
    (Window.firstDistinctHold? duration count events).any (· < stop) ↔
      ∃ t < stop, 0 < duration ∧ 0 < count ∧ count ≤ countDistinct
        ((events.map Prod.snd).filter fun k => (List.range duration).all fun i =>
          events.any fun e => e.2 == k && e.1.active (t + i)) :=
  (Window.firstDistinctHold?_first duration count events).before stop

end GamelibTest.TimeDistinctBurst
