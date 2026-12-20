import Gamelib.Core.FirstHit.Comparison
import Gamelib.Core.Foundation.Lists
import Gamelib.Core.Grouping
import Gamelib.Core.Probability.Conditional
import Gamelib.Core.StableSort
import Gamelib.Core.Tickets.Count
import Gamelib.Simulation.Dynamics.Audit
import Gamelib.Simulation.Prediction.Stream
import Gamelib.Time.Admission.Fits
import Gamelib.Time.Admission.Index
import Gamelib.Time.Admission.Map
import Gamelib.Time.BookingSearch
import Gamelib.Time.LoadIndex
import Gamelib.Time.LoadIndex.Peak
import Gamelib.Time.Schedule.Debounce.Spacing
import Gamelib.Time.Spacetime.Order
import Gamelib.Time.TrackPeak.Pair
import Gamelib.Time.Voices.Admission
import Gamelib.Time.Voices.Durations
import Gamelib.Time.WeightedAdmission

namespace GamelibTest.RuleBoundaries
open Gamelib

-- No attempt costs nothing. Conditioning on mutually exclusive events gives no draws.
example : FirstHit.expectedAttempts id ([] : List (Distribution Bool)) = 0 := by
  rw [FirstHit.expectedAttempts_eq_sum]
  rfl

example (d : Distribution Bool) :
    ((d.given id).bind fun selected => selected.given not) =
      d.given (fun _ => false) := by
  rw [Distribution.given_given]
  congr 1
  funext b
  cases b <;> rfl

example (d : Distribution Bool) : d.probability not + d.probability id = 1 :=
  Distribution.probability_compl d id

private def prices : List (Nat × Nat) := [(1,2),(1,2),(2,5),(1,3)]

example : prices.eraseDups.Nodup := eraseDups_nodup prices

example : keyConflictIndexed? Prod.fst Prod.snd prices = keyConflict? Prod.fst Prod.snd prices :=
  keyConflictIndexed?_eq _ _ _

#guard (keyConflictIndexed? Prod.fst Prod.snd prices).isSome

-- Sorting by key preserves both price records and their order on ties.
example : ((prices.mergeSort (fun a b => a.1 ≤ b.1)).filter (·.1 == 1)) =
    [(1,2),(1,2),(1,3)] := by
  rw [filter_mergeSort (by simp; intros; omega) (by simp; intros; omega)]
  native_decide

private def counter : System Nat Nat Unit := ⟨0,fun s n => some ⟨s+n,[]⟩⟩

example (path : List Nat) (out : Change Nat Unit)
    (ok : counter.runFrom 0 path = some out) :
    out.state = path.foldl Nat.add 0 := by
  apply System.run_record counter id Nat.add ok
  intro _ _ _ _ _ _ _ step
  simp [counter] at step
  rw [← step]
  rfl

example (p q : counter.Prediction) (hp : p.inputs = []) (hq : q.inputs = [])
    (same : p.confirmed.size = q.confirmed.size) : p = q :=
  System.Prediction.eq_of_inputs (hp.trans hq.symm) same

private def events : Timeline Nat Nat := [⟨3,1⟩,⟨1,0⟩,⟨3,2⟩,⟨3,1⟩]

example : (Timeline.debounce id 0 events).filter (·.atTime == 3) =
    [⟨3,1⟩,⟨3,2⟩,⟨3,1⟩] := by
  rw [Timeline.debounce_zero,Timed.sort_at_tick]
  rfl

private def early : Window := ⟨0,2,by decide⟩
private def late : Window := ⟨2,4,by decide⟩
private def tasks : List (Booking Bool Nat) := [⟨true,3,early⟩,⟨true,5,late⟩]
private def cap : Capacity Nat := { limit := 5, cost := id }

-- The stop tick is free for reuse, including at the exact index horizon.
example : Window.Fits id 1 [early,late] := by
  intro t
  simp [early,late,Window.active,List.countP_cons]
  split <;> split <;> omega

#guard (Window.Admission.Internal.step id 1 late [early]).length == 2
#guard (Window.Admission.Internal.step id 0 early []).isEmpty

example : Window.select id 1 (tasks.map Booking.slot) =
    (Window.select Booking.slot 1 tasks).map Booking.slot :=
  Window.select_map id 1 Booking.slot tasks

private def noOverlap (a b : Booking Bool Nat × Unit) : Bool :=
  a.1.slot.stop ≤ b.1.slot.start || b.1.slot.stop ≤ a.1.slot.start

private theorem separated (a b : Booking Bool Nat × Unit)
    (h : a.1.slot.stop ≤ b.1.slot.start) : noOverlap a b := by simp [noOverlap,h]

#guard (BookingSearch.place noOverlap (fun b => [(b,())]) tasks separated).isSome
#guard (BookingSearch.place noOverlap (fun b => [(b,())]) (tasks ++ tasks) separated).isNone
#guard (BookingSearch.conflict noOverlap (fun _ => []) tasks separated).any (·.length == 1)

example : (LoadIndex.build cap true tasks 4).peakDuring late = cap.peakDuring true tasks late :=
  LoadIndex.Represents.peakDuring_eq cap true tasks
    (LoadIndex.build_represents _ _ _ _) late (by simp [late])

example : (LoadIndex.build cap true tasks 4).firstExcess late 5 = cap.firstExcess true tasks late 5 :=
  LoadIndex.Represents.firstExcess_eq cap true tasks
    (LoadIndex.build_represents _ _ _ _) late 5 (by simp [late])

#guard (LoadIndex.build cap true tasks 4).firstExcess late 4 == some (2,5)
#guard (LoadIndex.build cap true tasks 4).firstExcess late 5 == none

private def tracks : Cadence.Mix Bool :=
  ⟨[false,true],fun k => ⟨if k then 1 else 0,2,by decide⟩,fun _ => 1,2,by decide,
    fun _ _ => Nat.dvd_refl _⟩

private def earliest (target : Nat) :=
  Cadence.Mix.Internal.pairDemand tracks target ⟨tracks.cycle false,1⟩ ⟨tracks.cycle true,1⟩

#guard earliest 0 == some 0 && earliest 1 == some 0 && earliest 2 == none

private def refuse : VoicePool.Admission Nat := fun active next => (active,some next)

#guard (VoicePool.Admission.frames refuse (VoicePool.prepareRequests
  (VoicePool.requests true tasks))).map (·.lost.map (·.task)) == [[3],[5]]

private def pool : VoicePool Nat := ⟨1,id⟩

example : pool.durations true tasks =
    (VoicePool.requests true tasks).map (fun v => (v,v.slot.stop-v.slot.start)) :=
  VoicePool.durations_full pool true tasks (by native_decide)

example : (Booking.scheduleWithin (fun _ => 1) 1 true tasks).score = 2 := by
  rw [Booking.scheduleWithin_unit_score]
  native_decide

end GamelibTest.RuleBoundaries
