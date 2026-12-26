import Gamelib.Time.Voices.Measurement

/-! Process arrivals in booking order with one admission rule. Get the trace, the durations and the missed minimums. -/

namespace Gamelib.VoicePool

/-- A rule that decides about each arrival. `Stealing.rule` and `Grouped.rule` are the supplied rules. -/
structure Admission (T : Type) where
  /-- Given the current survivors and one arrival, return the new survivors
  and at most one rejected or interrupted voice. -/
  admit : List (Voice T) → Voice T → List (Voice T) × Option (Voice T)
  /-- The rule neither invents a voice nor drops one without a report. -/
  perm : ∀ active v, ((admit active v).1 ++ (admit active v).2.toList).Perm (v :: active)

namespace Admission
variable {T : Type} (rule : Admission T)

private def batch (active lost : List (Voice T)) : List (Voice T) → List (Voice T) × List (Voice T)
  | [] => (active,lost.reverse)
  | v :: vs =>
    let next := rule.admit active v
    batch next.1 (next.2.toList ++ lost) vs

private def run (active : List (Voice T)) (acc : List (Frame T)) :
    List (Nat × List (Voice T)) → List (Frame T)
  | [] => acc.reverse
  | (t,starts) :: rest =>
    let next := rule.batch (active.filter fun v => v.slot.active t) [] starts
    run next.1 (⟨t,next.1,next.2⟩ :: acc) rest

/-- Process starts one by one. A later arrival can displace an earlier one
at the same tick before the frame becomes audible. -/
def frames (schedule : Prepared T) := rule.run [] [] schedule.arrivalsAtTicks

private theorem batch_invariant (P : List (Voice T) → List (Voice T) → Prop)
    (step : ∀ active lost v, P active lost →
      P (rule.admit active v).1 (lost ++ (rule.admit active v).2.toList))
    (active lost incoming : List (Voice T)) (ok : P active lost.reverse) :
    P (rule.batch active lost incoming).1 (rule.batch active lost incoming).2 := by
  induction incoming generalizing active lost with
  | nil => exact ok
  | cons v vs ih =>
    rw [batch]
    apply ih
    cases h : (rule.admit active v).2 <;> simpa [h] using step active lost.reverse v ok

/-- Prove a property of survivors and losses in each frame. Expire old
voices before the first arrival. Reset the loss list at each new tick. -/
theorem frames_invariant (schedule : Prepared T) (P : List (Voice T) → List (Voice T) → Prop)
    (initial : P [] [])
    (expire : ∀ active lost t, P active lost → P (active.filter fun v => v.slot.active t) [])
    (step : ∀ active lost v, P active lost →
      P (rule.admit active v).1 (lost ++ (rule.admit active v).2.toList)) :
    ∀ f ∈ rule.frames schedule, P f.playing f.lost := by
  suffices ∀ (bs : List (Nat × List (Voice T))) (active lost : List (Voice T))
      (acc : List (Frame T)), P active lost →
      (∀ f ∈ acc, P f.playing f.lost) →
      ∀ f ∈ rule.run active acc bs, P f.playing f.lost from
    this _ [] [] [] initial (by simp)
  intro bs
  induction bs with
  | nil => simp [run]
  | cons b rest ih =>
    obtain ⟨t,starts⟩ := b
    intro active lost acc valid prior
    have ok := rule.batch_invariant P step _ [] starts (expire active lost t valid)
    rw [run]
    exact ih _ _ _ ok (List.forall_mem_cons.mpr ⟨ok,prior⟩)

private theorem batch_perm (active lost incoming : List (Voice T)) :
    ((rule.batch active lost incoming).1 ++ (rule.batch active lost incoming).2).Perm
      (active ++ lost ++ incoming) := by
  induction incoming generalizing active lost with
  | nil => simpa [batch] using (List.reverse_perm lost).append_left active
  | cons v vs ih =>
    rw [batch]
    refine (ih _ _).trans ?_
    rw [← List.append_assoc]
    exact (((rule.perm active v).append_right lost).append_right vs).trans
      (by simpa using (List.perm_middle (a := v) (l₁ := active ++ lost) (l₂ := vs)).symm)

variable {I : Type} [DecidableEq I] (bus : I) (bookings : List (Booking I T))

private theorem run_acc (active : List (Voice T)) (acc : List (Frame T))
    (batches : List (Nat × List (Voice T))) :
    rule.run active acc batches = acc.reverse ++ rule.run active [] batches := by
  induction batches generalizing active acc with
  | nil => simp [run]
  | cons b rest ih =>
    obtain ⟨t,starts⟩ := b
    simp only [run]
    rw [ih _ (_ :: acc),ih _ [_]]
    simp

/-- Agreement below a capacity suffices for identical playback and loss order
when each batch of survivors and losses fits that capacity. -/
theorem frames_congr (other : Admission T) (schedule : Prepared T) (cap : Nat)
    (bounded : ∀ f ∈ rule.frames schedule, (f.playing ++ f.lost).length ≤ cap)
    (same : ∀ active v, active.length < cap → rule.admit active v = other.admit active v) :
    rule.frames schedule = other.frames schedule := by
  have agree (active lost starts : List (Voice T))
      (fits : active.length + starts.length ≤ cap) :
      rule.batch active lost starts = other.batch active lost starts := by
    induction starts generalizing active lost with
    | nil => rfl
    | cons v vs ih =>
      rw [List.length_cons] at fits
      have len := (rule.perm active v).length_eq
      rw [List.length_append,List.length_cons] at len
      rw [batch,batch,← same active v (by omega)]
      exact ih _ _ (by omega)
  unfold frames at bounded ⊢
  generalize schedule.arrivalsAtTicks = batches at bounded ⊢
  suffices ∀ active, (∀ f ∈ rule.run active [] batches, (f.playing ++ f.lost).length ≤ cap) →
      rule.run active [] batches = other.run active [] batches from this [] bounded
  clear bounded
  induction batches with
  | nil => intro _ _; rfl
  | cons b rest ih =>
    obtain ⟨t,starts⟩ := b
    intro active bound
    rw [run,run_acc] at bound
    simp only [List.reverse_singleton,List.singleton_append,List.forall_mem_cons] at bound
    obtain ⟨fits,tail⟩ := bound
    rw [(rule.batch_perm _ [] starts).length_eq,List.append_nil,List.length_append] at fits
    rw [run,run,rule.run_acc,other.run_acc,← agree _ [] starts fits,ih _ tail]

/-- Every active or arriving request occurs exactly once among survivors
and losses at that tick. A lost voice never resumes. -/
theorem follows_frames :
    Follows (requests bus bookings) [] (times (requests bus bookings))
      (rule.frames (prepare bus bookings)) := by
  unfold frames
  rw [prepared_ticks]
  generalize requests bus bookings = vs
  suffices ∀ (ts : List Nat) (active : List (Voice T)),
      Follows vs active ts (rule.run active []
        (ts.map fun t => (t,vs.filter fun v => v.slot.start == t))) from this _ _
  intro ts
  induction ts with
  | nil => intro active; exact .nil
  | cons t ts ih =>
    intro active
    simp only [List.map_cons]
    rw [run,run_acc]
    refine .cons ?_ (ih _)
    simpa only [List.append_nil] using rule.batch_perm
      (active.filter fun v => v.slot.active t) [] (vs.filter fun v => v.slot.start == t)

theorem frame_source (f : Frame T) (mem : f ∈ rule.frames (prepare bus bookings)) :
    ∀ v ∈ f.playing ++ f.lost, v ∈ requests bus bookings ∧ v.slot.active f.tick :=
  (rule.follows_frames bus bookings).source (by simp) f mem

/-- Uninterrupted playback ticks in booking order, including zero for
requests lost on arrival. -/
def durations := traceDurations bus bookings (rule.frames (prepare bus bookings))

theorem durations_order :
    (rule.durations bus bookings).map Prod.fst = requests bus bookings :=
  traceDurations_order ..

theorem duration_spec {v : Voice T} {n : Nat} (m : (v,n) ∈ rule.durations bus bookings) :
    v ∈ requests bus bookings ∧ n ≤ v.slot.stop - v.slot.start ∧
    ((n = v.slot.stop - v.slot.start ∧ ∀ f ∈ rule.frames (prepare bus bookings), v ∉ f.lost) ∨
      ∃ f ∈ rule.frames (prepare bus bookings), v ∈ f.lost ∧
        f.tick = v.slot.start + n ∧ f.tick < v.slot.stop) :=
  traceDuration_spec bus bookings _ (fun f h w lost =>
    rule.frame_source bus bookings f h w (List.mem_append_right _ lost)) m

/-- The reported interval matches the final survivors at every tick. -/
theorem duration_iff {v : Voice T} {n : Nat} (m : (v,n) ∈ rule.durations bus bookings)
    (tick : Nat) :
    v ∈ snapshot (rule.frames (prepare bus bookings)) tick ↔
      v.slot.start ≤ tick ∧ tick < v.slot.start + n :=
  (rule.follows_frames bus bookings).duration_iff bus bookings m tick

variable (need : Voice T → Nat)

/-- Every requested tick from the start of each booking survives admission. -/
def Meets : Prop :=
  ∀ v ∈ requests bus bookings, ∀ t, v.slot.start ≤ t → t < v.slot.start + need v →
    v ∈ snapshot (rule.frames (prepare bus bookings)) t

/-- Return each voice whose playback ended before its required duration. -/
def shortfalls :=
  (rule.durations bus bookings).filter fun (v,n) => n < need v

theorem shortfalls_empty_iff :
    rule.shortfalls bus bookings need = [] ↔ rule.Meets bus bookings need :=
  (rule.follows_frames bus bookings).shortfalls_empty_iff bus bookings need

end Admission
end Gamelib.VoicePool
