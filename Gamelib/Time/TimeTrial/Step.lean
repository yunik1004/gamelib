import Gamelib.Space.Crossing
import Gamelib.Time.TimeTrial
import Gamelib.Time.Order
import Gamelib.Time.PausePlan

/-! Feed checkpoint marks into a time trial: offsets within a step, or a log with wall time and planned pauses. -/

namespace Gamelib.TimeTrial
variable {G : Type} {p : PausePlan} (idx : p.Index)

/-- Change a log with wall ticks into crossings with active ticks. A mark during a pause does not count. The next
mark that counts gets the active time before it. `wall` is the wall tick of the start or of the last mark before the log. Reject a log that goes back in time, also after the finish. -/
def crossings (wall : Nat) : Timeline Nat (Mark G) → Option (List (Crossing G))
  | [] => some []
  | x :: xs =>
    if x.atTime < wall then none
    else if idx.paused x.atTime then (crossings x.atTime xs).map fun
      | [] => []
      | c :: cs => {c with ticks := idx.elapsed x.atTime - idx.elapsed wall + c.ticks} :: cs
    else (crossings x.atTime xs).map (⟨idx.elapsed x.atTime - idx.elapsed wall,x.event⟩ :: ·)

/-- Exactly the marks outside of the pauses count. -/
theorem crossings_marks {wall : Nat} {log : Timeline Nat (Mark G)} {out : List (Crossing G)} (h : crossings idx wall log = some out) :
    out.map Crossing.mark = (log.filter fun x => !p.paused x.atTime).map Timed.event := by
  induction log generalizing wall out with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [crossings] at h
    split at h
    · contradiction
    · split at h
      all_goals
        rename_i pause
        obtain ⟨rest,ok,rfl⟩ := Option.map_eq_some_iff.mp h
        have tail := ih ok
        rw [idx.paused_eq] at pause
      · rw [List.filter_cons,ite_eq_right (by simp [pause]),← tail]
        cases rest <;> rfl
      · rw [List.filter_cons,ite_eq_left (by simpa using pause),List.map_cons,List.map_cons,tail]

end Gamelib.TimeTrial

namespace Gamelib.TimeTrial.State
variable {G : Type} [DecidableEq G] (s : State G)

/-- Add the unspent part of the frame only if the race is still running. -/
private def elapse (state : State G) (ticks : Nat) : State G :=
  if state.pending.isEmpty then state else {state with current := state.current + ticks}

private def frame (duration previous : Nat) (state : State G) :
    Timeline Nat (Mark G) → Option (State G)
  | [] => some (elapse state (duration - previous))
  | x :: xs =>
    if previous ≤ x.atTime ∧ x.atTime ≤ duration then
      frame duration x.atTime (state.cross ⟨x.atTime - previous,x.event⟩) xs
    else none

/-- Supply tick offsets from the beginning of the frame, including zero and
the duration. Equal offsets keep input order. Reject a backward or out-of-range
offset even after the finish. A finished timer ignores the rest of the frame. -/
def advance (duration : Nat) (events : Timeline Nat (Mark G)) : Option (State G) :=
  frame duration 0 s events

/-- Sweep the triggers and convert each exact fraction to a tick offset using
the caller's clock. A cutoff filters triggers only. Supply the active duration
separately if a collision also stops the clock. -/
def sweep (duration : Nat) (toTick : Rat → Nat) (mode : Gamelib.Crossing)
    (triggers : List (Gamelib.Crossing.Trigger (Mark G))) (cutoff : Option Rat := none) :=
  s.advance duration ((mode.sweep triggers cutoff).map fun x => ⟨toTick x.atTime,x.event⟩)

private theorem frame_iff (duration previous : Nat) (events : Timeline Nat (Mark G)) :
    (frame duration previous s events).isSome ↔
      TimeOrder.checkFrom Timed.atTime previous events ∧ ∀ x ∈ events, x.atTime ≤ duration := by
  induction events generalizing s previous with
  | nil => simp [frame,TimeOrder.checkFrom]
  | cons x xs ih =>
    rw [frame]
    split <;> simp [ih,TimeOrder.checkFrom] <;> grind

theorem advance_isSome_iff (duration : Nat) (events : Timeline Nat (Mark G)) :
    (s.advance duration events).isSome ↔
      events.Pairwise (fun a b => a.atTime ≤ b.atTime) ∧ ∀ x ∈ events, x.atTime ≤ duration := by
  rw [advance,frame_iff,← TimeOrder.check,TimeOrder.check_iff]

variable {duration previous : Nat} {events : Timeline Nat (Mark G)} {next : State G}

private theorem frame_elapsed (ok : frame duration previous s events = some next) :
    (s.elapsed ≤ next.elapsed ∧ next.elapsed ≤ s.elapsed + (duration - previous)) ∧
    (next.pending ≠ [] → next.elapsed = s.elapsed + (duration - previous)) ∧
    (s.pending = [] → next = s) := by
  induction events generalizing s previous with
  | nil =>
    simp only [frame,Option.some.injEq] at ok
    subst next
    by_cases done : s.pending = [] <;> simp [elapse,done,elapsed] <;> omega
  | cons x xs ih =>
    rw [frame] at ok
    split at ok
    · obtain ⟨bounds,active,frozen⟩ := ih _ ok
      by_cases done : s.pending = []
      · simp [cross,done] at frozen
        simp [frozen,done]
      · simp only [elapsed_cross,ite_eq_right done] at bounds active
        exact ⟨by omega,fun h => by have := active h; omega,fun h => (done h).elim⟩
    · contradiction

theorem advance_elapsed_bounds (ok : s.advance duration events = some next) :
    s.elapsed ≤ next.elapsed ∧ next.elapsed ≤ s.elapsed + duration :=
  (s.frame_elapsed ok).1

theorem advance_elapsed_of_pending (ok : s.advance duration events = some next)
    (pending : next.pending ≠ []) : next.elapsed = s.elapsed + duration :=
  (s.frame_elapsed ok).2.1 pending

theorem advance_frozen (ok : s.advance duration events = some next)
    (done : s.pending = []) : next = s :=
  (s.frame_elapsed ok).2.2 done

private theorem frame_marks (ok : frame duration previous s events = some next) :
    ∃ xs : List (Crossing G), xs.map Crossing.mark = events.map Timed.event ∧
      next.pending = (s.resume xs).pending := by
  induction events generalizing s previous with
  | nil =>
    simp only [frame,Option.some.injEq] at ok
    subst next
    exact ⟨[],rfl,by unfold elapse; split <;> rfl⟩
  | cons x xs ih =>
    rw [frame] at ok
    split at ok
    · obtain ⟨ys,marks,pending⟩ := ih _ ok
      exact ⟨⟨x.atTime - previous,x.event⟩ :: ys,by simp [marks],pending⟩
    · contradiction

/-- Completion depends on the order of the marks, including ties at one tick. -/
theorem advance_done_iff (ok : s.advance duration events = some next) :
    next.pending = [] ↔ s.pending.Sublist (events.map Timed.event) := by
  obtain ⟨xs,marks,pending⟩ := s.frame_marks ok
  rw [pending,s.done_iff,marks]

variable {toTick : Rat → Nat} {mode : Gamelib.Crossing}
  {triggers : List (Gamelib.Crossing.Trigger (Mark G))} {cutoff : Option Rat}

/-- A nondecreasing clock on the unit interval that fits in this frame
always accepts the sweep. Several crossings may map to the same tick. -/
theorem sweep_isSome (clock : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → toTick a ≤ toTick b)
    (fits : toTick 1 ≤ duration) :
    (s.sweep duration toTick mode triggers cutoff).isSome := by
  have bounds (x : Timed Rat (Mark G)) (hx : x ∈ mode.sweep triggers cutoff) :
      0 ≤ x.atTime ∧ x.atTime ≤ 1 := by
    obtain ⟨⟨_,_,hit,_⟩,_⟩ := (mode.mem_sweep_iff triggers cutoff x).mp hx
    have b := mode.fraction_bounds hit
    cases mode <;> grind
  rw [sweep,advance_isSome_iff,List.pairwise_map]
  constructor
  · exact (mode.sweep_ordered triggers cutoff).imp_of_mem fun a b h =>
      clock _ _ (bounds _ a).1 h (bounds _ b).2
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have b := bounds x hx
    exact Nat.le_trans (clock _ _ b.1 b.2 (by decide)) fits

/-- After a successful clock conversion, the remaining route must appear
as an ordered subsequence of the sweep for the trial to finish. -/
theorem sweep_done_iff (ok : s.sweep duration toTick mode triggers cutoff = some next) :
    next.pending = [] ↔
      s.pending.Sublist ((mode.sweep triggers cutoff).map Timed.event) := by
  unfold sweep at ok
  simpa [List.map_map,Function.comp_def] using s.advance_done_iff ok

private def completion {T : Type} : List (Mark G) → Timeline T (Mark G) → Option T
  | [], _ | _, [] => none
  | expected :: rest, x :: xs =>
    if x.event = expected then
      if rest.isEmpty then some x.atTime else completion rest xs
    else completion (expected :: rest) xs

/-- Find the timestamp of the first event that completes the remaining route.
Supply events in travel order. Use the input order to break ties.
An empty route gives no new finish. This function does not check the clock. -/
def finishAt? {T : Type} (events : Timeline T (Mark G)) : Option T :=
  completion s.pending events

private theorem completion_iff {T : Type} (marks : List (Mark G))
    (events : Timeline T (Mark G)) :
    (completion marks events).isSome ↔
      marks ≠ [] ∧ marks.Sublist (events.map Timed.event) := by
  induction events generalizing marks with
  | nil => cases marks <;> simp [completion]
  | cons x xs ih =>
    cases marks with
    | nil => simp [completion]
    | cons m ms =>
      by_cases eq : x.event = m
      · cases ms <;> simp [completion,eq,List.cons_sublist_cons,ih]
      · simp [completion,eq,ih,List.sublist_cons_iff,Ne.symm eq]

theorem finishAt?_isSome_iff {T : Type} (events : Timeline T (Mark G)) :
    (s.finishAt? events).isSome ↔
      s.pending ≠ [] ∧ s.pending.Sublist (events.map Timed.event) :=
  completion_iff _ _

private theorem completion_append {T : Type} (marks : List (Mark G))
    (front rest : Timeline T (Mark G)) (t : T)
    (hit : completion marks front = some t) :
    completion marks (front ++ rest) = some t := by
  induction front generalizing marks with
  | nil => cases marks <;> simp [completion] at hit
  | cons x xs ih =>
    cases marks with
    | nil => contradiction
    | cons m ms =>
      simp only [List.cons_append,completion] at hit ⊢
      by_cases eq : x.event = m
      · rw [ite_eq_left eq] at hit ⊢
        split at hit
        · rwa [ite_eq_left ‹ms.isEmpty = true›]
        · rw [ite_eq_right ‹¬ms.isEmpty = true›]
          exact ih _ hit
      · rw [ite_eq_right eq] at hit ⊢
        exact ih _ hit

/-- Later events cannot replace the first finish. -/
theorem finishAt?_append {T : Type} (front rest : Timeline T (Mark G)) (t : T)
    (hit : s.finishAt? front = some t) : s.finishAt? (front ++ rest) = some t :=
  completion_append s.pending front rest t hit

/-- Keep the exact fraction of the step for a new finish. Compare these
fractions before you round lap times to ticks. A cutoff excludes its endpoint. -/
def sweepFinish? (mode : Gamelib.Crossing)
    (triggers : List (Gamelib.Crossing.Trigger (Mark G))) (cutoff : Option Rat := none) :=
  s.finishAt? (mode.sweep triggers cutoff)

/-- Every successful clock conversion reports the same completion status. -/
theorem sweepFinish?_iff (ok : s.sweep duration toTick mode triggers cutoff = some next) :
    (s.sweepFinish? mode triggers cutoff).isSome ↔
      s.pending ≠ [] ∧ next.pending = [] := by
  rw [sweepFinish?,finishAt?_isSome_iff,s.sweep_done_iff ok]

end Gamelib.TimeTrial.State
