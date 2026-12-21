import Gamelib.Time.EventGrid
import Gamelib.Time.Schedule.Cycle
import Gamelib.Time.Schedule.Window

/-! Convert between absolute ticks and zero-based event indices in a cycle. -/

namespace Gamelib.Cycle
variable (c : Cycle)

theorem lt_count (i t : Nat) : i < c.count t ↔ c.due i ≤ t := by
  unfold count due
  split
  · omega
  · rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le c.positive]
    omega

theorem count_mono {a b : Nat} (le : a ≤ b) : c.count a ≤ c.count b := by
  apply Nat.le_of_not_gt
  intro bad
  have due := (c.lt_count _ a).mp bad
  exact Nat.lt_irrefl _ ((c.lt_count _ b).mpr (Nat.le_trans due le))

/-- Number of events strictly before a tick, including a possible event at zero. -/
def before (t : Nat) := if t = 0 then 0 else c.count (t-1)

theorem lt_before (i t : Nat) : i < c.before t ↔ c.due i < t := by
  cases t with
  | zero => simp [before]
  | succ t => simp [before,lt_count,Nat.lt_succ_iff]

/-- Each cycle occurrence has a distinct tick. -/
def toEventGrid : EventGrid where
  due := c.due
  firstIndex := c.before
  firstIndex_le_iff t i := by have := c.lt_before i t; omega

theorem due_mono {i j : Nat} (le : i ≤ j) : c.due i ≤ c.due j :=
  c.toEventGrid.due_mono le

/-- First event tick at or after `t`. -/
def nextTick (t : Nat) := c.toEventGrid.nextTick t

theorem nextTick_spec (t : Nat) :
    t ≤ c.nextTick t ∧ ∀ i, t ≤ c.due i → c.nextTick t ≤ c.due i :=
  c.toEventGrid.nextTick_spec t

/-- A current event requires no wait. -/
def waitTicks (t : Nat) := c.toEventGrid.waitTicks t

/-- Event indices in a half-open window. Skip earlier events by division. -/
def indices (w : Window) :=
  List.range' (c.before w.start) (c.before w.stop - c.before w.start)

theorem mem_indices (w : Window) (i : Nat) :
    i ∈ c.indices w ↔ w.active (c.due i) := by
  simp only [Window.active, Bool.and_eq_true, decide_eq_true_eq]
  exact c.toEventGrid.mem_indices w.start w.stop i

theorem before_due (i : Nat) : c.before (c.due i) = i := by
  have hi := c.lt_before i (c.due i)
  have lo := c.lt_before (i-1) (c.due i)
  have prior : i ≠ 0 → c.due (i-1) < c.due i := by
    intro ne
    simpa [Nat.sub_add_cancel (show 1 ≤ i by omega)] using c.later (i-1)
  omega

theorem before_eq_of_due (t i : Nat) (eq : t = c.due i) : c.before t = i :=
  eq.symm ▸ c.before_due i

theorem due_injective {i j : Nat} (h : c.due i = c.due j) : i = j := by
  simpa only [before_due] using congrArg c.before h

/-- Return the zero-based index at an exact event tick. Skip earlier events by division. -/
def indexAt? (t : Nat) : Option Nat :=
  let i := c.before t
  if c.due i = t then some i else none

theorem indexAt_eq_some_iff (t i : Nat) : c.indexAt? t = some i ↔ t = c.due i := by
  constructor
  · simp only [indexAt?]
    split
    · rename_i h
      intro eq
      exact h.symm.trans (congrArg c.due (Option.some.inj eq))
    · simp
  · rintro rfl
    simp [indexAt?, before_due]

theorem indexAt_eq_none_iff (t : Nat) : c.indexAt? t = none ↔ ¬ ∃ i, t = c.due i := by
  simp only [← c.indexAt_eq_some_iff]
  cases c.indexAt? t <;> simp

/-- Return the zero-based period that contains the tick. The first period
starts at `first`. Each reset tick belongs to the new period. -/
def currentIndex? (t : Nat) : Option Nat :=
  match c.count t with
  | 0 => none
  | i + 1 => some i

theorem currentIndex_eq_some_iff (t i : Nat) :
    c.currentIndex? t = some i ↔ c.due i ≤ t ∧ t < c.due (i+1) := by
  have := c.lt_count i t
  have := c.lt_count (i+1) t
  unfold currentIndex?
  split <;> simp <;> omega

/-- Count unpaid installments through tick `t` in a plan with `size` installments.
The first `paid` installments have been delivered. Missed installments remain
due. A clock rollback or a paid count above the cap gives zero. -/
def unpaidCount (size paid t : Nat) : Nat := min size (c.count t) - paid

/-- Offset zero refers to the first unpaid installment. -/
theorem lt_unpaidCount (size paid t offset : Nat) :
    offset < c.unpaidCount size paid t ↔
      paid + offset < size ∧ c.due (paid + offset) ≤ t := by
  rw [← c.lt_count]
  unfold unpaidCount
  omega

/-- After full delivery, replaying the tick or an earlier tick pays nothing. -/
theorem unpaidCount_after_payment (size paid : Nat) {t u : Nat} (le : u ≤ t) :
    c.unpaidCount size (paid + c.unpaidCount size paid t) u = 0 := by
  have := c.count_mono le
  unfold unpaidCount
  omega

/-- Return the current period only if it follows the last successful claim.
Pass `none` for a new account. Keep the old index on rejection or failed
delivery. A gap grants no credit for periods that the player skipped. -/
def claimIndex? (last : Option Nat) (t : Nat) : Option Nat :=
  (c.currentIndex? t).filter fun i => last.all (· < i)

theorem claimIndex_eq_some_iff (last : Option Nat) (t i : Nat) :
    c.claimIndex? last t = some i ↔
      c.due i ≤ t ∧ t < c.due (i+1) ∧ ∀ j ∈ last, j < i := by
  cases last <;> simp [claimIndex?, Option.filter_eq_some_iff, currentIndex_eq_some_iff, and_assoc]

/-- With the successful index saved, no tick before the next reset can pay again. -/
theorem claimIndex_reject_before_next (i t : Nat) (early : t < c.due (i+1)) :
    c.claimIndex? (some i) t = none := by
  cases h : c.claimIndex? (some i) t with
  | none => rfl
  | some j =>
    obtain ⟨lo, _, newer⟩ := (c.claimIndex_eq_some_iff _ _ _).mp h
    exact False.elim (Nat.not_le_of_lt early (Nat.le_trans (c.due_mono (newer i rfl)) lo))

open scoped Classical in
theorem filter_due (w : Window) (t : Nat) :
    ((c.indices w).filter fun i => c.due i == t) =
      if w.active t ∧ ∃ i, t = c.due i then [c.before t] else [] := by
  split
  · rename_i h
    obtain ⟨on,i,eq⟩ := h
    rw [c.before_eq_of_due t i eq]
    have mem := (c.mem_indices w i).mpr (eq ▸ on)
    have unique : (c.indices w).Nodup := List.nodup_range'
    generalize c.indices w = xs at mem unique ⊢
    induction xs with
    | nil => contradiction
    | cons a xs ih =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
      rw [List.filter_cons]
      split
      · rename_i hit
        have same : a = i := c.due_injective ((eq_of_beq hit).trans eq)
        subst a
        rw [List.filter_eq_nil_iff.mpr]
        intro b m test
        have same : b = i := c.due_injective ((eq_of_beq test).trans eq)
        exact fresh (same ▸ m)
      · apply ih _ rest
        simp at *
        grind
  · apply List.filter_eq_nil_iff.mpr
    intro i mem hit
    have := (c.mem_indices w i).mp mem
    simp at hit
    grind

end Gamelib.Cycle
