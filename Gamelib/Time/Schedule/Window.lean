import Gamelib.Core.Foundation.Types

/-! Half-open time windows and their common active ticks. -/

namespace Gamelib

/-- Half-open windows allow adjacent appointments to share a boundary. -/
structure Window where
  start : Nat
  stop : Nat
  ordered : start < stop := by first | decide | omega | split <;> omega
  deriving Repr, DecidableEq
instance : Inhabited Window := ⟨⟨0,1,by decide⟩⟩

/-- Build a half-open window from runtime ticks. Reject equal or reversed bounds. -/
def Window.ofBounds? (start stop : Nat) : Option Window :=
  if h : start < stop then some ⟨start,stop,h⟩ else none

@[simp] theorem Window.ofBounds?_eq_none (start stop : Nat) :
    ofBounds? start stop = none ↔ stop ≤ start := by
  unfold ofBounds?
  split <;> simp_all

theorem Window.ofBounds?_eq_some (start stop : Nat) (w : Window) :
    ofBounds? start stop = some w ↔ start = w.start ∧ stop = w.stop := by
  cases w
  unfold ofBounds?
  split <;> simp <;> grind

def Window.active (w : Window) (t : Nat) : Bool := w.start ≤ t && t < w.stop
def Window.overlap (w v : Window) : Bool := w.start < v.stop && v.start < w.stop

theorem Window.shared (a b : Window) :
    a.overlap b ↔ ∃ t, a.active t ∧ b.active t := by
  have := a.ordered
  have hb := b.ordered
  simp [active,overlap]
  constructor
  · intro h; exact ⟨max a.start b.start, by omega⟩
  · rintro ⟨t,h⟩; omega

/-- Keep every tick in a closed interval. A singleton becomes a one-tick window. -/
def Interval.toWindow (span : Interval Nat) : Window :=
  ⟨span.first,span.last + 1,Nat.lt_succ_of_le span.ordered⟩

/-- Convert a nonempty window to closed bounds. -/
def Window.toInterval (w : Window) : Interval Nat :=
  ⟨w.start,w.stop - 1,by have := w.ordered; omega⟩

theorem Interval.toWindow_active (span : Interval Nat) (t : Nat) :
    span.toWindow.active t ↔ span.contains t := by
  simp only [Interval.toWindow,Window.active,Interval.contains,Bool.and_eq_true,decide_eq_true_eq,
    Nat.lt_succ_iff]
  exact and_congr (iff_of_eq decide_eq_true_eq) Iff.rfl

@[simp] theorem Interval.toWindow_toInterval (span : Interval Nat) :
    span.toWindow.toInterval = span := by
  rfl

@[simp] theorem Window.toInterval_toWindow (w : Window) :
    w.toInterval.toWindow = w := by
  have := w.ordered
  simp [Window.toInterval,Interval.toWindow,Nat.sub_add_cancel (show 1 ≤ w.stop by omega)]

theorem Window.toInterval_contains (w : Window) (t : Nat) :
    w.toInterval.contains t ↔ w.active t := by
  rw [← Interval.toWindow_active, Window.toInterval_toWindow]

namespace Window

/-- Each event occurs once at an unknown tick in its window. Return `some true`
if the first event always occurs earlier, or `some false` if it never does.
Return `none` if the answer depends on the ticks. Allow all pairs of ticks. -/
def strictlyBefore? (a b : Window) : Option Bool :=
  if a.stop ≤ b.start then some true
  else if b.stop ≤ a.start + 1 then some false
  else none

theorem strictlyBefore?_eq_true_iff (a b : Window) :
    a.strictlyBefore? b = some true ↔ ∀ x y, a.active x → b.active y → x < y := by
  have ha := a.ordered
  have hb := b.ordered
  simp [strictlyBefore?, active]
  constructor
  · intros; omega
  · intro h
    have := h (a.stop - 1) b.start (by omega) (by omega)
    omega

theorem strictlyBefore?_eq_false_iff (a b : Window) :
    a.strictlyBefore? b = some false ↔ ∀ x y, a.active x → b.active y → y ≤ x := by
  have ha := a.ordered
  have hb := b.ordered
  simp [strictlyBefore?, active]
  constructor
  · intro h x y; split at h <;> simp_all <;> intros <;> omega
  · intro h
    have := h a.start (b.stop - 1) (by omega) (by omega)
    split <;> simp <;> omega

theorem strictlyBefore?_eq_none_iff (a b : Window) :
    a.strictlyBefore? b = none ↔
      (∃ x y, a.active x ∧ b.active y ∧ x < y) ∧
      (∃ x y, a.active x ∧ b.active y ∧ y ≤ x) := by
  have h : a.strictlyBefore? b = none ↔
      a.strictlyBefore? b ≠ some false ∧ a.strictlyBefore? b ≠ some true := by
    cases a.strictlyBefore? b with
    | none => simp
    | some r => cases r <;> simp
  simp [h, strictlyBefore?_eq_false_iff, strictlyBefore?_eq_true_iff]

private def scanBurst (width : Nat) : List Nat → List Nat → Option Nat
  | [], _ => none
  | x :: xs, ends =>
    match ends.head?.filter (fun y => y < x + width) with
    | some y => some y
    | none => scanBurst width xs ends.tail

/-- Return the first tick with at least `count` events in the last `width`
ticks, including the current tick. Times can arrive in any order. Equal
timestamps count separately. Zero width or count gives no result. -/
def firstBurst? (width count : Nat) (ticks : List Nat) : Option Nat :=
  match count with
  | 0 => none
  | n + 1 =>
    let ordered := ticks.mergeSort
    scanBurst width ordered (ordered.drop n)

/-- The event at index `n` is the earliest time with more than `n` arrivals. -/
private theorem arrived {xs : List Nat} (sorted : xs.Pairwise (· ≤ ·)) (t n : Nat) :
    n < (xs.filter (· ≤ t)).length ↔ ∃ y, xs[n]? = some y ∧ y ≤ t := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨lo,tail⟩ := List.pairwise_cons.mp sorted
    by_cases h : x ≤ t
    · cases n with
      | zero => simp [h]
      | succ n => simpa [List.filter_cons,h] using ih tail n
    · have empty : xs.filter (· ≤ t) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        have := lo y hy
        simp; omega
      simp only [List.filter_cons, decide_eq_false h, Bool.false_eq_true, ite_false, empty,
        List.length_nil, Nat.not_lt_zero, false_iff, not_exists]
      rintro y ⟨hy,ht⟩
      have mem := List.mem_of_getElem? hy
      rcases List.mem_cons.mp mem with rfl | mem
      · omega
      · have := lo y mem
        omega

private def recent (xs : List Nat) (width t : Nat) :=
  (xs.filter (fun s => s ≤ t && t < s + width)).length

private theorem filterRecent (xs : List Nat) (width t : Nat) :
    recent xs width t ≤ (xs.filter (· ≤ t)).length := by
  unfold recent
  rw [← List.filter_filter]
  exact (List.filter_sublist.filter _).length_le

private theorem scanBurst_spec (width n d : Nat) {xs : List Nat} (sorted : xs.Pairwise (· ≤ ·)) :
    (∃ z, scanBurst width xs (xs.drop n) = some z ∧ z ≤ d) ↔
      ∃ t, t ≤ d ∧ n < recent xs width t := by
  induction xs with
  | nil => simp [scanBurst,recent]
  | cons x xs ih =>
    obtain ⟨lo,tail⟩ := List.pairwise_cons.mp sorted
    have inRange (t : Nat) (ht : t < x + width) :
        recent (x :: xs) width t = ((x :: xs).filter (· ≤ t)).length := by
      unfold recent
      rw [← List.filter_filter]
      congr 2
      apply List.filter_eq_self.mpr
      intro y hy
      rcases List.mem_cons.mp hy with rfl | mem
      · simpa using ht
      · have := lo y mem
        simp; omega
    rw [scanBurst, List.head?_drop, List.tail_drop, List.drop_succ_cons]
    cases result : ((x :: xs)[n]?).filter (fun y => y < x + width) with
    | some y =>
      have ⟨index,within⟩ := Option.filter_eq_some_iff.mp result
      simp only [Option.some.injEq]
      constructor
      · rintro ⟨_,rfl,h⟩
        refine ⟨y,h,?_⟩
        rw [inRange y (of_decide_eq_true within), arrived sorted]
        exact ⟨y,index,Nat.le_refl y⟩
      · rintro ⟨t,ht,found⟩
        obtain ⟨z,hz,le⟩ := (arrived sorted t n).mp
          (Nat.lt_of_lt_of_le found (filterRecent _ _ _))
        rw [index] at hz
        exact ⟨z,Option.some.inj hz,Nat.le_trans le ht⟩
    | none =>
      rw [ih tail]
      constructor
      · rintro ⟨t,ht,h⟩
        exact ⟨t,ht,Nat.lt_of_lt_of_le h
          (List.Sublist.length_le ((List.sublist_cons_self x xs).filter _))⟩
      · rintro ⟨t,ht,h⟩
        refine ⟨t,ht,?_⟩
        by_cases inside : t < x + width
        · rw [inRange t inside, arrived sorted] at h
          obtain ⟨y,hy,le⟩ := h
          simp [hy] at result
          omega
        · simpa [recent,List.filter_cons,inside] using h

/-- A positive target is reached by the deadline exactly when some tick up
to that deadline has enough events with ages strictly below the width. -/
theorem firstBurst?_by (width count : Nat) (ticks : List Nat) (deadline : Nat) :
    (∃ z, firstBurst? width count ticks = some z ∧ z ≤ deadline) ↔
      0 < count ∧ ∃ t, t ≤ deadline ∧
        count ≤ (ticks.filter fun s => s ≤ t && t < s + width).length := by
  cases count with
  | zero => simp [firstBurst?]
  | succ n =>
    have sorted : ticks.mergeSort.Pairwise (· ≤ ·) := by
      simpa using (List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
        (by simp; omega) (by simp; omega) ticks)
    rw [firstBurst?, scanBurst_spec width n deadline sorted]
    simp only [Nat.succ_pos, true_and, recent]
    refine exists_congr fun t => and_congr_right fun _ => ?_
    rw [((List.mergeSort_perm ticks _).filter _).length_eq]
    rfl

@[simp] theorem firstBurst?_zero_count (width : Nat) (ticks : List Nat) :
    firstBurst? width 0 ticks = none := rfl

@[simp] theorem firstBurst?_zero_width (count : Nat) (ticks : List Nat) :
    firstBurst? 0 count ticks = none := by
  cases h : firstBurst? 0 count ticks with
  | none => rfl
  | some z =>
    obtain ⟨pos,t,_,high⟩ := (firstBurst?_by 0 count ticks z).mp ⟨z,h,Nat.le_refl _⟩
    have empty : (ticks.filter fun s => s ≤ t && t < s + 0) = [] := by
      rw [List.filter_eq_nil_iff]
      simp
    rw [empty,List.length_nil] at high
    omega

/-- The result is exactly the earliest tick that meets a positive target. -/
theorem firstBurst?_eq_some (width count : Nat) (ticks : List Nat) (z : Nat) :
    firstBurst? width count ticks = some z ↔
      0 < count ∧ count ≤ (ticks.filter fun s => s ≤ z && z < s + width).length ∧
      ∀ t < z, (ticks.filter fun s => s ≤ t && t < s + width).length < count := by
  constructor
  · intro h
    obtain ⟨pos,t,ht,found⟩ := (firstBurst?_by width count ticks z).mp ⟨z,h,Nat.le_refl _⟩
    have first (a : Nat) (ha : a < z) :
        (ticks.filter fun s => s ≤ a && a < s + width).length < count := by
      apply Nat.lt_of_not_ge
      intro hits
      obtain ⟨y,hy,le⟩ := (firstBurst?_by width count ticks a).mpr ⟨pos,a,Nat.le_refl _,hits⟩
      rw [h] at hy
      cases hy
      omega
    have eq : t = z := by
      apply Classical.byContradiction
      intro ne
      exact Nat.not_le_of_gt (first t (by omega)) found
    exact ⟨pos,eq ▸ found,first⟩
  · rintro ⟨pos,hits,first⟩
    obtain ⟨y,hy,le⟩ := (firstBurst?_by width count ticks z).mpr ⟨pos,z,Nat.le_refl _,hits⟩
    obtain ⟨_,t,ht,found⟩ := (firstBurst?_by width count ticks y).mp ⟨y,hy,Nat.le_refl _⟩
    have eq : y = z := by
      apply Classical.byContradiction
      intro ne
      exact Nat.not_le_of_gt (first t (by omega)) found
    rw [hy,eq]

end Window

end Gamelib
