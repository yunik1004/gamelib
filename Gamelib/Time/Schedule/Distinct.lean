import Gamelib.Core.Grouping.Distinct
import Gamelib.Core.Grouping.Hashed
import Gamelib.Time.Capacity.Excess
import Gamelib.Time.Runs.Merge
import Std.Data.HashMap

/-! Find the earliest overlap of enough distinct labels in fixed or variable windows. -/

namespace Gamelib.Window

variable {K : Type} [BEq K] [Hashable K]

private structure Scan (K : Type) [BEq K] [Hashable K] where
  expiry : Std.HashMap K Nat := ∅
  spans : List (Booking Unit K) := []

private def Scan.atTick (s : Scan K) (t : Nat) := Capacity.activeAt () s.spans t

section

variable {T : Type} (beginAt finish : T → Nat)

-- A nested window must not shorten the expiry of an earlier window.
-- Add only the uncovered part of a label's time span.
private def addEvent (e : T × K) (s : Scan K) : Scan K :=
  let old := s.expiry.getD e.2 0
  let start := max (beginAt e.1) old
  let stop := finish e.1
  let spans := if h : start < stop then ⟨(),e.2,⟨start,stop,h⟩⟩ :: s.spans else s.spans
  ⟨s.expiry.insert e.2 (max stop old), spans⟩

private def latestFirst (events : List (T × K)) :=
  events.mergeSort fun a b => beginAt b.1 ≤ beginAt a.1

private def firstOverlap? (count : Nat) (events : List (T × K)) : Option Nat :=
  match count with
  | 0 => none
  | n+1 =>
    let scan := (latestFirst beginAt events).foldr (addEvent beginAt finish) {}
    let capacity : Capacity K := {limit := n}
    capacity.firstOverload? () scan.spans

private theorem atTick_add (e : T × K) (s : Scan K) (t : Nat) :
    (addEvent beginAt finish e s).atTick t =
      if beginAt e.1 ≤ t ∧ s.expiry.getD e.2 0 ≤ t ∧ t < finish e.1
      then e.2 :: s.atTick t else s.atTick t := by
  unfold Scan.atTick addEvent
  dsimp only
  split
  · simp [Capacity.activeAt, List.filter_cons, active, Nat.max_le, apply_ite, and_assoc]
  · split <;> first | omega | rfl

private structure Valid (events : List (T × K)) (s : Scan K) : Prop where
  nodup : ∀ t, (s.atTick t).Nodup
  mem : ∀ t k, k ∈ s.atTick t ↔ ∃ e ∈ events, e.2 = k ∧ beginAt e.1 ≤ t ∧ t < finish e.1
  future : ∀ t, (∀ e ∈ events, beginAt e.1 ≤ t) → ∀ k, k ∈ s.atTick t ↔ t < s.expiry.getD k 0

variable [LawfulBEq K]

private theorem valid_add {events : List (T × K)} {s : Scan K} (v : Valid beginAt finish events s)
    (e : T × K) (later : ∀ b ∈ events, beginAt b.1 ≤ beginAt e.1) : Valid beginAt finish (e::events) (addEvent beginAt finish e s) := by
  have known (t : Nat) (h : beginAt e.1 ≤ t) := v.future t fun b m => Nat.le_trans (later b m) h
  have membership (t : Nat) (k : K) :
      k ∈ (addEvent beginAt finish e s).atTick t ↔ (e.2 = k ∧ beginAt e.1 ≤ t ∧ t < finish e.1) ∨ k ∈ s.atTick t := by
    rw [atTick_add]
    split
    · rename_i on
      simp [on.1,on.2.2,eq_comm]
    · rename_i off
      refine ⟨Or.inr, fun h => h.elim ?_ id⟩
      rintro ⟨rfl,le,lt⟩
      exact (known t le _).mpr (by omega)
  constructor
  · intro t
    rw [atTick_add]
    split
    · rename_i on
      exact List.nodup_cons.mpr ⟨fun h => Nat.not_lt.mpr on.2.1 ((known t on.1 _).mp h),v.nodup t⟩
    · exact v.nodup t
  · intro t k
    simp [membership, v.mem]
  · intro t later' k
    have le := later' e (by simp)
    rw [membership, known t le]
    simp only [addEvent,Std.HashMap.getD_insert,beq_iff_eq]
    by_cases same : e.2 = k
    · subst k
      simp [le]
      omega
    · simp [same]

private theorem valid_fold (events : List (T × K))
    (sorted : events.Pairwise fun a b => beginAt b.1 ≤ beginAt a.1) :
    Valid beginAt finish events (events.foldr (addEvent beginAt finish) {}) := by
  induction events with
  | nil => constructor <;> simp [Scan.atTick,Capacity.activeAt]
  | cons e events ih =>
    obtain ⟨later,pairs⟩ := List.pairwise_cons.mp sorted
    exact valid_add beginAt finish (ih pairs) e later

private theorem active_count (n : Nat) (events : List (T × K)) (t : Nat) :
    (Capacity.mk n (fun _ : K => 1)).loadAt ()
        ((latestFirst beginAt events).foldr (addEvent beginAt finish) {}).spans t =
      countDistinct ((events.filter fun e => beginAt e.1 ≤ t && t < finish e.1).map Prod.snd) := by
  have sorted : (latestFirst beginAt events).Pairwise fun a b => beginAt b.1 ≤ beginAt a.1 := by
    exact (List.pairwise_mergeSort (le := fun a b : T × K => beginAt b.1 ≤ beginAt a.1)
      (by simp; intros; omega) (by simp; intros; omega) events).imp fun h => of_decide_eq_true h
  have v := valid_fold beginAt finish _ sorted
  let s := (latestFirst beginAt events).foldr (addEvent beginAt finish) {}
  have units (xs : List K) : (Capacity.mk n (fun _ : K => 1)).load xs = xs.length := by
    induction xs <;> simp_all [Capacity.load, sumBy, Nat.add_comm]
  unfold Capacity.loadAt
  rw [units]
  change (s.atTick t).length = _
  rw [← (countDistinct_eq_length_iff (s.atTick t)).mpr (v.nodup t)]
  apply Std.HashSet.Equiv.size_eq
  apply Std.HashSet.equiv_iff_forall_mem_iff.mpr
  intro k
  simp only [Std.HashSet.mem_ofList, List.contains_iff_mem]
  change k ∈ s.atTick t ↔ _
  rw [v.mem]
  simp [latestFirst, and_comm, and_assoc]

private theorem firstOverlap?_first (count : Nat) (events : List (T × K)) :
    Capacity.FirstAt (fun t => 0 < count ∧ count ≤ countDistinct
      ((events.filter fun e => beginAt e.1 ≤ t && t < finish e.1).map Prod.snd))
      (firstOverlap? beginAt finish count events) := by
  cases count with
  | zero => simp [firstOverlap?, Capacity.FirstAt]
  | succ n =>
    let c : Capacity K := {limit := n}
    let bookings := ((latestFirst beginAt events).foldr (addEvent beginAt finish) {}).spans
    have h := c.firstOverload_spec () bookings
    change Capacity.FirstAt _ (c.firstOverload? () bookings)
    cases eq : c.firstOverload? () bookings <;> rw [eq] at h <;>
      simp [Capacity.FirstAt, c, bookings, active_count, Nat.succ_le_iff] at h ⊢ <;> exact h

end

/-- Find the first tick with at least `count` distinct active labels.
Supply half-open windows and labels in any order. Overlapping windows of
one label count once. Zero count gives no result. Use a lawful equality
and a compatible hash for labels. -/
def firstDistinctOverlap? (count : Nat) (events : List (Window × K)) : Option Nat :=
  firstOverlap? Window.start Window.stop count events

/-- Find the first tick with at least `count` distinct labels in the last
`width` ticks, including the current tick. Each pair contains a tick and a
label. Input order does not matter. Each label counts once per window.
A later occurrence can keep it active longer. Zero width or count gives
no result. Use a lawful equality and a compatible hash for labels. -/
def firstDistinctBurst? (width count : Nat) (events : List (Nat × K)) : Option Nat :=
  if width == 0 then none else firstOverlap? id (· + width) count events

private def labelRuns (events : List (Window × K)) :=
  let groups := groupValuesByKey Prod.snd Prod.fst events
  groups.keys.flatMap fun k => (runs (groups.getD k [])).map (·,k)

/-- Find the earliest start of a hold by at least `count` distinct labels.
The same labels must stay active for all `duration` ticks. Adjacent or
overlapping windows of one label form a continuous hold. Supply half-open
windows in any order. Zero duration or count gives no result. -/
def firstDistinctHold? (duration count : Nat) (events : List (Window × K)) : Option Nat :=
  match duration with
  | 0 => none
  | extra + 1 => firstOverlap? Window.start (fun w => w.stop - extra) count (labelRuns events)

variable [LawfulBEq K]

/-- The first qualifying tick has enough distinct active labels.
With no result, no tick meets the positive threshold. -/
theorem firstDistinctOverlap?_first (count : Nat) (events : List (Window × K)) :
    Capacity.FirstAt (fun t => 0 < count ∧
      count ≤ countDistinct ((events.filter fun e => e.1.active t).map Prod.snd))
      (firstDistinctOverlap? count events) :=
  firstOverlap?_first Window.start Window.stop count events

/-- The result is the first tick whose rolling window reaches the required
number of distinct labels. With no result, no tick qualifies. -/
theorem firstDistinctBurst?_first (width count : Nat) (events : List (Nat × K)) :
    Capacity.FirstAt (fun t => 0 < count ∧
      count ≤ countDistinct ((events.filter fun e => e.1 ≤ t && t < e.1+width).map Prod.snd))
      (firstDistinctBurst? width count events) := by
  cases width with
  | zero =>
    have empty (t : Nat) :
        (events.filter fun e => e.1 ≤ t && t < e.1) = [] := by
      simp [List.filter_eq_nil_iff]
    simp [firstDistinctBurst?, Capacity.FirstAt, empty, countDistinct_eq, distinctFirst_eq]
    omega
  | succ w => exact firstOverlap?_first id (· + (w+1)) count events

private theorem continuous_run (ws : List Window) (t extra : Nat) :
    (∃ w ∈ runs ws, w.start ≤ t ∧ t < w.stop - extra) ↔
      ∀ i < extra + 1, ∃ w ∈ ws, w.active (t + i) := by
  obtain ⟨sep,active⟩ := runs_spec ws
  constructor
  · rintro ⟨w,m,lo,hi⟩ i bound
    exact (active _).mp ⟨w,m,by simp [Window.active]; omega⟩
  · intro all
    obtain ⟨w,m,on⟩ := (active _).mpr (all 0 (by omega))
    simp [Window.active] at on
    refine ⟨w,m,on.1,?_⟩
    apply Classical.byContradiction
    intro late
    obtain ⟨v,n,next⟩ := (active _).mpr (all (w.stop - t) (by omega))
    simp [Window.active] at next
    rcases separated_cases sep m n with rfl | left | right <;> omega

private theorem hold_count (events : List (Window × K)) (t extra : Nat) :
    countDistinct (((labelRuns events).filter fun e =>
      e.1.start ≤ t && t < e.1.stop - extra).map Prod.snd) =
    countDistinct ((events.map Prod.snd).filter fun k => (List.range (extra + 1)).all fun i =>
      events.any fun e => e.2 == k && e.1.active (t + i)) := by
  apply Std.HashSet.Equiv.size_eq
  apply Std.HashSet.equiv_iff_forall_mem_iff.mpr
  intro k
  let ws := (events.filter fun x => x.2 == k).map Prod.fst
  refine Iff.trans (b := (∃ a, (a,k) ∈ events) ∧
    (∃ w ∈ runs ws, w.start ≤ t ∧ t < w.stop - extra)) ?_ ?_
  · simp [labelRuns,Std.HashMap.mem_keys,mem_groupValuesByKey,groupValuesByKey_lookup,
      ws,exists_and_left, and_comm, and_assoc, and_left_comm]
    constructor
    · rintro ⟨a,lo,hi,mem,run⟩
      exact ⟨mem,a,lo,hi,run⟩
    · rintro ⟨mem,a,lo,hi,run⟩
      exact ⟨a,lo,hi,mem,run⟩
  · rw [continuous_run]
    simp [ws,← and_assoc]

/-- The returned start is the first tick from which the same labels
cover every required tick. With no result, no start qualifies. -/
theorem firstDistinctHold?_first (duration count : Nat) (events : List (Window × K)) :
    Capacity.FirstAt (fun t => 0 < duration ∧ 0 < count ∧ count ≤ countDistinct
      ((events.map Prod.snd).filter fun k => (List.range duration).all fun i =>
        events.any fun e => e.2 == k && e.1.active (t + i)))
      (firstDistinctHold? duration count events) := by
  cases duration with
  | zero => simp [firstDistinctHold?, Capacity.FirstAt]
  | succ extra =>
    apply (firstOverlap?_first Window.start (fun w => w.stop - extra) count (labelRuns events)).congr
    intro t
    rw [hold_count]
    simp

end Gamelib.Window
