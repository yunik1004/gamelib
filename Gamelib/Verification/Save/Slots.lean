import Gamelib.Logic.Ranking
import Gamelib.Verification.Save.Storage

/-! Keep independent save records for caller-defined slot keys. -/

namespace Gamelib

/-- Each key identifies a save location with its own durable and temporary data. -/
structure SaveSlots (K D : Type) where
  get : K → SaveSlot D := fun _ => {}

namespace SaveSlots

variable {K D : Type} (slots : SaveSlots K D)

/-- Clear temporary data at every key. -/
def restart : SaveSlots K D := ⟨fun key => (slots.get key).restart⟩

@[simp] theorem get_restart (key : K) :
    slots.restart.get key = (slots.get key).restart := rfl

/-- Select the newest visible record that passes `valid`. Keep the first key on ties.
If a temporary record fails, skip its key. The durable copy stays hidden.
Return `none` if no visible record passes. -/
def latestValid? (keys : List K) (valid : D → Bool) (timestamp : D → Nat) : Option (K × D) :=
  bestBy? (fun a b => decide (timestamp b.2 ≤ timestamp a.2))
    (keys.filterMap fun k => ((slots.get k).read.filter valid).map (k, ·))

/-- The selected record passes the test. No other visible record that passes is newer. -/
theorem latestValid?_spec {keys : List K} {valid : D → Bool} {timestamp : D → Nat}
    {key : K} {data : D} (found : slots.latestValid? keys valid timestamp = some (key, data)) :
    key ∈ keys ∧ (slots.get key).read = some data ∧ valid data ∧
      ∀ k ∈ keys, ∀ d, (slots.get k).read = some d → valid d → timestamp d ≤ timestamp data := by
  unfold latestValid? at found
  obtain ⟨mem, best⟩ := bestBy?_spec
    (by intros; simp_all only [decide_eq_true_eq]; omega)
    (by intros; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) found
  simp only [List.mem_filterMap, Option.map_eq_some_iff, Option.filter_eq_some_iff,
    Prod.mk.injEq] at mem
  obtain ⟨k, hk, d, ⟨hd, pass⟩, rfl, rfl⟩ := mem
  refine ⟨hk, hd, pass, ?_⟩
  intro other ho value hv accept
  exact of_decide_eq_true (best (other, value) (List.mem_filterMap.mpr
    ⟨other, ho, by simp [hv, accept]⟩))

/-- Selection fails exactly when every listed slot is empty or its visible record fails. -/
theorem latestValid?_eq_none_iff (keys : List K) (valid : D → Bool) (timestamp : D → Nat) :
    slots.latestValid? keys valid timestamp = none ↔
      ∀ k ∈ keys, ∀ d, (slots.get k).read = some d → valid d = false := by
  unfold latestValid?
  rw [bestBy?_eq_head?_mergeSort
    (by intros; simp_all only [decide_eq_true_eq]; omega)
    (by intros; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
  rw [List.head?_eq_none_iff, ← List.length_eq_zero_iff, List.length_mergeSort,
    List.length_eq_zero_iff]
  simp

/-- Select the visible record with the greatest timestamp in caller units.
Keep the first key on ties. Skip empty slots and return `none` if all are empty. -/
def latest? (keys : List K) (timestamp : D → Nat) : Option (K × D) :=
  slots.latestValid? keys (fun _ => true) timestamp

/-- The selected record is visible at a listed key. No listed record is newer. -/
theorem latest?_spec {keys : List K} {timestamp : D → Nat} {key : K} {data : D}
    (found : slots.latest? keys timestamp = some (key, data)) :
    key ∈ keys ∧ (slots.get key).read = some data ∧
      ∀ k ∈ keys, ∀ d, (slots.get k).read = some d → timestamp d ≤ timestamp data := by
  unfold latest? at found
  simpa using slots.latestValid?_spec found

variable [DecidableEq K]

/-- Update one location. Other keys retain both records. -/
def write (key : K) (data : D) (result : SaveSlot.Outcome) : SaveSlots K D :=
  ⟨fun k => if k = key then (slots.get k).write data result else slots.get k⟩

@[simp] theorem get_write (key : K) (data : D) (result : SaveSlot.Outcome) :
    (slots.write key data result).get key = (slots.get key).write data result := by
  simp [write]

@[simp] theorem get_write_ne {key other : K} (data : D) (result : SaveSlot.Outcome)
    (ne : other ≠ key) :
    (slots.write key data result).get other = slots.get other := by
  simp [write,ne]

/-- Keep only this key's writes, in the original order. -/
def forKey (key : K) (history : List (K × D × SaveSlot.Outcome)) :=
  history.filterMap fun entry => if key = entry.1 then some entry.2 else none

/-- Apply a batch lazily. Each lookup scans the batch once with a single slot
as the accumulator. The batch retains the history and creates no per-write
lookup functions. -/
def writes (history : List (K × D × SaveSlot.Outcome)) : SaveSlots K D :=
  ⟨fun key => history.foldl (fun slot entry =>
    if key = entry.1 then slot.write entry.2.1 entry.2.2 else slot) (slots.get key)⟩

@[simp] theorem writes_nil : slots.writes [] = slots := rfl

theorem writes_cons (key : K) (data : D) (result : SaveSlot.Outcome)
    (history : List (K × D × SaveSlot.Outcome)) :
    slots.writes ((key,data,result) :: history) = (slots.write key data result).writes history := rfl

theorem writes_append (xs ys : List (K × D × SaveSlot.Outcome)) :
    slots.writes (xs ++ ys) = (slots.writes xs).writes ys := by
  simp [writes,List.foldl_append]

/-- Writes to other locations cannot affect the requested slot. -/
theorem get_writes (history : List (K × D × SaveSlot.Outcome)) (key : K) :
    (slots.writes history).get key = (slots.get key).writes (forKey key history) := by
  induction history generalizing slots with
  | nil => rfl
  | cons entry xs ih =>
    obtain ⟨k,d,o⟩ := entry
    rw [writes_cons,ih]
    by_cases same : key = k <;> simp [forKey,same,SaveSlot.writes]

theorem get_restart_writes (history : List (K × D × SaveSlot.Outcome)) (key : K) :
    (slots.writes history).restart.get key =
      ((slots.get key).writes (forKey key history)).restart := by
  rw [get_restart,get_writes]

end SaveSlots
end Gamelib
