import Std.Data.HashMap
import Std.Data.HashSet

/-! Group projected values by key while preserving input order within each group. -/

namespace Gamelib

variable {A K V : Type} [BEq K] [Hashable K] (key : A → K) (value : A → V)

/-- Sum natural amounts by key without storing a list of values for each key.
Repeated rows contribute each time. A key with total zero stays in the table.
Use `[k]?` to distinguish it from a missing key. -/
def sumByKey (amount : A → Nat) (xs : List A) : Std.HashMap K Nat :=
  xs.foldr (fun x table =>
    let k := key x
    table.insert k (table[k]?.getD 0 + amount x)) ∅

theorem sumByKey_lookup [LawfulBEq K] (amount : A → Nat) (xs : List A) (k : K) :
    (sumByKey key amount xs)[k]?.getD 0 =
      ((xs.filter fun x => key x == k).map amount).sum := by
  induction xs with
  | nil => simp [sumByKey]
  | cons x xs ih =>
    unfold sumByKey at ih ⊢
    simp only [List.foldr_cons,Std.HashMap.getElem?_insert]
    by_cases h : key x = k <;> simp [h,ih]
    exact Nat.add_comm _ _

theorem mem_sumByKey [LawfulBEq K] (amount : A → Nat) (xs : List A) (k : K) :
    k ∈ sumByKey key amount xs ↔ ∃ x ∈ xs, key x = k := by
  induction xs with
  | nil => simp [sumByKey]
  | cons x xs ih =>
    unfold sumByKey at ih ⊢
    simp [ih]

/-- Count each key without retaining its rows. Missing keys have count zero via `getD 0`. -/
def countByKey (xs : List A) : Std.HashMap K Nat :=
  sumByKey key (fun _ => 1) xs

theorem countByKey_lookup [LawfulBEq K] (xs : List A) (k : K) :
    (countByKey key xs)[k]?.getD 0 = (xs.map key).count k := by
  rw [countByKey, sumByKey_lookup]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : key x = k <;> simp [h,ih,Nat.add_comm]

/-- Keep rows whose key occurs exactly once, in input order. Count the keys
once. Two identical rows exclude each other. Values need no equality test. -/
def uniqueRowsBy (xs : List A) : List A :=
  let counts := countByKey key xs
  xs.filter fun x => counts[key x]?.getD 0 == 1

theorem uniqueRowsBy_eq_filter [LawfulBEq K] (xs : List A) :
    uniqueRowsBy key xs = xs.filter fun x => (xs.map key).count (key x) == 1 := by
  simp only [uniqueRowsBy, countByKey_lookup]

theorem mem_uniqueRowsBy_iff [LawfulBEq K] (xs : List A) (x : A) :
    x ∈ uniqueRowsBy key xs ↔ x ∈ xs ∧ (xs.map key).count (key x) = 1 := by
  rw [uniqueRowsBy_eq_filter, List.mem_filter, beq_iff_eq]

/-- Store every value under its key, including duplicates. Use `id` to retain
whole rows. The hash table does not specify an iteration order across keys. -/
def groupValuesByKey (xs : List A) : Std.HashMap K (List V) :=
  xs.foldr (fun x m => m.alter (key x) (fun old => some (value x :: old.getD []))) ∅

theorem groupValuesByKey_lookup [LawfulBEq K] (xs : List A) (k : K) :
    (groupValuesByKey key value xs).getD k [] =
      (xs.filter fun x => key x == k).map value := by
  induction xs with
  | nil => simp [groupValuesByKey]
  | cons x xs ih =>
    unfold groupValuesByKey at *
    simp only [Std.HashMap.getD_eq_getD_getElem?] at *
    by_cases eq : key x = k <;> simp [Std.HashMap.getElem?_alter,eq,ih]

theorem mem_groupValuesByKey [LawfulBEq K] (xs : List A) (k : K) :
    k ∈ groupValuesByKey key value xs ↔ ∃ x ∈ xs, key x = k := by
  induction xs with
  | nil => simp [groupValuesByKey]
  | cons x xs ih =>
    unfold groupValuesByKey at ih ⊢
    simp [Std.HashMap.mem_alter,ih]
    grind

theorem groupValuesByKey_id [LawfulBEq K] (xs : List A) (k : K) :
    (groupValuesByKey key id xs).getD k [] = xs.filter fun x => key x == k := by
  simp [groupValuesByKey_lookup]

theorem groupValuesByKey_snd [LawfulBEq K] [DecidableEq K] (xs : List (K × V)) (k : K) :
    (groupValuesByKey Prod.fst Prod.snd xs).getD k [] =
      xs.filterMap fun p => if p.1 = k then some p.2 else none := by
  rw [groupValuesByKey_lookup]
  induction xs with
  | nil => rfl
  | cons p ps ih => by_cases h : p.1 = k <;> simp [h,ih]

/-- Read one value for each requested key, in request order. Build one index
for the batch. Return `none` if a requested key has zero or multiple rows,
even when the values agree. Repeated requests repeat the value. Ignore
duplicates for other keys. An empty request returns `some []`. -/
def lookupUniqueMany? (keys : List K) (rows : List (K × V)) : Option (List V) :=
  if keys.isEmpty then some [] else
    let index := groupValuesByKey Prod.fst Prod.snd rows
    keys.mapM fun k => match index.getD k [] with
      | [v] => some v
      | _ => none

section Distinct
variable [BEq V] [Hashable V]

private def setsByKey (xs : List A) : Std.HashMap K (Std.HashSet V) :=
  xs.foldr (fun x table =>
    let k := key x
    table.insert k (((table[k]?).getD ∅).insert (value x))) ∅

/-- Count each distinct value once per key. A value can contribute to several
keys. Use `[k]?.getD 0` to read zero for an absent key. -/
def countDistinctByKey (xs : List A) : Std.HashMap K Nat :=
  (setsByKey key value xs).map fun _ values => values.size

private theorem mem_setsByKey [LawfulBEq K] [LawfulBEq V] (xs : List A) (k : K) (v : V) :
    v ∈ ((setsByKey key value xs)[k]?.getD ∅) ↔
      ∃ x ∈ xs, key x = k ∧ value x = v := by
  induction xs with
  | nil => simp [setsByKey]
  | cons x xs ih =>
    unfold setsByKey at *
    simp only [List.foldr_cons,Std.HashMap.getElem?_insert]
    by_cases h : key x = k <;> simp [h,ih] <;> grind

theorem countDistinctByKey_lookup [LawfulBEq K] [LawfulBEq V] (xs : List A) (k : K) :
    (countDistinctByKey key value xs)[k]?.getD 0 =
      (Std.HashSet.ofList ((xs.filter fun x => key x == k).map value)).size := by
  have eq : (countDistinctByKey key value xs)[k]?.getD 0 =
      ((setsByKey key value xs)[k]?.getD ∅).size := by
    simp only [countDistinctByKey,Std.HashMap.getElem?_map]
    cases (setsByKey key value xs)[k]? <;> rfl
  rw [eq]
  apply Std.HashSet.Equiv.size_eq
  apply Std.HashSet.equiv_iff_forall_mem_iff.mpr
  intro v
  simp [mem_setsByKey,and_assoc]

end Distinct

end Gamelib
