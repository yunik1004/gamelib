import Gamelib.Core.Foundation.Lists
import Gamelib.Core.Ramp
import Std.Data.HashSet

/-! Count distinct values, compare leading rows or keep the first occurrence of a key. -/

namespace Gamelib

section ValuesFor
variable {K V : Type} [BEq K]

/-- Return the values of every row with the key, in row order. Keep repeated values.
A missing key gives `[]`. Use `groupValuesByKey` for many keys over the same rows. -/
def valuesFor (key : K) (rows : List (K × V)) : List V :=
  rows.filterMap fun (k, v) => if k == key then some v else none

theorem valuesFor_eq (key : K) (rows : List (K × V)) :
    valuesFor key rows = (rows.filter (·.1 == key)).map Prod.snd := by
  induction rows with
  | nil => rfl
  | cons row rows ih => cases h : row.1 == key <;> simp_all [valuesFor]

theorem mem_valuesFor [LawfulBEq K] (key : K) (rows : List (K × V)) (v : V) :
    v ∈ valuesFor key rows ↔ (key, v) ∈ rows := by
  simp [valuesFor_eq]

theorem valuesFor_append (key : K) (xs ys : List (K × V)) :
    valuesFor key (xs ++ ys) = valuesFor key xs ++ valuesFor key ys :=
  List.filterMap_append

end ValuesFor

section Repeated
variable {K : Type} [BEq K]

/-- The values that occur more than once. Each appears one time, in order of its first occurrence. -/
def repeatedValues (xs : List K) : List K := xs.eraseDups.filter fun x => 1 < xs.count x

theorem mem_repeatedValues [LawfulBEq K] (x : K) (xs : List K) : x ∈ repeatedValues xs ↔ 1 < xs.count x := by
  simp only [repeatedValues,List.mem_filter,List.mem_eraseDups,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨List.count_pos_iff.mp (Nat.lt_trans Nat.zero_lt_one h),h⟩⟩

/-- Use the value `[]` to show that a list has no duplicate. -/
theorem repeatedValues_eq_nil [LawfulBEq K] (xs : List K) : repeatedValues xs = [] ↔ xs.Nodup := by
  simp only [List.eq_nil_iff_forall_not_mem,mem_repeatedValues,Nat.not_lt,List.nodup_iff_count]

end Repeated

section LookupUnique
variable {K V : Type} [BEq K]

/-- Return the value if exactly one row matches the key. Stop at the second match.
Missing keys and repeated keys give `none`, even when the two values agree. -/
def lookupUnique? (key : K) (xs : List (K × V)) : Option V :=
  match xs with
  | [] => none
  | (k,v) :: xs =>
    if k == key then
      if xs.any (·.1 == key) then none else some v
    else lookupUnique? key xs

theorem lookupUnique?_eq_some_iff [LawfulBEq K] (key : K) (xs : List (K × V)) (v : V) :
    lookupUnique? key xs = some v ↔ xs.filter (·.1 == key) = [(key,v)] := by
  induction xs with
  | nil => simp [lookupUnique?]
  | cons row xs ih =>
    obtain ⟨k,w⟩ := row
    by_cases h : k = key
    · subst k
      simp [lookupUnique?, List.filter_eq_nil_iff]
      grind
    · simp [lookupUnique?, h, ih]

variable [BEq V]

/-- Return the unique value for a key only if no other row uses that value.
For example, a player must have one controller and no other player can use it.
Duplicates unrelated to the selected key and value do not affect the result. -/
def lookupExclusive? (key : K) (xs : List (K × V)) : Option V :=
  (lookupUnique? key xs).filter fun v => xs.countP (·.2 == v) == 1

theorem lookupExclusive?_eq_some_iff [LawfulBEq K] [LawfulBEq V]
    (key : K) (xs : List (K × V)) (v : V) :
    lookupExclusive? key xs = some v ↔
      xs.filter (·.1 == key) = [(key,v)] ∧ xs.filter (·.2 == v) = [(key,v)] := by
  simp only [lookupExclusive?, Option.filter_eq_some_iff, lookupUnique?_eq_some_iff,
    beq_iff_eq, List.countP_eq_length_filter]
  refine and_congr_right fun found => ⟨fun one => ?_, fun h => by simp [h]⟩
  have mem : (key,v) ∈ xs.filter (·.2 == v) := by
    apply List.mem_filter.mpr
    have h : (key,v) ∈ xs.filter (·.1 == key) := by simp [found]
    exact ⟨(List.mem_filter.mp h).1, BEq.rfl⟩
  obtain ⟨row, h⟩ := List.length_eq_one_iff.mp one
  rw [h] at mem ⊢
  exact congrArg (fun p => [p]) (List.mem_singleton.mp mem).symm

end LookupUnique

section UniqueBest
variable {K V : Type} (better : K → K → Bool)

private def keepBest (tie : Option V → V → Option V)
    (leader : K × Option V) (row : K × V) : K × Option V :=
  if better row.1 leader.1 then (row.1, some row.2)
  else if better leader.1 row.1 then leader
  else (leader.1, tie leader.2 row.2)

/-- Return the value of the only row that strictly beats every other row.
Use a strict weak order such as `fun a b => decide (a < b)` for the shortest time.
An empty list or a tie for best gives `none`, even if the tied values agree.
The scan keeps the leading key after a tie so a later row can still win. -/
def uniqueBest? (rows : List (K × V)) : Option V :=
  match rows with
  | [] => none
  | (k,v)::xs => (xs.foldl (keepBest better (fun _ _ => none)) (k,some v)).2

/-- Only the winning row remains after removal of all rows it beats. -/
theorem uniqueBest?_eq_some_iff
    (irrefl : ∀ a, better a a = false)
    (trans : ∀ a b c, better a b → better b c → better a c)
    (compare : ∀ a b c, better a c → better a b ∨ better b c)
    (rows : List (K × V)) (v : V) :
    uniqueBest? better rows = some v ↔ ∃ k, rows.filter (fun p => !better k p.1) = [(k,v)] := by
  match rows with
  | [] => simp [uniqueBest?]
  | (a,w)::xs =>
    let scan := fun xs : List (K × V) => xs.foldl (keepBest better (fun _ _ => none)) (a,some w)
    have inv (k : K) (ys : List (K × V)) :
        let rest := ((a,w)::ys).filter (fun p => !better k p.1)
        (rest = [] ↔ better k (scan ys).1) ∧
        (rest = [(k,v)] ↔ k = (scan ys).1 ∧ (scan ys).2 = some v) := by
      rw [← List.reverse_reverse ys]
      generalize ys.reverse = zs
      induction zs with
      | nil =>
        simp [scan, List.filter_cons]
        grind
      | cons row zs ih =>
        obtain ⟨b,u⟩ := row
        simp only [List.reverse_cons, ← List.cons_append, List.filter_append,
          List.append_eq_nil_iff,List.append_eq_singleton_iff,ih.1,ih.2]
        simp only [scan,List.foldl_append,List.foldl_cons,List.foldl_nil,keepBest,
          List.filter_cons,List.filter_nil]
        grind
    simp only [uniqueBest?,(inv _ xs).2,scan]
    simp

variable [BEq V]

private def agree (old : Option V) (v : V) := old.filter (· == v)

/-- Return the common value of all rows tied for first place.
Use a strict weak order on keys and lawful equality on values.
An empty list or disagreement at the best rank gives `none`.
The scan reads each row once. A better key clears an earlier conflict. -/
def agreedBest? (rows : List (K × V)) : Option V :=
  match rows with
  | [] => none
  | (k,v)::xs => (xs.foldl (keepBest better agree) (k,some v)).2

/-- A leading row exists. Each row either ranks below it or ties with the same value. -/
theorem agreedBest?_eq_some_iff [LawfulBEq V]
    (irrefl : ∀ a, better a a = false)
    (trans : ∀ a b c, better a b → better b c → better a c)
    (compare : ∀ a b c, better a c → better a b ∨ better b c)
    (rows : List (K × V)) (v : V) :
    agreedBest? better rows = some v ↔ ∃ k, (k,v) ∈ rows ∧
      ∀ p ∈ rows, better k p.1 ∨ (better p.1 k = false ∧ p.2 = v) := by
  match rows with
  | [] => simp [agreedBest?]
  | (a,w)::xs =>
    let scan := fun ys : List (K × V) => ys.foldl (keepBest better agree) (a,some w)
    have inv (k : K) (ys : List (K × V)) :
        ((scan ys).2 = some v → ((scan ys).1,v) ∈ (a,w)::ys) ∧
        ((∀ p ∈ (a,w)::ys, better k p.1) ↔ better k (scan ys).1) ∧
        ((∀ p ∈ (a,w)::ys, better k p.1 ∨ (better p.1 k = false ∧ p.2 = v)) ↔
          better k (scan ys).1 ∨ (better (scan ys).1 k = false ∧ (scan ys).2 = some v)) := by
      rw [← List.reverse_reverse ys]
      generalize ys.reverse = zs
      induction zs with
      | nil => simp [scan]; grind
      | cons row zs ih =>
        simp only [List.reverse_cons, ← List.cons_append,
          List.forall_mem_append, List.forall_mem_singleton, ih.2.1, ih.2.2]
        have mem := ih.1
        clear ih
        simp only [scan,List.foldl_append,List.foldl_cons,List.foldl_nil,keepBest] at mem ⊢
        split <;> try split
        all_goals simp [agree,Option.filter_eq_some_iff] <;> grind
    change (scan xs).2 = some v ↔ _
    constructor
    · intro h
      have best := inv (scan xs).1 xs
      exact ⟨_,best.1 h,best.2.2.mpr (.inr ⟨irrefl _,h⟩)⟩
    · rintro ⟨k,hk,h⟩
      have best := inv k xs
      rcases best.2.2.mp h with lt | ⟨_,hv⟩
      · exact absurd (best.2.1.mpr lt _ hk) (by simp [irrefl])
      · exact hv

end UniqueBest

private theorem skip_empty_expansion {α β : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (a : α) (f : α → List β) (empty : f a = []) :
    (xs.filter fun b => !(b == a)).flatMap f = xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = a
    · subst x; simp [empty,ih]
    · simp [h,ih]

/-- Expanding only the first occurrence of each input preserves the order
of the first occurrences of all outputs, even when different inputs overlap. -/
theorem eraseDups_flatMap {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (xs : List α) (f : α → List β) :
    (xs.eraseDups.flatMap f).eraseDups = (xs.flatMap f).eraseDups := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [List.eraseDups_cons,← filter_eraseDups]
    simp only [List.flatMap_cons,List.eraseDups_append,List.removeAll,List.filter_flatMap]
    rw [skip_empty_expansion,ih]
    simp [List.filter_eq_nil_iff]

private def collectBy {K V : Type} [BEq K] [Hashable K] (key : V → K)
    (seen : Std.HashSet K) (out : List V) : List V → List V
  | [] => out.reverse
  | x::xs =>
    if key x ∈ seen then collectBy key seen out xs
    else collectBy key (seen.insert (key x)) (x::out) xs

private theorem collectBy_suffix {K V : Type} [BEq K] [Hashable K] (key : V → K)
    (seen : Std.HashSet K) (out xs : List V) :
    ∃ ys, ys.Sublist xs ∧ collectBy key seen out xs = out.reverse ++ ys := by
  induction xs generalizing seen out with
  | nil => exact ⟨[],.slnil,by simp [collectBy]⟩
  | cons x xs ih =>
    rw [collectBy]
    split
    · obtain ⟨ys,sub,eq⟩ := ih seen out
      exact ⟨ys,sub.cons x,eq⟩
    · obtain ⟨ys,sub,eq⟩ := ih (seen.insert (key x)) (x :: out)
      exact ⟨x :: ys,sub.cons_cons x,by simpa using eq⟩

section Distinct
variable {α : Type} [BEq α] [Hashable α]

private def scanDuplicate (seen : Std.HashSet α) : List α → Option (Nat × α)
  | [] => none
  | x :: xs =>
    let result := seen.containsThenInsert x
    if result.1 then some (result.2.size,x) else scanDuplicate result.2 xs

private theorem scanDuplicate_none [LawfulBEq α] (seen : Std.HashSet α) (xs : List α) :
    scanDuplicate seen xs = none ↔ xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [scanDuplicate]
  | cons x xs ih =>
    simp [scanDuplicate]
    grind

/-- Stop at the first repeated value and return its zero-based position and value.
Until that point the number of distinct values is the length of the prefix. -/
def firstDuplicateIndexed? (xs : List α) : Option (Nat × α) := scanDuplicate ∅ xs

theorem firstDuplicateIndexed?_eq_none_iff [LawfulBEq α] (xs : List α) :
    firstDuplicateIndexed? xs = none ↔ xs.Nodup := by
  simp [firstDuplicateIndexed?,scanDuplicate_none]

private theorem scanDuplicate_evidence [LawfulBEq α] {i : Nat} {x : α}
    (seen : Std.HashSet α) (prior xs : List α) (nd : prior.Nodup)
    (size : seen.size = prior.length) (mem : ∀ y, y ∈ seen ↔ y ∈ prior)
    (hit : scanDuplicate seen xs = some (i,x)) :
    ∃ before rest, prior ++ xs = before ++ x :: rest ∧ i = before.length ∧
      before.Nodup ∧ x ∈ before := by
  induction xs generalizing seen prior with
  | nil => simp [scanDuplicate] at hit
  | cons y ys ih =>
    by_cases h : y ∈ seen
    · simp [scanDuplicate,h,Std.HashSet.size_insert,size] at hit
      exact ⟨prior,ys,by rw [hit.2],hit.1.symm,nd,(mem x).mp (hit.2 ▸ h)⟩
    · simp [scanDuplicate,h] at hit
      have fresh : y ∉ prior := mt (mem y).mpr h
      simpa using ih (seen.insert y) (prior ++ [y])
        (by simp [List.nodup_append,nd]; grind)
        (by simp [Std.HashSet.size_insert,h,size]) (by simp [mem]; grind) hit

theorem firstDuplicateIndexed?_evidence [LawfulBEq α] {xs : List α} {i : Nat} {x : α}
    (h : firstDuplicateIndexed? xs = some (i,x)) :
    ∃ before rest, xs = before ++ x :: rest ∧ i = before.length ∧ before.Nodup ∧ x ∈ before :=
  scanDuplicate_evidence ∅ [] xs (by simp) (by simp) (by simp) h

/-- Check uniqueness with a hash set, stopping at the first repeated value. -/
def nodupIndexed (xs : List α) : Bool := (firstDuplicateIndexed? xs).isNone

theorem nodupIndexed_iff [LawfulBEq α] (xs : List α) :
    nodupIndexed xs = true ↔ xs.Nodup := by
  simp [nodupIndexed,firstDuplicateIndexed?_eq_none_iff]

private theorem collectBy_id_eq [LawfulBEq α] (ns out : List α) (seen : Std.HashSet α)
    (ok : ∀ n, n ∈ seen ↔ n ∈ out) :
    collectBy id seen out ns = List.eraseDupsBy.loop (· == ·) ns out := by
  induction ns generalizing seen out with
  | nil => rfl
  | cons n ns ih =>
    rw [collectBy,List.eraseDupsBy.loop]
    simp only [id_eq]
    have eq : out.any (n == ·) = true ↔ n ∈ seen := by simp [ok]
    cases h : out.any (n == ·)
    · rw [ite_eq_right (by simp [h] at eq; exact eq)]
      exact ih _ _ (by simp [ok]; grind)
    · rw [ite_eq_left (eq.mp h)]
      exact ih _ _ ok

/-- Keep the first occurrence of each value in input order using a hash set. -/
def distinctFirst (xs : List α) := collectBy id ∅ [] xs

theorem distinctFirst_eq [LawfulBEq α] (xs : List α) :
    distinctFirst xs = xs.eraseDups :=
  collectBy_id_eq _ [] ∅ (by simp)

theorem distinctFirst_sublist (xs : List α) : (distinctFirst xs).Sublist xs := by
  obtain ⟨ys,sub,eq⟩ := collectBy_suffix id ∅ [] xs
  simpa [distinctFirst,eq] using sub

theorem distinctFirst_length (xs : List α) :
    (distinctFirst xs).length ≤ xs.length := by
  exact (distinctFirst_sublist xs).length_le

theorem distinctFirst_nodup [LawfulBEq α] (xs : List α) : (distinctFirst xs).Nodup := by
  rw [distinctFirst_eq]
  exact eraseDups_nodup_of_lawful _

/-- Count each value once. Build a hash set without a separate list of unique values. -/
def countDistinct (xs : List α) : Nat := (Std.HashSet.ofList xs).size

theorem countDistinct_eq [LawfulBEq α] (xs : List α) :
    countDistinct xs = (distinctFirst xs).length := by
  calc
    _ = (Std.HashSet.ofList (distinctFirst xs)).size := by
      apply Std.HashSet.Equiv.size_eq
      apply Std.HashSet.equiv_iff_forall_mem_iff.mpr
      simp [distinctFirst_eq]
    _ = _ := Std.HashSet.size_ofList (by simpa [List.Nodup] using distinctFirst_nodup xs)

theorem countDistinct_le [LawfulBEq α] (xs : List α) :
    countDistinct xs ≤ xs.length := Std.HashSet.size_ofList_le

private def acceptedKeys {A K : Type} [BEq K] [Hashable K]
    (accept : A → Bool) (key : A → K) (xs : List A) : Std.HashSet K :=
  xs.foldl (init := ∅) fun seen x =>
    if accept x then seen.insert (key x) else seen

private theorem acceptedKeys_equiv {A K : Type} [BEq K] [Hashable K] [LawfulBEq K]
    (accept : A → Bool) (key : A → K) (xs : List A) :
    (acceptedKeys accept key xs).Equiv (Std.HashSet.ofList ((xs.filter accept).map key)) := by
  simpa only [acceptedKeys,List.foldl_map,List.foldl_filter] using
    (Std.HashSet.ofList_equiv_foldl (l := (xs.filter accept).map key)).symm

/-- Count distinct keys among accepted rows in one pass. Rejected rows do not
reserve a key. Evaluate `key` only on accepted rows and store only the keys. -/
def countDistinctWhere {A K : Type} [BEq K] [Hashable K]
    (accept : A → Bool) (key : A → K) (xs : List A) : Nat :=
  (acceptedKeys accept key xs).size

/-- Counting in one pass gives the same result as filtering the rows,
mapping each accepted row to its key and counting distinct keys. -/
theorem countDistinctWhere_eq {A K : Type} [BEq K] [Hashable K] [LawfulBEq K]
    (accept : A → Bool) (key : A → K) (xs : List A) :
    countDistinctWhere accept key xs = countDistinct ((xs.filter accept).map key) := by
  exact (acceptedKeys_equiv accept key xs).size_eq

theorem distinctFirst_eq_self_iff [LawfulBEq α] (xs : List α) :
    distinctFirst xs = xs ↔ xs.Nodup := by
  constructor
  · intro h
    exact h ▸ distinctFirst_nodup xs
  · intro nd
    apply (distinctFirst_sublist xs).eq_of_length_le
    rw [distinctFirst_eq]
    exact nd.length_le_of_subset fun _ h => List.mem_eraseDups.mpr h

theorem countDistinct_eq_length_iff [LawfulBEq α] (xs : List α) :
    countDistinct xs = xs.length ↔ xs.Nodup := by
  rw [countDistinct_eq, ← distinctFirst_eq_self_iff]
  exact ⟨fun h => (distinctFirst_sublist xs).eq_of_length_le (Nat.le_of_eq h.symm), congrArg List.length⟩

/-- Check that a nonempty list of expected IDs and the actual list contain
the same IDs exactly once. Order has no effect. Use lawful equality and a
compatible hash. -/
def matchesDistinct (expected actual : List α) : Bool :=
  let required := Std.HashSet.ofList expected
  let found := Std.HashSet.ofList actual
  !expected.isEmpty && expected.length == actual.length &&
    required.size == expected.length && found.size == actual.length && required == found

theorem matchesDistinct_iff [LawfulBEq α] (expected actual : List α) :
    matchesDistinct expected actual ↔ expected ≠ [] ∧ expected.Nodup ∧ expected.Perm actual := by
  have unique (xs : List α) : (Std.HashSet.ofList xs).size = xs.length ↔ xs.Nodup :=
    countDistinct_eq_length_iff xs
  simp [matchesDistinct, Std.HashSet.beq_iff_equiv, Std.HashSet.equiv_iff_forall_mem_iff,
    unique, and_assoc]
  intro _
  constructor
  · rintro ⟨_,left,right,same⟩
    exact ⟨left,(List.perm_ext_iff_of_nodup left right).mpr same⟩
  · rintro ⟨left,perm⟩
    exact ⟨perm.length_eq,left,perm.nodup left,fun _ => perm.mem_iff⟩

@[simp] theorem distinctFirst_idem [LawfulBEq α] (xs : List α) :
    distinctFirst (distinctFirst xs) = distinctFirst xs :=
  (distinctFirst_eq_self_iff _).mpr (distinctFirst_nodup xs)

theorem find_distinctFirst [LawfulBEq α] (xs : List α) (test : α → Bool) :
    (distinctFirst xs).find? test = xs.find? test := by
  rw [distinctFirst_eq,← List.head?_filter,← List.head?_filter,filter_eraseDups]
  cases xs.filter test <;> simp [List.eraseDups_cons]

theorem findSome_distinctFirst [LawfulBEq α] {β : Type} (xs : List α) (f : α → Option β) :
    (distinctFirst xs).findSome? f = xs.findSome? f := by
  have eq (ys : List α) :
      ys.findSome? f = (ys.find? fun x => (f x).isSome).bind f := by
    induction ys with
    | nil => rfl
    | cons y ys ih => cases h : f y <;> simp [h,ih]
  rw [eq,eq,find_distinctFirst]

/-- List each missing ID once, in the order of its first occurrence in `required`.
Extra IDs in `seen` have no effect. An empty requirement list gives no gaps. -/
def missingDistinct (required seen : List α) : List α :=
  let index := Std.HashSet.ofList seen
  (distinctFirst required).filter fun x => !index.contains x

theorem missingDistinct_eq [LawfulBEq α] (required seen : List α) :
    missingDistinct required seen = required.eraseDups.filter (fun x => !seen.contains x) := by
  simp [missingDistinct,distinctFirst_eq,Std.HashSet.contains_ofList]

theorem mem_missingDistinct [LawfulBEq α] (required seen : List α) (x : α) :
    x ∈ missingDistinct required seen ↔ x ∈ required ∧ x ∉ seen := by
  simp [missingDistinct_eq]

theorem missingDistinct_nodup [LawfulBEq α] (required seen : List α) :
    (missingDistinct required seen).Nodup :=
  (distinctFirst_nodup required).filter _

theorem missingDistinct_eq_nil_iff [LawfulBEq α] (required seen : List α) :
    missingDistinct required seen = [] ↔ required ⊆ seen := by
  simp [missingDistinct_eq,List.filter_eq_nil_iff,List.subset_def]

/-- Check a nonempty list of required IDs against the IDs in `seen`.
Repeated IDs count once. Stop at the first missing requirement. -/
def completedAll (required seen : List α) : Bool :=
  if required.isEmpty then false else
    let index := Std.HashSet.ofList seen
    required.all index.contains

theorem completedAll_iff [LawfulBEq α] (required seen : List α) :
    completedAll required seen = true ↔ required ≠ [] ∧ required ⊆ seen := by
  cases required <;> simp [completedAll,Std.HashSet.contains_ofList,List.subset_def]

theorem completedAll_iff_no_missing [LawfulBEq α] (required seen : List α) :
    completedAll required seen = true ↔ required ≠ [] ∧ missingDistinct required seen = [] := by
  rw [completedAll_iff,missingDistinct_eq_nil_iff]

/-- Check that each required ID occurs in an accepted row.
An empty requirement list fails. Repeated IDs and extra rows do not affect coverage.
Read the rows once and store only the keys of accepted rows. -/
def completedAllWhere {A : Type} (required : List α) (accept : A → Bool)
    (key : A → α) (xs : List A) : Bool :=
  if required.isEmpty then false else
    let index := acceptedKeys accept key xs
    required.all index.contains

theorem completedAllWhere_eq {A : Type} [LawfulBEq α] (required : List α)
    (accept : A → Bool) (key : A → α) (xs : List A) :
    completedAllWhere required accept key xs = completedAll required ((xs.filter accept).map key) := by
  have same : (acceptedKeys accept key xs).contains =
      (Std.HashSet.ofList ((xs.filter accept).map key)).contains :=
    funext fun _ => (acceptedKeys_equiv accept key xs).contains_eq
  simp only [completedAllWhere,completedAll,same]

theorem completedAllWhere_iff {A : Type} [LawfulBEq α] (required : List α)
    (accept : A → Bool) (key : A → α) (xs : List A) :
    completedAllWhere required accept key xs = true ↔
      required ≠ [] ∧ ∀ k ∈ required, ∃ row ∈ xs, accept row = true ∧ key row = k := by
  rw [completedAllWhere_eq,completedAll_iff]
  apply and_congr_right
  intro _
  constructor
  · intro sub k hk
    simpa [and_assoc] using sub hk
  · intro rows k hk
    simpa [and_assoc] using rows k hk

/-- Check a catalog with a known number of distinct requirements.
Return `none` for a zero total or a mismatch with the distinct ID count.
Otherwise return whether every required ID occurs in `seen`.
The caller must verify that the IDs belong to the intended catalog. -/
def completedCatalog? (total : Nat) (required seen : List α) : Option Bool :=
  if total > 0 && countDistinct required == total then some (completedAll required seen)
  else none

theorem completedCatalog?_none_iff (total : Nat) (required seen : List α) :
    completedCatalog? total required seen = none ↔
      total = 0 ∨ countDistinct required ≠ total := by
  simp [completedCatalog?,ite_eq_right_iff]
  omega

theorem completedCatalog?_some_iff (total : Nat) (required seen : List α) (result : Bool) :
    completedCatalog? total required seen = some result ↔
      0 < total ∧ countDistinct required = total ∧ completedAll required seen = result := by
  unfold completedCatalog?
  split <;> simp_all <;> grind

theorem completedCatalog?_true_iff [LawfulBEq α] (total : Nat) (required seen : List α) :
    completedCatalog? total required seen = some true ↔
      0 < total ∧ countDistinct required = total ∧ required ⊆ seen := by
  rw [completedCatalog?_some_iff,completedAll_iff]
  cases required <;> simp [countDistinct] <;> grind

/-- Return the exact fraction of distinct required IDs present in `seen`.
Ignore extra IDs. An empty requirement list gives `none`. -/
def completionRatio? (required seen : List α) : Option Rat :=
  if required.isEmpty then none else
    let ids := distinctFirst required
    let index := Std.HashSet.ofList seen
    some (Ramp.fraction ids.length (ids.countP index.contains))

@[simp] theorem completionRatio?_none_iff (required seen : List α) :
    completionRatio? required seen = none ↔ required = [] := by
  simp [completionRatio?]

theorem completionRatio?_bounds {required seen : List α} {value : Rat}
    (h : completionRatio? required seen = some value) : 0 ≤ value ∧ value ≤ 1 := by
  unfold completionRatio? at h
  split at h
  · contradiction
  · cases h
    exact Ramp.fraction_bounds _ _

theorem completionRatio?_one_iff [LawfulBEq α] (required seen : List α) :
    completionRatio? required seen = some 1 ↔ completedAll required seen = true := by
  by_cases empty : required = []
  · simp [empty,completionRatio?,completedAll]
  have pos : 0 < (distinctFirst required).length := by
    apply List.length_pos_iff.mpr
    cases required <;> simp_all [distinctFirst_eq,List.eraseDups_cons]
  have full (xs : List α) (p : α → Bool) :
      xs.length ≤ xs.countP p ↔ xs.countP p = xs.length :=
    ⟨Nat.le_antisymm List.countP_le_length, fun h => Nat.le_of_eq h.symm⟩
  simp only [completionRatio?,List.isEmpty_iff,empty,ite_false,Option.some.injEq,
    Ramp.fraction_eq_one_iff,pos,true_and,completedAll_iff,ne_eq,not_false_eq_true,
    full,List.countP_eq_length]
  simp [distinctFirst_eq,Std.HashSet.contains_ofList,List.subset_def]

end Distinct

section DistinctBy
variable {K V : Type} [DecidableEq K] [Hashable K] (key : V → K)

/-- Retain the first representative of each key in input order. -/
def distinctFirstBy (xs : List V) := collectBy key ∅ [] xs

private def collectUntil (seen : Std.HashSet K) (out : List V) (limit : Nat) (xs : List V) :
    List V :=
  match limit, xs with
  | 0, _ | _, [] => out.reverse
  | n+1, x :: rest =>
    let k := key x
    if k ∈ seen then collectUntil seen out (n+1) rest
    else collectUntil (seen.insert k) (x :: out) n rest

private theorem collectUntil_eq (seen : Std.HashSet K) (out : List V) (limit : Nat) (xs : List V) :
    collectUntil key seen out limit xs = (collectBy key seen out xs).take (out.length + limit) := by
  induction xs generalizing seen out limit with
  | nil => cases limit <;> simp [collectUntil,collectBy,List.take_of_length_le]
  | cons x xs ih =>
    cases limit with
    | zero =>
      obtain ⟨ys,_,eq⟩ := collectBy_suffix key seen out (x :: xs)
      rw [eq, Nat.add_zero, ← List.length_reverse (as := out), List.take_left]
      rfl
    | succ n =>
      simp only [collectUntil,collectBy]
      split
      · exact ih _ _ _
      · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          ih (seen.insert (key x)) (x :: out) n

/-- Keep the first row for each key in input order. Stop after `limit` distinct
keys or at the end of the list. A zero limit skips the scan. -/
def takeDistinctBy (limit : Nat) (xs : List V) := collectUntil key ∅ [] limit xs

theorem takeDistinctBy_eq (limit : Nat) (xs : List V) :
    takeDistinctBy key limit xs = (distinctFirstBy key xs).take limit := by
  simpa [takeDistinctBy,distinctFirstBy] using collectUntil_eq key ∅ [] limit xs

private theorem collectBy_map {W : Type} (f : W → V) (xs out : List W) (seen : Std.HashSet K) :
    collectBy key seen (out.map f) (xs.map f) =
      (collectBy (key ∘ f) seen out xs).map f := by
  induction xs generalizing seen out with
  | nil => simp [collectBy]
  | cons x xs ih =>
    simp only [List.map_cons,collectBy,Function.comp_apply]
    split
    · exact ih _ _
    · exact ih (x :: out) _

/-- Mapping before grouping preserves the first representative of each key. -/
theorem distinctFirstBy_map {W : Type} (f : W → V) (xs : List W) :
    distinctFirstBy key (xs.map f) = (distinctFirstBy (key ∘ f) xs).map f :=
  collectBy_map key f xs [] ∅

theorem distinctFirstBy_sublist (xs : List V) : (distinctFirstBy key xs).Sublist xs := by
  obtain ⟨ys,sub,eq⟩ := collectBy_suffix key ∅ [] xs
  simpa [distinctFirstBy,eq] using sub

theorem distinctFirstBy_subset (xs : List V) : distinctFirstBy key xs ⊆ xs :=
  (distinctFirstBy_sublist key xs).subset

/-- The retained keys occur in the same order as their first appearances. -/
theorem distinctFirstBy_keys (xs : List V) :
    (distinctFirstBy key xs).map key = (xs.map key).eraseDups := by
  rw [← distinctFirst_eq]
  exact (distinctFirstBy_map id key xs).symm

theorem takeDistinctBy_keys (limit : Nat) (xs : List V) :
    (takeDistinctBy key limit xs).map key = (xs.map key).eraseDups.take limit := by
  rw [takeDistinctBy_eq, List.map_take, distinctFirstBy_keys]

theorem distinctFirstBy_cover (xs : List V) :
    xs.map key ⊆ (distinctFirstBy key xs).map key := by
  rw [distinctFirstBy_keys]
  exact fun _ h => List.mem_eraseDups.mpr h

theorem distinctFirstBy_nodup (xs : List V) : ((distinctFirstBy key xs).map key).Nodup := by
  rw [distinctFirstBy_keys]
  exact eraseDups_nodup _

theorem distinctFirstBy_eq_self_iff (xs : List V) :
    distinctFirstBy key xs = xs ↔ (xs.map key).Nodup := by
  constructor
  · intro h
    exact h ▸ distinctFirstBy_nodup key xs
  · intro nd
    apply (distinctFirstBy_sublist key xs).eq_of_length_le
    simpa using nd.length_le_of_subset (distinctFirstBy_cover key xs)

@[simp] theorem distinctFirstBy_idem (xs : List V) :
    distinctFirstBy key (distinctFirstBy key xs) = distinctFirstBy key xs :=
  (distinctFirstBy_eq_self_iff key _).mpr (distinctFirstBy_nodup key xs)

private theorem collectBy_filter (p : K → Bool) (xs out : List V)
    (seen kept : Std.HashSet K) (agree : ∀ k, p k → (k ∈ kept ↔ k ∈ seen)) :
    collectBy key kept (out.filter (p ∘ key)) (xs.filter (p ∘ key)) =
      (collectBy key seen out xs).filter (p ∘ key) := by
  induction xs generalizing out seen kept with
  | nil => simp [collectBy]
  | cons x xs ih =>
    by_cases keep : p (key x)
    · simp only [List.filter_cons,Function.comp_apply,keep,↓reduceIte,collectBy,agree _ keep]
      split
      · exact ih _ _ _ agree
      · simpa [List.filter_cons,keep] using ih (x :: out) (seen.insert (key x))
          (kept.insert (key x)) (by intro k hk; simp [agree k hk])
    · rw [List.filter_cons_of_neg (show ¬(p ∘ key) x from keep),collectBy]
      split
      · exact ih _ _ _ agree
      · simpa [List.filter_cons,keep] using ih (x :: out) (seen.insert (key x)) kept
          (by intro k hk; have ne : key x ≠ k := by grind
              simp [ne,agree k hk])

/-- A filter that depends only on the key preserves the first representative. -/
theorem distinctFirstBy_filter (p : K → Bool) (xs : List V) :
    distinctFirstBy key (xs.filter (p ∘ key)) = (distinctFirstBy key xs).filter (p ∘ key) :=
  collectBy_filter key p xs [] ∅ ∅ (by simp)

private theorem collectBy_prepend (xs out : List V) (seen : Std.HashSet K) (x : V) :
    collectBy key seen (out ++ [x]) xs = x :: collectBy key seen out xs := by
  induction xs generalizing out seen with
  | nil => simp [collectBy]
  | cons y ys ih =>
    rw [collectBy,collectBy]
    split
    · exact ih out seen
    · exact ih (y :: out) _

/-- The head represents its key. Later rows with the same key drop out. -/
theorem distinctFirstBy_cons (x : V) (xs : List V) :
    distinctFirstBy key (x :: xs) =
      x :: distinctFirstBy key (xs.filter fun y => !(key y == key x)) := by
  have skip (ys out : List V) (seen marked : Std.HashSet K)
      (mem : ∀ k, k ∈ marked ↔ k = key x ∨ k ∈ seen) :
      collectBy key marked out ys =
        collectBy key seen out (ys.filter fun y => !(key y == key x)) := by
    induction ys generalizing seen marked out with
    | nil => rfl
    | cons y ys ih =>
      by_cases eq : key y = key x
      · simpa [collectBy,eq,mem] using ih out seen marked mem
      · simp only [List.filter_cons, Bool.not_eq_true', beq_eq_false_iff_ne.mpr eq,
          ↓reduceIte, collectBy, mem, eq, false_or]
        split
        · exact ih _ _ _ mem
        · apply ih
          intro k
          simp [mem]
          grind
  rw [distinctFirstBy,collectBy]
  simp only [Std.HashSet.not_mem_empty, ↓reduceIte]
  rw [show [x] = [] ++ [x] from rfl, collectBy_prepend]
  exact congrArg (x :: ·) (skip xs [] ∅ _ (by simp; grind))

theorem distinctFirstBy_head? (xs : List V) :
    (distinctFirstBy key xs).head? = xs.head? := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    obtain ⟨ys,_,eq⟩ := collectBy_suffix key ((∅ : Std.HashSet K).insert (key x)) [x] xs
    rw [distinctFirstBy,collectBy]
    simp [eq]

/-- A search that tests only the key finds the same original row after grouping. -/
theorem find_distinctFirstBy (test : K → Bool) (xs : List V) :
    (distinctFirstBy key xs).find? (test ∘ key) = xs.find? (test ∘ key) := by
  rw [← List.head?_filter,← List.head?_filter,← distinctFirstBy_filter,distinctFirstBy_head?]

end DistinctBy

end Gamelib
