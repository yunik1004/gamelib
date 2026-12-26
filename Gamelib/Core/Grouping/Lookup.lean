/-! Read the values of a key, demand a single row or value, and find the sole best row. -/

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

end Gamelib
