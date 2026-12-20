import Gamelib.Core.Grouping.Hashed

/-! Use one group for all secondary scores in a tie. -/

namespace Gamelib

variable {A K V : Type} [BEq K] [Hashable K]

/-- Keep the rows in input order. Compute each primary key once.
With `LawfulBEq K`, give the secondary rule the full list of rows with the same primary key.
The list includes the current row and all duplicate rows. -/
def tieKeys (primary : A → K) (secondary : List A → A → V) (rows : List A) :
    List (A × K × V) :=
  let keyed := rows.map fun a => (a,primary a)
  let groups := groupValuesByKey Prod.snd Prod.fst keyed
  keyed.map fun (a,k) => (a,k,secondary (groups.getD k []) a)

theorem tieKeys_eq [LawfulBEq K] (primary : A → K) (secondary : List A → A → V)
    (rows : List A) :
    tieKeys primary secondary rows = rows.map fun a =>
      (a,primary a,secondary (rows.filter fun b => primary b == primary a) a) := by
  simp only [tieKeys,List.map_map,Function.comp_def,groupValuesByKey_lookup]
  apply List.map_congr_left
  intro a _
  have aux (xs : List A) :
      (((xs.map fun b => (b,primary b)).filter fun p => p.2 == primary a).map Prod.fst) =
        xs.filter fun b => primary b == primary a := by
    induction xs with
    | nil => rfl
    | cons b bs ih =>
      cases h : primary b == primary a <;> simp [h,ih]
  rw [aux]

/-- Rank rows by ascending primary and secondary keys. Preserve input order
for equal keys. Use `LawfulBEq K` and orders consistent with equality.
For descending scores, negate signed values. The secondary rule reads the
same group for each member, even if one secondary score breaks a tie. -/
def rankByTies [Ord K] [Ord V] (primary : A → K) (secondary : List A → A → V)
    (rows : List A) : List A :=
  ((tieKeys primary secondary rows).mergeSort fun a b => (compare a.2.1 b.2.1 |>.then (compare a.2.2 b.2.2)) != .gt).map Prod.fst

theorem rankByTies_perm [Ord K] [Ord V] (primary : A → K) (secondary : List A → A → V)
    (rows : List A) : (rankByTies primary secondary rows).Perm rows := by
  unfold rankByTies
  refine List.Perm.trans ((List.mergeSort_perm ..).map _) ?_
  simp [tieKeys,Function.comp_def]

end Gamelib
