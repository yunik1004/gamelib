import Gamelib.Core.Grouping.Conflicts
import Gamelib.Core.Grouping.Distinct
import Gamelib.Core.Grouping.FirstConflict
import Gamelib.Core.Grouping.Hashed
import Gamelib.Core.Grouping.Memo
import Gamelib.Core.Grouping.Ordered
import Gamelib.Core.Grouping.Ready

/-! Stable duplicate removal, queue selection, key grouping, conflict checks and prepared lookups. -/

namespace Gamelib

/-- One indexed batch gives the same result as scanning for each key. -/
theorem lookupUniqueMany?_eq_mapM {K V : Type} [BEq K] [LawfulBEq K] [Hashable K]
    (keys : List K) (rows : List (K × V)) :
    lookupUniqueMany? keys rows = keys.mapM (lookupUnique? · rows) := by
  cases keys with
  | nil => rfl
  | cons k ks =>
    simp only [lookupUniqueMany?,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte]
    apply congrArg (fun f => (k :: ks).mapM f)
    funext key
    apply Option.ext
    intro v
    rw [groupValuesByKey_lookup,lookupUnique?_eq_some_iff]
    generalize h : rows.filter (fun p => p.1 == key) = selected
    cases selected with
    | nil => simp
    | cons p ps =>
      have hp : p ∈ rows.filter (fun p => p.1 == key) := by simp [h]
      have eq : p.1 = key := by simpa using (List.mem_filter.mp hp).2
      obtain ⟨x,y⟩ := p
      cases ps <;> simp_all

variable {K A V : Type} [DecidableEq K] [Hashable K] [DecidableEq V]
  (key : A → K) (value : A → V)

omit [DecidableEq V] in
/-- Both indexes return the same rows in input order for every key. -/
theorem groupValuesByKey_eq_groupByKey [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (xs : List A) (k : K) :
    (groupValuesByKey key value xs).getD k [] = ((groupByKey key xs).getD k []).map value := by
  rw [groupValuesByKey_lookup,groupByKey_lookup]

/-- Hashing preserves the exact pair selected by ordered grouping. -/
theorem keyConflictIndexed?_eq [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] (xs : List A) :
    keyConflictIndexed? key value xs = keyConflict? key value xs := by
  rw [keyConflictIndexed?_spec,keyConflict?_spec]

theorem keyConflictIndexed?_eq_none_iff (xs : List A) :
    keyConflictIndexed? key value xs = none ↔ consistentBy key value xs := by
  rw [keyConflictIndexed_none,consistentBy_iff]
  refine ⟨List.pairwise_of_forall_mem_list, fun pw x hx y hy =>
    pw.forall_of_forall_of_flip (fun _ _ _ => rfl) ?_ hx hy⟩
  exact pw.imp fun agree same => (agree same.symm).symm

end Gamelib
