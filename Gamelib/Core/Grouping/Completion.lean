import Gamelib.Core.Grouping.Distinct
import Gamelib.Core.Ramp

/-! Compare the values that a goal needs with the values seen: the missing ones, completion and the ratio. -/

namespace Gamelib

variable {α : Type} [BEq α] [Hashable α]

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

end Gamelib
