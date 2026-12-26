import Gamelib.Core.Needed
import Gamelib.Verification.Disclosure.Observations

/-! Ask which clues prove the solution. Use `settles` with `Needed.smallest`, `Needed.vital` and `Needed.spare`. -/

namespace Gamelib.Disclosure
variable {S T P H : Type} [BEq P] [DecidableEq H]
variable (observe : T → S → P) (secret : S → H) (cases : List S) (actual : S)

/-- The clues leave only the true solution. -/
def settles (clues : List T) : Bool := possible observe secret cases clues actual == [secret actual]

/-- More clues never make the solution less sure, if the true scenario is one of the cases. So the theorems of `Needed` hold for `settles`. -/
theorem settles_monotone [LawfulBEq P] (inside : actual ∈ cases) : Needed.Monotone (settles observe secret cases actual) := by
  intro s t sub yes
  simp only [settles,beq_iff_eq] at yes ⊢
  have truth : secret actual ∈ possible observe secret cases t actual :=
    (mem_possible_iff ..).mpr ⟨actual,inside,fun _ _ => rfl,rfl⟩
  have only : ∀ h ∈ possible observe secret cases t actual, h = secret actual := fun h mem => by
    have := possible_subset observe secret cases sub actual mem
    rw [yes] at this
    exact List.mem_singleton.mp this
  have single : (possible observe secret cases t actual).Nodup := eraseDups_nodup _
  revert truth only single
  cases possible observe secret cases t actual with
  | nil => intro h; cases h
  | cons a l =>
    intro _ only single
    have a_ := only a List.mem_cons_self
    cases l with
    | nil => rw [a_]
    | cons b l =>
      have := only b (by simp)
      simp [a_,this] at single

end Gamelib.Disclosure
