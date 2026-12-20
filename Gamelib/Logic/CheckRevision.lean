import Gamelib.Core.Foundation.Checks

/-! Compare the inputs that two revisions of a rule accept. -/

namespace Gamelib.Check

variable {D : Type}

/-- Every input that passes the new check also passes the old check.
The messages can differ. -/
def Refines (next old : Check D) : Prop :=
  ∀ d, next.test d = true → old.test d = true

theorem Refines.trans {a b c : Check D} (ab : a.Refines b) (bc : b.Refines c) :
    a.Refines c := fun d pass => bc d (ab d pass)

/-- Return the inputs that now pass after a previous rejection. Keep
input order and duplicates. Reverse the checks to find new rejections. -/
def newlyAccepted (next old : Check D) (cases : List D) : List D :=
  cases.filter fun d => next.test d && !old.test d

theorem mem_newlyAccepted (next old : Check D) (cases : List D) (d : D) :
    d ∈ next.newlyAccepted old cases ↔
      d ∈ cases ∧ next.test d = true ∧ old.test d = false := by
  simp [newlyAccepted]

theorem newlyAccepted_eq_nil_iff (next old : Check D) (cases : List D) :
    next.newlyAccepted old cases = [] ↔
      ∀ d ∈ cases, next.test d = true → old.test d = true := by
  simp [newlyAccepted, List.filter_eq_nil_iff]

/-- A finite comparison establishes refinement if the cases cover the domain. -/
theorem refines_iff (next old : Check D) (cases : List D) (covers : ∀ d, d ∈ cases) :
    next.Refines old ↔ next.newlyAccepted old cases = [] := by
  rw [newlyAccepted_eq_nil_iff]
  exact ⟨fun h d _ => h d, fun h d => h d (covers d)⟩

end Gamelib.Check
