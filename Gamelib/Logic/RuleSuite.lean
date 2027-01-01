import Gamelib.Core.Foundation.Checks
import Gamelib.Logic.DesignDoc

/-! Compose checks over heterogeneous subsystems and keep rule keys in diagnostics.
Compare the inputs that two revisions of a rule accept. -/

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

namespace Gamelib

/-- Each key names a check in the shared design. Supply distinct keys for
unambiguous evidence and revision tracking. -/
structure RuleSuite (K D : Type) where
  rules : List (K × Check D)

namespace RuleSuite
variable {K D A B : Type}

/-- Reuse the same rules on a field or a derived view of a larger design. -/
def on (suite : RuleSuite K D) (read : A → D) : RuleSuite K A :=
  ⟨suite.rules.map fun (k,r) => (k,r.on read)⟩

def combine (left right : RuleSuite K D) : RuleSuite K D := ⟨left.rules ++ right.rules⟩

def checks (suite : RuleSuite K D) := suite.rules.map Prod.snd

def valid (suite : RuleSuite K D) (d : D) : Prop := ∀ r ∈ suite.rules, r.2.test d = true

theorem valid_mk (rules : List (K × Check D)) (d : D) :
    (RuleSuite.mk rules).valid d ↔ rules.all (fun r => r.2.test d) :=
  List.all_eq_true.symm

theorem on_iff (suite : RuleSuite K D) (read : A → D) (a : A) :
    (suite.on read).valid a ↔ suite.valid (read a) := by
  simp only [valid,on,List.forall_mem_map,Check.on]

theorem combine_iff (left right : RuleSuite K D) (d : D) :
    (left.combine right).valid d ↔ left.valid d ∧ right.valid d := by
  simp only [valid,combine,List.forall_mem_append]

/-- Collect every failure in case order, then rule order. Case identifiers
let a caller trace failures even if different checks share the same message. -/
def audit (suite : RuleSuite K D) (cases : List (A × D)) : List (A × K × String) :=
  cases.flatMap fun (a,d) => suite.rules.filterMap fun (k,r) =>
    if r.test d then none else some (a,k,r.message)

theorem audit_empty_iff (suite : RuleSuite K D) (cases : List (A × D)) :
    suite.audit cases = [] ↔ ∀ c ∈ cases, suite.valid c.2 := by
  simp [audit,valid,List.flatMap_eq_nil_iff,List.filterMap_eq_nil_iff]

/-- A suite with no supplied cases yields only unchecked rows. -/
def evidence (suite : RuleSuite K D) (source : String) (cases : List D) :=
  suite.rules.map fun (k,r) => DesignDoc.checked k r source cases

/-- Retain only repairs that satisfy all rules on the shared design. -/
def repairs (suite : RuleSuite K D) (candidates : List (A × D)) :=
  DesignDoc.repairs suite.checks candidates

theorem mem_repairs (suite : RuleSuite K D) (cs : List (A × D)) (a : A) (d : D) :
    (a,d) ∈ suite.repairs cs ↔ (a,d) ∈ cs ∧ suite.valid d := by
  simp only [repairs,DesignDoc.mem_repairs,checks,valid,List.forall_mem_map]

end RuleSuite
end Gamelib
