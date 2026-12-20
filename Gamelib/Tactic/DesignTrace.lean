import Gamelib.Logic.RuleSuite
import Gamelib.Tactic.Capture
import Gamelib.Verification.DesignDiff
import Lean.Elab.Tactic.Basic

/-! Capture project-local Lean dependencies for revision and impact checks. -/

namespace Gamelib.DesignDoc
open Lean

/-- Link a captured check to its implementation, dependency keys and ordered
case encodings. Pass the check named by the source. Include helper sources
in the same snapshot with `attach`. -/
def Source.checkedRow {D : Type} (s : Source) (rule : Check D) (reference : String)
    (encode : D → String) (cases : List D) : Row String :=
  versionedCheck s.key rule reference s.revision encode cases s.uses

/-- Merge evidence and inferred references by fully qualified name. Keep
manually supplied edges, including dependencies on external assets.
Retain duplicate source keys so that `diff` can reject them. -/
def attach (sources : List Source) (rows : List (Row String) := []) : List (Row String) := Id.run do
  let refs := Std.HashMap.ofList (sources.reverse.map fun s => (s.key,s))
  let mut keys := Std.HashSet.ofList (rows.map (·.key))
  let annotated := rows.map fun r => match refs.get? r.key with
    | none => r
    | some s =>
      { r with
        revision := if r.needsReview then "" else revisionParts [r.revision,s.revision]
        uses := r.uses ++ s.uses.filter (!r.uses.contains ·) }
  let mut extra := #[]
  for s in sources do
    if keys.contains s.key then keys := keys.erase s.key
    else extra := extra.push {
      key := s.key, label := s.key, content := .declaration,
      revision := s.revision, uses := s.uses}
  return annotated ++ extra.toList

end Gamelib.DesignDoc

namespace Gamelib.RuleSuite
variable {K D : Type} [DecidableEq K] [Hashable K]

/-- Choose checks to rerun using the dependency closure of a version comparison.
Retain declaration order and multiplicity. Rerun the whole suite when
the dependency graph omits inputs that can affect the result. -/
def affected (suite : RuleSuite K D) (change : DesignDoc.Comparison K) : RuleSuite K D :=
  let keys := Std.HashSet.ofList (change.affected.map Prod.fst)
  ⟨suite.rules.filter fun r => keys.contains r.1⟩

theorem mem_affected (suite : RuleSuite K D) (change : DesignDoc.Comparison K)
    (r : K × Check D) :
    r ∈ (suite.affected change).rules ↔
      r ∈ suite.rules ∧ ∃ n, (r.1,n) ∈ change.affected := by
  simp [affected]

end Gamelib.RuleSuite

namespace Gamelib.DesignDoc
open Lean

/-- Declare each value in a separate top-level definition of type `Tracked A`.
Lean supplies the name. Keep the fields unchanged when you build a review.
Use a definition without parameters. Arguments can change without a name change. -/
structure Tracked (A : Type) where
  private mk ::
  value : A
  name : Name
  private definedAt : Name

/-- Lean supplies the declaration that constructs this value. -/
structure Tracked.Origin {A : Type} (value : A) where
  private mk ::
  private name : Name

open Lean.Elab.Tactic in
def Tracked.Origin.resolve : TacticM Unit := do
  let target ← getMainTarget
  unless target.isAppOfArity ``Tracked.Origin 2 do throwError "Expected a tracked value"
  let some name ← Lean.Elab.Term.getDeclName? | throwError "Expected a named declaration"
  closeMainGoal `trackedOrigin (mkApp3 (mkConst ``Tracked.Origin.mk)
    target.appFn!.appArg! target.appArg! (toExpr name))

/-- Use `Tracked.of` in a definition of type `Tracked A`. Let Lean supply
the name of the declaration. A different name invalidates the snapshot. -/
def Tracked.of {A : Type} (value : A) (name : Name := by exact decl_name%)
    (origin : Origin value := by run_tac Gamelib.DesignDoc.Tracked.Origin.resolve) : Tracked A :=
  ⟨value,name,origin.name⟩

/-- A shared set of named examples for checks in the same domain. -/
structure Review (D : Type) where
  rules : List (Tracked (Check D))
  cases : Tracked (List (String × D))

namespace Review

inductive Error where
  | capture (issue : CaptureError)
  | duplicate (name : Name)
  | invalidRoot (name : Name)
  | noRules
  | noCases
  deriving Repr, DecidableEq

variable {D : Type}

/-- Lean supplies the domain when a review captures its roots. -/
structure Domain (D : Type) where
  private mk ::
  private type : Expr

private def namedDomain (D : Type) (name : Name) : Domain D := ⟨mkConst name⟩
private def quotedDomain (D : Type) [ToExpr D] : Domain D := ⟨toTypeExpr D⟩

open Lean.Elab.Tactic in
/-- Read a closed type name directly. Use `ToExpr` for other domains. -/
def Domain.resolve : TacticM Unit := do
  let target ← getMainTarget
  unless target.isAppOfArity ``Domain 1 do throwError "Expected a review domain"
  let domain := (← instantiateMVars target.appArg!).consumeMData
  let witness ← match domain with
    | .const n [] => Meta.mkAppM ``namedDomain #[domain, toExpr n]
    | _ => Meta.mkAppOptM ``quotedDomain #[some domain, none]
  closeMainGoal `reviewDomain witness

private def trackedType (env : Environment) (n : Name) : Except Error Expr := do
  let some (.defnInfo info) := env.find? n | throw (.invalidRoot n)
  unless info.type.isAppOfArity ``Tracked 1 do throw (.invalidRoot n)
  return info.type.appArg!

private def sampleDomain (env : Environment) (n : Name) : Except Error Expr := do
  let ty ← trackedType env n
  let .ok list := Kernel.whnf env {} ty | throw (.invalidRoot n)
  unless list.isAppOfArity ``List 1 do throw (.invalidRoot n)
  let .ok pair := Kernel.whnf env {} list.appArg! | throw (.invalidRoot n)
  unless pair.isAppOfArity ``Prod 2 &&
      Kernel.isDefEqGuarded env {} pair.appFn!.appArg! (mkConst ``String) do
    throw (.invalidRoot n)
  return pair.appArg!

/-- Use the same declaration keys for the executable suite and its dependency graph. -/
def suite (review : Review D) : RuleSuite String D :=
  ⟨review.rules.map fun rule => (rule.name.toString,rule.value)⟩

/-- Trace each rule and the sample list. A change to the samples or their
dependencies selects all rules. Use the same toolchain and namespaces for
both snapshots. Include all project dependencies in those namespaces.
Each root must be a definition with an explicit `Tracked` type.
The named checks and labeled cases must use the review domain. Use a closed
type name or a domain with a `Lean.ToExpr` instance.
The snapshot checks declaration types. It does not compare runtime values. -/
def snapshot (review : Review D) (env : Environment) (scopes : List Name)
    (budget : Nat := 10000)
    (witness : Domain D := by run_tac Gamelib.DesignDoc.Review.Domain.resolve) :
    Except Error (List Source) := do
  if review.rules.isEmpty then throw .noRules
  if review.cases.value.isEmpty then throw .noCases
  let sample := review.cases.name
  let roots := review.rules.map (·.name)
  let mut keys : Std.HashSet String := ∅
  for n in roots do
    if n == sample || keys.contains n.toString then throw (.duplicate n)
    keys := keys.insert n.toString
  let sources ← (capture env scopes (sample :: roots) budget).mapError Error.capture
  let domain ← sampleDomain env sample
  unless Kernel.isDefEqGuarded env {} domain witness.type do throw (.invalidRoot sample)
  let expected := mkApp (mkConst ``Check) domain
  for n in roots do
    unless Kernel.isDefEqGuarded env {} (← trackedType env n) expected do
      throw (.invalidRoot n)
  if review.cases.definedAt != sample then throw (.invalidRoot sample)
  for rule in review.rules do
    if rule.definedAt != rule.name then throw (.invalidRoot rule.name)
  return sources.map fun s =>
    if keys.contains s.key then
      {s with revision := revisionParts ["rule",sample.toString,s.revision]
              uses := sample.toString :: s.uses.filter (· != sample.toString)}
    else s

end Review

/-- Search for definitions and theorems in the specified namespaces.
Each signature must mention all requested names. Use an empty name list
to list the namespace. Skip internal names. This search does not unfold
aliases or inspect bodies. -/
def findSignatures (env : Environment) (scopes mentions : List Name)
    (theoremsOnly : Bool := false) : List Name :=
  let hits := env.constants.fold (init := #[]) fun found n decl => Id.run do
    unless scopes.any (·.isPrefixOf n) do return found
    if n.isInternalDetail then return found
    unless decl.isTheorem || (!theoremsOnly && decl.isDefinition) do return found
    if !mentions.isEmpty then
      let used := decl.type.getUsedConstantsAsSet
      unless mentions.all used.contains do return found
    return found.push n
  (hits.qsort Name.lt).toList

end Gamelib.DesignDoc
