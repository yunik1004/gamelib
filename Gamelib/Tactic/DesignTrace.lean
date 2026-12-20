import Gamelib.Logic.RuleSuite
import Lean.Environment
import Lean.Util.FoldConsts
import Lean.Data.Json
import Gamelib.Verification.DesignDiff

/-! Capture project-local Lean dependencies for revision and impact checks. -/

namespace Gamelib.DesignDoc
open Lean

/-- A portable snapshot of one elaborated declaration. The hash is a change
hint within a toolchain. It can collide and is not an equivalence proof. -/
structure Source where
  key : String
  revision : String
  uses : List String
  deriving Repr, DecidableEq, ToJson, FromJson

inductive CaptureError where
  | unknown (name : Name)
  | outside (name : Name)
  | budget (next : Name)
  deriving Repr, DecidableEq

/-- Follow references in types and available bodies inside the given namespaces.
Include helpers, recursive definitions and proofs. A missing root or exhausted
declaration budget fails the whole capture. Keep the same scopes across revisions. -/
def capture (env : Environment) (scopes roots : List Name) (budget : Nat := 10000) :
    Except CaptureError (List Source) := do
  let localName := fun n => scopes.any (·.isPrefixOf (privateToUserName n))
  let mut todo := #[]
  let mut seen : NameSet := ∅
  for n in roots do
    unless localName n do throw (.outside n)
    unless seen.contains n do
      todo := todo.push n
      seen := seen.insert n
  let mut result : Array Source := #[]
  for i in [:budget] do
    let some n := todo[i]? | break
    let some c := env.find? n | throw (.unknown n)
    let mut links := #[]
    for dep in c.getUsedConstantsAsSet do
      if dep != n && localName dep then
        links := links.push dep
        unless seen.contains dep do
          seen := seen.insert dep
          todo := todo.push dep
    let signature := hash (c.type, c.value? true)
    result := result.push ⟨n.toString,toString signature,
      (links.qsort Name.lt).toList.map (·.toString)⟩
  if let some n := todo[result.size]? then throw (.budget n)
  return result.toList

/-- Link a captured check to its implementation, dependency keys and ordered
case encodings. Pass the check named by the source. Include helper sources
in the same snapshot with `attach`. -/
def Source.checkedRow {D : Type} (s : Source) (rule : Check D) (reference : String)
    (encode : D → String) (cases : List D) : Row String :=
  versionedCheck s.key rule reference s.revision encode cases s.uses

/-- Merge evidence and inferred references by fully qualified name. Keep
manually supplied edges, including dependencies on external assets. -/
def attach (sources : List Source) (rows : List (Row String) := []) : List (Row String) :=
  let refs := Std.HashMap.ofList (sources.map fun s => (s.key,s))
  let keys := Std.HashSet.ofList (rows.map (·.key))
  let annotated := rows.map fun r => match refs.get? r.key with
    | none => r
    | some s =>
      { r with
        revision := if r.needsReview then "" else revisionParts [r.revision,s.revision]
        uses := r.uses ++ s.uses.filter (!r.uses.contains ·) }
  annotated ++ sources.filterMap fun s =>
    if keys.contains s.key then none else
      some {key := s.key, label := s.key, content := .declaration, revision := s.revision, uses := s.uses}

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
Lean supplies the name. Keep both fields unchanged when you build a review.
Use a definition without parameters. Arguments can change without a name change. -/
structure Tracked (A : Type) where
  private mk ::
  value : A
  name : Name

/-- Use `Tracked.of` in a definition of type `Tracked A`. Let Lean supply
the name of the declaration. To change a value, edit that definition. -/
def Tracked.of {A : Type} (value : A) (name : Name := by exact decl_name%) : Tracked A :=
  ⟨value,name⟩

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

/-- Use the same declaration keys for the executable suite and its dependency graph. -/
def suite (review : Review D) : RuleSuite String D :=
  ⟨review.rules.map fun rule => (rule.name.toString,rule.value)⟩

/-- Trace each rule and the sample list. A change to the samples or their
dependencies selects all rules. Use the same toolchain and namespaces for
both snapshots. Include all project dependencies in those namespaces.
Each root must be a definition with an explicit `Tracked` type. -/
def snapshot (review : Review D) (env : Environment) (scopes : List Name)
    (budget : Nat := 10000) : Except Error (List Source) := do
  if review.rules.isEmpty then throw .noRules
  if review.cases.value.isEmpty then throw .noCases
  let sample := review.cases.name
  let roots := review.rules.map (·.name)
  let mut keys : Std.HashSet String := ∅
  for n in roots do
    if n == sample || keys.contains n.toString then throw (.duplicate n)
    keys := keys.insert n.toString
  let sources ← (capture env scopes (sample :: roots) budget).mapError Error.capture
  for n in sample :: roots do
    let some (.defnInfo info) := env.find? n | throw (.invalidRoot n)
    unless info.type.isAppOf ``Tracked do throw (.invalidRoot n)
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
