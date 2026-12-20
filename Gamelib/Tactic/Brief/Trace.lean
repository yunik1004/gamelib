import Gamelib.Tactic.Brief
import Gamelib.Tactic.Capture

/-! Track a brief and the local declarations it mentions across edits. -/

namespace Gamelib.DesignDoc
open Lean

/-- A brief snapshot needs a named definition with an explicit list type. -/
inductive Brief.SnapshotError where
  | invalidRoot (name : Name)
  | capture (issue : CaptureError)
  deriving Repr, DecidableEq

private def snapshotLinks (env : Environment) (scopes : List Name) (root : Name)
    (budget : Nat) (links : List Name) (key : Option Expr) :
    Except Brief.SnapshotError (List Source) := do
  let some info := env.find? root | throw (.capture (.unknown root))
  let .defnInfo decl := info | throw (.invalidRoot root)
  unless decl.type.isAppOfArity ``List 1 && decl.type.appArg!.isAppOfArity ``Brief 1 &&
      key.all (· == decl.type.appArg!.appArg!) do
    throw (.invalidRoot root)
  let localLinks := links.filter fun n =>
    scopes.any (·.isPrefixOf (privateToUserName n))
  let sources ← (capture env scopes (root :: localLinks) budget).mapError Brief.SnapshotError.capture
  return sources.mergeSort fun a b => a.key ≤ b.key

private def briefLinks {K : Type} (rows : List (Brief K)) : List Name :=
  rows.flatMap (·.links)

/-- Capture the brief definition, its dependencies and local links in the supplied rows.
The root must declare `List (Brief K)` with the exact key type from `Lean.toTypeExpr K`.
The check does not unfold aliases or compare row values. Use `Brief.snapshotOf` to
obtain the rows from the root or to use a key type without a `Lean.ToExpr` instance. -/
def Brief.snapshot {K : Type} [ToExpr K] (rows : List (Brief K)) (env : Environment)
    (scopes : List Name) (root : Name) (budget : Nat := 10000) :
    Except SnapshotError (List Source) :=
  snapshotLinks env scopes root budget (briefLinks rows) (some (toTypeExpr K))

/-- Links from the named brief. Let Lean supply this argument to `Brief.snapshotOf`. -/
structure Brief.Root (name : Name) where
  private mk ::
  links : List Name

open Lean.Elab.Tactic in
/-- Resolve the root argument of `Brief.snapshotOf` from its quoted definition name. -/
def Brief.Root.resolve : TacticM Unit := do
  let target ← getMainTarget
  unless target.isAppOfArity ``Brief.Root 1 do throwError "Expected a brief root"
  let term := target.appArg!
  let some name := term.name? | throwError "Supply the quoted name of a brief definition"
  let links ← Meta.mkAppM ``briefLinks #[← mkConstWithLevelParams name]
  closeMainGoal `snapshotOf (mkApp2 (mkConst ``Brief.Root.mk) term links)

/-- Capture the definition and local links from one quoted name. Supply a closed
definition with an explicit `List (Brief K)` type. Lean resolves the name during elaboration.
Pass the current environment. The snapshot reads the links from the named definition.
Keep the toolchain and scopes fixed. A change calls for review. It does not establish
that a rule became weaker. External links stay outside the snapshot. -/
def Brief.snapshotOf (env : Environment) (scopes : List Name) (root : Name)
    (budget : Nat := 10000) (source : Root root := by run_tac Gamelib.DesignDoc.Brief.Root.resolve) :
    Except SnapshotError (List Source) :=
  snapshotLinks env scopes root budget source.links none

/-- The first invalid source or citation in input order. -/
inductive Brief.CitationError (K S : Type) where
  | duplicateSource (source : S)
  | duplicateRow (key : K)
  | missingRow (key : K)
  | wrongRow (expected actual : K)
  | extraRow (key : K)
  | empty (key : K)
  | unknown (key : K) (source : S)
  | repeated (key : K) (source : S)
  deriving Repr, DecidableEq

/-- Check one nonempty citation list per row, in brief order. A source
can support several rows. Return uncited sources in catalog order.
The catalog and row keys must each be unique. The check verifies IDs
only. It cannot establish that a source supports a claim. -/
def Brief.auditCitations {S : Type} [DecidableEq K] [Hashable K] [DecidableEq S] [Hashable S]
    (rows : List (Brief K)) (catalog : List S) (citations : List (K × List S)) :
    Except (CitationError K S) (List S) := do
  let mut known : Std.HashSet S := ∅
  for source in catalog do
    if known.contains source then throw (.duplicateSource source)
    known := known.insert source
  let mut used : Std.HashSet S := ∅
  let mut keys : Std.HashSet K := ∅
  let mut rest := citations
  for row in rows do
    if keys.contains row.key then throw (.duplicateRow row.key)
    keys := keys.insert row.key
    let (k,refs) :: tail := rest | throw (.missingRow row.key)
    rest := tail
    if row.key != k then throw (.wrongRow row.key k)
    if refs.isEmpty then throw (.empty k)
    let mut seen : Std.HashSet S := ∅
    for source in refs do
      unless known.contains source do throw (.unknown k source)
      if seen.contains source then throw (.repeated k source)
      seen := seen.insert source
      used := used.insert source
  if let (k,_) :: _ := rest then throw (.extraRow k)
  return catalog.filter (!used.contains ·)

end Gamelib.DesignDoc
