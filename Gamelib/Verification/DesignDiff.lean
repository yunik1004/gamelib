import Gamelib.Logic.DesignDoc
import Std.Data.HashMap
import Std.Data.HashSet

/-! Diagnose invalid references and compare two versions of a design by key. -/

namespace Gamelib.DesignDoc

inductive Issue (K : Type) where
  | duplicate (key : K)
  | missing (consumer dependency : K)
  | failed (key : K) (source : String) (indices : List Nat)
  deriving Repr, DecidableEq

variable {K : Type} [DecidableEq K] [Hashable K]

private def index (rows : List (Row K)) := Std.HashMap.ofList (rows.map fun r => (r.key,r))

/-- Report structural errors in declaration order. Cyclic references are allowed. -/
def broken (rows : List (Row K)) : List (Issue K) := Id.run do
  let known := index rows
  let mut seen : Std.HashSet K := ∅
  let mut errors : Array (Issue K) := #[]
  for r in rows do
    if seen.contains r.key then errors := errors.push (.duplicate r.key)
    seen := seen.insert r.key
    for k in r.uses do
      unless known.contains k do errors := errors.push (.missing r.key k)
  return errors.toList

/-- Include failed samples alongside invalid keys. Unchecked rules remain in coverage. -/
def issues (rows : List (Row K)) : List (Issue K) :=
  broken rows ++ rows.filterMap fun r => match r.content.status? with
    | some (.tested ref _ (i::is)) => some (.failed r.key ref (i::is))
    | _ => none

/-- One shortest route to a seed. The first key in `via` is the direct
dependency of `key`. Seeds have an empty route. Share tails across consumers. -/
structure ImpactPath (K : Type) where
  key : K
  distance : Nat
  via : List K
  deriving Repr, DecidableEq

/-- Explain the impact of a change. Break ties in seed order and then in
declaration order at each branch. Ignore repeated visits, including cycles. -/
def impactPaths (rows : List (Row K)) (seeds : List K) : List (ImpactPath K) := Id.run do
  let mut reverse : Std.HashMap K (List K) := ∅
  for r in rows do
    for k in r.uses do
      reverse := reverse.insert k (r.key :: reverse.getD k [])
  let mut seen : Std.HashSet K := ∅
  let mut frontier := seeds.toArray.map fun k => (k, ([] : List K))
  let mut output : Array (ImpactPath K) := #[]
  for depth in [:rows.length+1] do
    if frontier.isEmpty then break
    let mut next := #[]
    for (k,via) in frontier do
      unless seen.contains k do
        seen := seen.insert k
        output := output.push ⟨k,depth,via⟩
        let path := k :: via
        for child in (reverse.getD k []).reverse do next := next.push (child,path)
    frontier := next
  return output.toList

/-- Follow reverse references breadth first. Include seeds in the result.
Each key occurs once, paired with its shortest distance from a seed. -/
def impact (rows : List (Row K)) (seeds : List K) : List (K × Nat) :=
  (impactPaths rows seeds).map fun path => (path.key,path.distance)

structure Edit (K : Type) where
  key : K
  before : Option (Row K)
  after : Option (Row K)
  deriving Repr, DecidableEq

/-- Subtract only measurements expressed in the same unit. -/
def Edit.delta (change : Edit K) : Option Rat := do
  let .parameter a u := (← change.before).content | none
  let .parameter b v := (← change.after).content | none
  guard (u = v)
  return b-a

structure Comparison (K : Type) where
  edits : List (Edit K)
  affected : List (K × Nat)
  deriving Repr, DecidableEq

/-- An unchanged summary cannot establish that the predicate, proof or cases
are unchanged. Such rows and their dependents need a fresh check. -/
def Row.needsReview (row : Row K) : Bool :=
  row.content.status?.isSome && Text.isBlank row.revision

/-- Reject ambiguous IDs and unresolved links. Compare labels, values, evidence
and ordered dependencies. Follow both old and new edges, including removed links.
List definite edits in `edits`. In `affected`, measure distance from a known
edit or an unversioned requirement. Rerun these checks to establish behavior. -/
def diff (old new : List (Row K)) : Except (List (Issue K) × List (Issue K)) (Comparison K) := do
  let problems := (broken old,broken new)
  unless problems.1.isEmpty && problems.2.isEmpty do throw problems
  let a := index old
  let b := index new
  let keys := old.map (·.key) ++ new.filterMap fun r =>
    if a.contains r.key then none else some r.key
  let edits := keys.filterMap fun k =>
    if a.get? k == b.get? k then none else some (Edit.mk k (a.get? k) (b.get? k))
  let unknown := new.filterMap fun r => if r.needsReview then some r.key else none
  return ⟨edits,impact (old ++ new) (edits.map (·.key) ++ unknown)⟩

/-- Recover one shortest explanation per affected key. Pass the rows used for
the comparison. A row that lost a link is an edit itself, so each path has only links of the new revision. -/
def Comparison.paths (report : Comparison K) (old new : List (Row K)) : List (ImpactPath K) :=
  impactPaths (old ++ new) (report.affected.filterMap fun (k,d) => if d == 0 then some k else none)

end Gamelib.DesignDoc
