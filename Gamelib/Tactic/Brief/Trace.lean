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

/-- Capture the brief definition and its local dependencies. Also follow
local links stored as names. External links stay outside the snapshot.
Pass the name of the definition that supplies the rows. Its declared
type must have the form `List (Brief K)`. The check does not unfold aliases
or compare the supplied rows with the value of the definition.
Use the same scopes for each revision.
Compare snapshots within one toolchain. A change calls for review and
does not establish whether a rule became weaker. -/
def Brief.snapshot {K : Type} (rows : List (Brief K)) (env : Environment)
    (scopes : List Name) (root : Name) (budget : Nat := 10000) :
    Except SnapshotError (List Source) := do
  let some info := env.find? root | throw (.capture (.unknown root))
  let .defnInfo decl := info | throw (.invalidRoot root)
  unless decl.type.isAppOfArity ``List 1 && decl.type.appArg!.isAppOfArity ``Brief 1 do
    throw (.invalidRoot root)
  let links := (rows.flatMap (·.links)).filter fun n =>
    scopes.any (·.isPrefixOf (privateToUserName n))
  let sources ← (capture env scopes (root :: links) budget).mapError SnapshotError.capture
  return sources.mergeSort fun a b => a.key ≤ b.key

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
