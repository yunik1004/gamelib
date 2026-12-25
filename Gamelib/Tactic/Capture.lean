import Lean.Environment
import Lean.Util.FoldConsts
import Lean.Data.Json
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.Old

/-! Capture the declarations used by a set of named roots. -/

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

-- Nullary constructors of one type have identical types and no bodies.
-- Include the declaration order before sorting links for display.
private def signature (c : ConstantInfo) : UInt64 :=
  match c with
  | .inductInfo i => hash (i.type, i.ctors, i.numParams, i.numIndices)
  | .ctorInfo k => hash (k.type, k.cidx, k.numParams, k.numFields)
  | _ => hash (c.type, c.value? true)

/-- The definitions that run in place of a declaration. The logical value does not show the body of a `partial`
definition or the target of `implemented_by`. -/
private def runs (env : Environment) (n : Name) (c : ConstantInfo) : List Name :=
  (Compiler.getImplementedBy? env n).toList ++
    if c matches .opaqueInfo _ then [Compiler.mkUnsafeRecName n].filter env.contains else []

/-- Follow references in types and available bodies inside the given namespaces.
Include helpers, constructor order, recursive and `partial` definitions, `implemented_by` targets and proofs.
The code behind `extern` and the replacements of `csimp` stay outside. A missing root or exhausted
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
    for dep in c.getUsedConstantsAsSet.toList ++ runs env n c do
      if dep != n && localName dep && !links.contains dep then
        links := links.push dep
        unless seen.contains dep do
          seen := seen.insert dep
          todo := todo.push dep
    result := result.push ⟨n.toString,toString (signature c),
      (links.qsort Name.lt).toList.map (·.toString)⟩
  if let some n := todo[result.size]? then throw (.budget n)
  return result.toList

end Gamelib.DesignDoc
