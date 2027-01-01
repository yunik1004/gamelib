import Gamelib.Tactic.Brief.Flow
import Lean.Meta.Tactic.Delta

/-! Require that a brief covers a list of topics. A topic can demand that a row links a part of the design itself, so a brief
cannot describe a map without the map. The lists for a kind of game are in `Tactic.Brief.Maps` and in the files beside it. -/

namespace Gamelib.DesignDoc
open Lean

/-- A topic that the brief must cover. If `types` is not empty, a row of the topic must
link a declaration of the design that has one of these types, holds one in a field or gives a value with one of them. -/
structure Brief.Topic where
  title : String
  types : List Name := []
  deriving Repr, DecidableEq, Inhabited

/-- Add this topic to every list for a map. A map without a flow does not say what the player does, learns and
gains. Run `guardBriefFlow` to stop a brief that hides the problems of its flow. -/
def Brief.MapTopic.direction : List Topic := [⟨"Flow of play",[``Flow]⟩]

/-- The names in the result type of a declaration. Abbreviations are open. A declaration of the library
gives no names, because it is a tool and not a part of a design. -/
private def resultNames (name : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let some info := env.find? name | return #[]
  if let some i := env.getModuleIdxFor? name then
    if (env.header.moduleNames[i.toNat]?).any (·.getRoot == `Gamelib) then return #[]
  Meta.forallTelescopeReducing info.type fun _ result => do
    let full ← Lean.Meta.deltaExpand result fun n => getReducibilityStatusCore env n matches .reducible
    return result.getUsedConstants ++ full.getUsedConstants

/-- Add the types inside of the given types, up to `depth` levels deep: a list of records with a map in a field contains a map. -/
private def inside (depth : Nat) (names : Array Name) : MetaM (Array Name) := do
  let env ← getEnv
  let mut out := names
  let mut now := names
  for _ in [0:depth] do
    let mut next := #[]
    for n in now do
      let some (.inductInfo i) := env.find? n | continue
      for c in i.ctors do
        let some info := env.find? c | continue
        let found ← Meta.forallTelescope info.type fun xs _ => xs.flatMapM fun x => return (← Meta.inferType x).getUsedConstants
        for t in found do unless out.contains t do
          out := out.push t
          next := next.push t
    now := next
  return out

/-- Give the row keys for each topic. Require all topics, a sample for each topic and the
linked map types. A type counts too if one of its fields holds the wanted type, up to three levels deep. A library function or an argument of a function does not count as a map. List every problem. Other rows of the brief need no topic.
Run `guardBrief` too. This check does not read the result or the meaning of a sample. -/
def guardBriefTopics {K : Type} [DecidableEq K] [ToString K] (rows : List (Brief K))
    (topics : List Brief.Topic) (assignments : List (String × List K)) :
    Elab.Command.CommandElabM Unit := do
  if topics.isEmpty then throwError "the topic list is empty"
  let mut issues := #[]
  for (title,_) in assignments do
    unless topics.any (·.title == title) do issues := issues.push s!"unknown topic '{title}'"
  for topic in topics do
    let keys := (assignments.filter (·.1 == topic.title)).flatMap Prod.snd
    for k in keys do
      unless rows.any (·.key == k) do
        issues := issues.push s!"topic '{topic.title}' names missing row '{toString k}'"
    let group := rows.filter fun row => keys.contains row.key
    if group.isEmpty then
      issues := issues.push s!"topic '{topic.title}' has no row"
      continue
    unless group.any fun row => row.findings.any fun | .sample .. => true | _ => false do
      issues := issues.push s!"topic '{topic.title}' has no sample"
    let linked ← (group.flatMap (·.links)).anyM fun name =>
      return (← Elab.Command.liftTermElabM (do inside 3 (← resultNames name))).any topic.types.contains
    unless topic.types.isEmpty || linked do
      issues := issues.push s!"topic '{topic.title}' links no definition with a value of the type {String.intercalate " or " (topic.types.map toString)}. A link to the type itself is not enough"
  throwIssues issues.toList

end Gamelib.DesignDoc
