import Gamelib.Simulation.Knockout
import Gamelib.Space.AreaMap.Vital
import Gamelib.Space.Blockout.Plan
import Gamelib.Tactic.Brief.Measure
import Gamelib.Verification.Balance.Lab
import Lean.Meta.Tactic.Delta

/-! Reject a brief that describes a map without including the map itself. -/

namespace Gamelib.DesignDoc
open Lean

/-- A topic that the brief must cover. If `types` is not empty, a row of the topic must
link a declaration of the design that has one of these types or gives a value with one of them. -/
structure Brief.MapTopic where
  title : String
  types : List Name := []
  deriving Repr, DecidableEq

namespace Brief.MapTopic

/-- Add these topics to `blockout` for a game of several courses. -/
def courses : List MapTopic := [⟨"World map",[``AreaMap]⟩, ⟨"Dead ends",[]⟩, ⟨"Optional route",[]⟩]

/-- Topics for a game of connected rooms with keys, clues and events. -/
def rooms : List MapTopic := [
  ⟨"Room plan",[``Plan]⟩, ⟨"Links and locks",[``AreaMap]⟩, ⟨"Complete route",[]⟩,
  ⟨"Dead ends",[]⟩, ⟨"Clues before puzzles",[]⟩, ⟨"Endings",[]⟩]

/-- Add these topics to `rooms` if the player can lose health, run from a hunter or hide. -/
def danger : List MapTopic := [
  ⟨"Health",[``AreaMap.Vital]⟩, ⟨"Chase",[``Blockout.Clash,``Blockout.Foe]⟩, ⟨"Hiding",[``Blockout.Zone]⟩]

/-- Add these topics to `expedition` if the player chooses the order of regions. -/
def openWorld : List MapTopic := [⟨"Region order",[``AreaMap]⟩, ⟨"Dead ends",[]⟩, ⟨"Spread of places",[]⟩]

/-- Topics for a level of solid shapes with real sizes, angles and moving bodies. -/
def blockout : List MapTopic := [
  ⟨"Solids",[``Blockout]⟩, ⟨"Moving solids",[``Blockout.Solid]⟩,
  ⟨"Player body",[``Blockout.Runner]⟩, ⟨"Complete run",[``Blockout.Trail]⟩, ⟨"Checkpoints",[]⟩,
  ⟨"Crowd and hard places",[``Blockout.Race]⟩]

/-- Topics for a tense scene in rooms with real sizes. -/
def scene : List MapTopic := [
  ⟨"Rooms",[``Blockout,``Blockout.Trek]⟩, ⟨"Doors",[]⟩, ⟨"Player",[``Blockout.Fighter]⟩, ⟨"Way through",[``Blockout.Clash]⟩,
  ⟨"Hunter",[``Blockout.Foe]⟩, ⟨"Hiding places",[``Blockout.Zone]⟩]

/-- Topics for team rounds and survival rounds on solid shapes. -/
def arenas : List MapTopic := [
  ⟨"Rounds",[``Knockout.Round]⟩, ⟨"Solids",[``Blockout]⟩, ⟨"Moving solids",[``Blockout.Solid]⟩,
  ⟨"Team round",[``Blockout.Rules,``Blockout.Race]⟩, ⟨"Survival round",[``Blockout.Race]⟩]

/-- Topics for open land with real sizes, stamina and guards. -/
def expedition : List MapTopic := [
  ⟨"Land",[``Blockout]⟩, ⟨"Travel rules",[``Blockout.Stamina,``Blockout.Trek]⟩, ⟨"Journeys",[``Blockout.Trek.Journey]⟩,
  ⟨"Closed places",[]⟩, ⟨"Sightlines",[]⟩, ⟨"Guards",[``Blockout.Guard]⟩,
  ⟨"Chases and fights",[``Blockout.Foe,``Blockout.Clash]⟩]

/-- Topics for the balance of a game with fights, upgrades or an economy. They need no map. -/
def balance : List MapTopic := [
  ⟨"Rules",[]⟩, ⟨"Parameters",[``Lab.Knob]⟩, ⟨"Win rate target",[``Lab.Band]⟩, ⟨"Choices",[]⟩,
  ⟨"Combinations",[]⟩, ⟨"Income and prices",[]⟩, ⟨"Saved results",[``Lab.Mark]⟩]

/-- Add this topic to every map list. A map without a flow does not say what the player does, learns and
gains. Run `guardBriefFlow` to stop a brief that hides the problems of its flow. -/
def direction : List MapTopic := [⟨"Flow of play",[``Flow]⟩]

end Brief.MapTopic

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

/-- Give the row keys for each topic. Require all topics, a sample for each topic and the
linked map types. A library function or an argument of a function does not count as a map. List every problem. Other rows of the brief need no topic.
Run `guardBrief` too. This check does not read the result or the meaning of a sample. -/
def guardBriefMap {K : Type} [DecidableEq K] [ToString K] (rows : List (Brief K))
    (topics : List Brief.MapTopic) (assignments : List (String × List K)) :
    Elab.Command.CommandElabM Unit := do
  if topics.isEmpty then throwError "empty map topic list"
  let mut issues := #[]
  for (title,_) in assignments do
    unless topics.any (·.title == title) do issues := issues.push s!"unknown map topic '{title}'"
  for topic in topics do
    let keys := (assignments.filter (·.1 == topic.title)).flatMap Prod.snd
    for k in keys do
      unless rows.any (·.key == k) do
        issues := issues.push s!"map topic '{topic.title}' names missing row '{toString k}'"
    let group := rows.filter fun row => keys.contains row.key
    if group.isEmpty then
      issues := issues.push s!"map topic '{topic.title}' has no row"
      continue
    unless group.any fun row => row.findings.any fun | .sample .. => true | _ => false do
      issues := issues.push s!"map topic '{topic.title}' has no sample"
    let linked ← (group.flatMap (·.links)).anyM fun name =>
      return (← Elab.Command.liftTermElabM (resultNames name)).any topic.types.contains
    unless topic.types.isEmpty || linked do
      issues := issues.push s!"map topic '{topic.title}' links no {String.intercalate " or " (topic.types.map toString)}"
  unless issues.isEmpty do throwError "{String.intercalate "\n" issues.toList}"

end Gamelib.DesignDoc
