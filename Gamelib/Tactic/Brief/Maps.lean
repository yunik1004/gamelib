import Gamelib.Simulation.DeckRun
import Gamelib.Simulation.Knockout
import Gamelib.Simulation.Perk
import Gamelib.Simulation.RoundEconomy
import Gamelib.Simulation.Workshop.Audit
import Gamelib.Space.AreaMap.Crew
import Gamelib.Space.AreaMap.Vital
import Gamelib.Space.Blockout.Brawl
import Gamelib.Space.Blockout.Crew
import Gamelib.Space.Blockout.Limits
import Gamelib.Space.Blockout.Plan
import Gamelib.Space.Blockout.Rig.Explore
import Gamelib.Space.Blockout.Rig.Power
import Gamelib.Space.Blockout.Rumble.Contest
import Gamelib.Space.Blockout.Skirmish
import Gamelib.Space.Blockout.Workplace
import Gamelib.Tactic.Brief.Measure
import Gamelib.Verification.Balance.Career
import Gamelib.Verification.Balance.Lab
import Lean.Meta.Tactic.Delta

/-! Reject a brief that describes a map without including the map itself. -/

namespace Gamelib.DesignDoc
open Lean

/-- A topic that the brief must cover. If `types` is not empty, a row of the topic must
link a declaration of the design that has one of these types, holds one in a field or gives a value with one of them. -/
structure Brief.MapTopic where
  title : String
  types : List Name := []
  deriving Repr, DecidableEq, Inhabited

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

/-- Topics for rooms with a puzzle that one player solves with a device, for example portals or a crate. Try every
placement of the device to find solutions that the designer did not plan. -/
def chambers : List MapTopic := [
  ⟨"Solids",[``Blockout]⟩, ⟨"Player body",[``Blockout.Runner]⟩, ⟨"Complete run",[``Blockout.Trail]⟩,
  ⟨"Every placement",[]⟩, ⟨"Needed device",[``Blockout.Barrier]⟩, ⟨"Lessons in order",[]⟩]

/-- Topics for a map on which two teams with guns fight for places. `RoundEconomy` holds the money between the rounds. -/
def rivalry : List MapTopic := [
  ⟨"Solids",[``Blockout]⟩, ⟨"Arrival times",[``Blockout.Skirmish]⟩, ⟨"Sightlines",[]⟩, ⟨"Attack plans",[``Blockout.Raid]⟩,
  ⟨"Defense",[``Blockout.Skirmish]⟩, ⟨"Weapons",[``Blockout.Gun]⟩, ⟨"Economy",[``RoundEconomy]⟩, ⟨"Win rate target",[``Lab.Band]⟩]

/-- Topics for a game of repeated runs through rooms with fights: one hero, waves of enemies, upgrades for one run and permanent upgrades between the runs. -/
def delve : List MapTopic := [
  ⟨"Solids",[``Blockout]⟩, ⟨"Hero",[``Blockout.Brawl.Hero]⟩, ⟨"Enemies",[``Blockout.Brawl.Enemy]⟩, ⟨"Room fights",[``Blockout.Brawl]⟩,
  ⟨"Doors",[]⟩, ⟨"Upgrades",[``Perk]⟩, ⟨"Combinations",[]⟩, ⟨"Build variety",[]⟩, ⟨"Permanent upgrades",[``Career.Shop]⟩,
  ⟨"Results by run",[``Career.Entry]⟩, ⟨"Win rate target",[``Lab.Band]⟩]

/-- Topics for a team that works against the clock, for example in a kitchen: stations, recipes, orders, stars and the use of each worker. -/
def workshops : List MapTopic := [
  ⟨"Solids",[``Blockout]⟩, ⟨"Stations",[``Blockout.Workplace]⟩, ⟨"Recipes",[``Workshop.Step]⟩, ⟨"Orders",[``Workshop.Stream]⟩, ⟨"Teams",[``Workshop.Staff]⟩,
  ⟨"Possible scores",[]⟩, ⟨"Stars",[``Workshop.StarGoal]⟩, ⟨"Bottleneck",[]⟩, ⟨"Use of each worker",[]⟩, ⟨"Narrow places",[]⟩, ⟨"Fixed roles",[]⟩,
  ⟨"Changing floor",[``Blockout.Solid]⟩, ⟨"Lessons in order",[]⟩]

/-- Topics for a tense scene in rooms with real sizes. -/
def scene : List MapTopic := [
  ⟨"Rooms",[``Blockout,``Blockout.Trek]⟩, ⟨"Doors",[]⟩, ⟨"Player",[``Blockout.Fighter]⟩, ⟨"Way through",[``Blockout.Clash]⟩,
  ⟨"Hunter",[``Blockout.Foe]⟩, ⟨"Hiding places",[``Blockout.Zone]⟩]

/-- Topics for puzzles with a soft body that grips with two hands and moves heavy things. Other ways and lost things need a search, because players do not follow the plan. -/
def ragdoll : List MapTopic := [
  ⟨"Solids",[``Blockout.Rig]⟩, ⟨"Body",[``Blockout.Puppet]⟩, ⟨"Joints and ropes",[``Blockout.Rig]⟩, ⟨"Planned way",[``Blockout.Rig.Act]⟩,
  ⟨"Clumsy players",[``Blockout.Rig.Clumsy]⟩, ⟨"Other ways",[``Blockout.Rig.Probe]⟩, ⟨"One hand",[]⟩, ⟨"Lost things",[``Blockout.Zone]⟩, ⟨"Wedged body",[]⟩]

/-- Topics for team rounds and survival rounds on solid shapes. -/
def arenas : List MapTopic := [
  ⟨"Rounds",[``Knockout.Round]⟩, ⟨"Solids",[``Blockout]⟩, ⟨"Moving solids",[``Blockout.Solid]⟩,
  ⟨"Team round",[``Blockout.Rules,``Blockout.Race]⟩, ⟨"Survival round",[``Blockout.Race]⟩]

/-- Topics for a physical brawl of many players in several arenas: everybody against everybody, with grabs, throws, knockouts and weapons, and a match of several rounds. -/
def brawlParty : List MapTopic := [
  ⟨"Characters",[``Blockout.Rumble.Brawler]⟩, ⟨"Solids",[``Blockout.Rumble]⟩, ⟨"Dangers",[``Blockout.Rumble]⟩, ⟨"Round length",[]⟩, ⟨"Ways to leave",[]⟩,
  ⟨"Fair starts",[``Lab.Band]⟩, ⟨"Fair characters",[``Lab.Band]⟩, ⟨"Weapons",[``Blockout.Rumble.Weapon]⟩, ⟨"Knockouts",[``Blockout.Rumble.Sleep]⟩, ⟨"Waiting",[]⟩,
  ⟨"New players",[``Blockout.Rumble.Pilot]⟩, ⟨"Teams",[``Blockout.Rumble]⟩, ⟨"Points of a match",[``PointMatch]⟩, ⟨"Crowding on the leader",[]⟩]

/-- Topics for open land with real sizes, stamina and guards. -/
def expedition : List MapTopic := [
  ⟨"Land",[``Blockout]⟩, ⟨"Travel rules",[``Blockout.Stamina,``Blockout.Trek]⟩, ⟨"Journeys",[``Blockout.Trek.Journey]⟩,
  ⟨"Closed places",[]⟩, ⟨"Sightlines",[]⟩, ⟨"Guards",[``Blockout.Guard]⟩,
  ⟨"Chases and fights",[``Blockout.Foe,``Blockout.Clash]⟩]

/-- Topics for the balance of a game with fights, upgrades or an economy. They need no map. -/
def balance : List MapTopic := [
  ⟨"Rules",[]⟩, ⟨"Parameters",[``Lab.Knob]⟩, ⟨"Win rate target",[``Lab.Band]⟩, ⟨"Choices",[]⟩,
  ⟨"Combinations",[]⟩, ⟨"Income and prices",[]⟩, ⟨"Saved results",[``Lab.Mark]⟩]

/-- Topics for a run with a deck of cards over a branching map. `DeckRun` and `CardFight` play the run, and `TurnPlay` bounds the plays of a turn. -/
def deckRun : List MapTopic := [
  ⟨"Cards and enemies",[``CardFight.Rules]⟩, ⟨"Map",[``Climb.Spec]⟩, ⟨"Every route",[]⟩, ⟨"Choice of routes",[]⟩, ⟨"Win rate target",[``Lab.Band]⟩,
  ⟨"Plans",[``DeckRun.Player]⟩, ⟨"Dead and forced cards",[]⟩, ⟨"Combinations",[]⟩, ⟨"Endless turns",[``TurnPlay]⟩, ⟨"Fight length",[]⟩,
  ⟨"Difficulty by floor",[]⟩, ⟨"Relics",[]⟩, ⟨"Gold and shops",[]⟩, ⟨"Parameters",[``Lab.Knob]⟩, ⟨"Saved results",[``Lab.Mark]⟩]

/-- Topics for a level that two or more players solve together. Try the level with one player less, and look for states from which nobody can finish. -/
def together : List MapTopic := [
  ⟨"Level and players",[``Blockout.Crew]⟩, ⟨"Player body",[``Blockout.Runner]⟩, ⟨"Complete solution",[]⟩, ⟨"Fewer players",[]⟩,
  ⟨"Exact map",[``AreaMap.Crew]⟩, ⟨"Dead ends",[]⟩, ⟨"Waiting",[]⟩, ⟨"Timing",[]⟩]

/-- Add these topics to `together` if the players have different powers. -/
def powers : List MapTopic := [⟨"Powers",[``Blockout.Crew.Power]⟩, ⟨"Needed powers",[]⟩]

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
      return (← Elab.Command.liftTermElabM (do inside 3 (← resultNames name))).any topic.types.contains
    unless topic.types.isEmpty || linked do
      issues := issues.push s!"map topic '{topic.title}' links no {String.intercalate " or " (topic.types.map toString)}"
  unless issues.isEmpty do throwError "{String.intercalate "\n" issues.toList}"

end Gamelib.DesignDoc
