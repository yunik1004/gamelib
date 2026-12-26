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
import Gamelib.Tactic.Brief.Topic
import Gamelib.Verification.Balance.Career
import Gamelib.Verification.Balance.Lab

/-! Topics for the brief of a game with a map, by kind of game. `guardBriefTopics` reads them. -/

namespace Gamelib.DesignDoc

namespace Brief.MapTopic

/-- Add these topics to `blockout` for a game of several courses. -/
def courses : List Topic := [⟨"World map",[``AreaMap]⟩, ⟨"Dead ends",[]⟩, ⟨"Optional route",[]⟩]

/-- Topics for a game of connected rooms with keys, clues and events. -/
def rooms : List Topic := [
  ⟨"Room plan",[``Plan]⟩, ⟨"Links and locks",[``AreaMap]⟩, ⟨"Complete route",[]⟩,
  ⟨"Dead ends",[]⟩, ⟨"Clues before puzzles",[]⟩, ⟨"Endings",[]⟩]

/-- Add these topics to `rooms` if the player can lose health, run from a hunter or hide. -/
def danger : List Topic := [
  ⟨"Health",[``AreaMap.Vital]⟩, ⟨"Chase",[``Blockout.Clash,``Blockout.Foe]⟩, ⟨"Hiding",[``Blockout.Zone]⟩]

/-- Add these topics to `expedition` if the player chooses the order of regions. -/
def openWorld : List Topic := [⟨"Region order",[``AreaMap]⟩, ⟨"Dead ends",[]⟩, ⟨"Spread of places",[]⟩]

/-- Topics for a level of solid shapes with real sizes, angles and moving bodies. -/
def blockout : List Topic := [
  ⟨"Solids",[``Blockout]⟩, ⟨"Moving solids",[``Blockout.Solid]⟩,
  ⟨"Player body",[``Blockout.Runner]⟩, ⟨"Complete run",[``Blockout.Trail]⟩, ⟨"Checkpoints",[]⟩,
  ⟨"Crowd and hard places",[``Blockout.Race]⟩]

/-- Topics for rooms with a puzzle that one player solves with a device, for example portals or a crate. Try every
placement of the device to find solutions that the designer did not plan. -/
def chambers : List Topic := [
  ⟨"Solids",[``Blockout]⟩, ⟨"Player body",[``Blockout.Runner]⟩, ⟨"Complete run",[``Blockout.Trail]⟩,
  ⟨"Every placement",[]⟩, ⟨"Needed device",[``Blockout.Barrier]⟩, ⟨"Lessons in order",[]⟩]

/-- Topics for a map on which two teams with guns fight for places. `RoundEconomy` holds the money between the rounds. -/
def rivalry : List Topic := [
  ⟨"Solids",[``Blockout]⟩, ⟨"Arrival times",[``Blockout.Skirmish]⟩, ⟨"Sightlines",[]⟩, ⟨"Attack plans",[``Blockout.Raid]⟩,
  ⟨"Defense",[``Blockout.Skirmish]⟩, ⟨"Weapons",[``Blockout.Gun]⟩, ⟨"Economy",[``RoundEconomy]⟩, ⟨"Win rate target",[``Lab.Band]⟩]

/-- Topics for a game of repeated runs through rooms with fights: one hero, waves of enemies, upgrades for one run and permanent upgrades between the runs. -/
def delve : List Topic := [
  ⟨"Solids",[``Blockout]⟩, ⟨"Hero",[``Blockout.Brawl.Hero]⟩, ⟨"Enemies",[``Blockout.Brawl.Enemy]⟩, ⟨"Room fights",[``Blockout.Brawl]⟩,
  ⟨"Doors",[]⟩, ⟨"Upgrades",[``Perk]⟩, ⟨"Combinations",[]⟩, ⟨"Build variety",[]⟩, ⟨"Permanent upgrades",[``Career.Shop]⟩,
  ⟨"Results by run",[``Career.Entry]⟩, ⟨"Win rate target",[``Lab.Band]⟩]

/-- Topics for a team that works against the clock, for example in a kitchen: stations, recipes, orders, stars and the use of each worker. -/
def workshops : List Topic := [
  ⟨"Solids",[``Blockout]⟩, ⟨"Stations",[``Blockout.Workplace]⟩, ⟨"Recipes",[``Workshop.Step]⟩, ⟨"Orders",[``Workshop.Stream]⟩, ⟨"Teams",[``Workshop.Staff]⟩,
  ⟨"Possible scores",[]⟩, ⟨"Stars",[``Workshop.StarGoal]⟩, ⟨"Bottleneck",[]⟩, ⟨"Use of each worker",[]⟩, ⟨"Narrow places",[]⟩, ⟨"Fixed roles",[]⟩,
  ⟨"Changing floor",[``Blockout.Solid]⟩, ⟨"Lessons in order",[]⟩]

/-- Topics for a tense scene in rooms with real sizes. -/
def scene : List Topic := [
  ⟨"Rooms",[``Blockout,``Blockout.Trek]⟩, ⟨"Doors",[]⟩, ⟨"Player",[``Blockout.Fighter]⟩, ⟨"Way through",[``Blockout.Clash]⟩,
  ⟨"Hunter",[``Blockout.Foe]⟩, ⟨"Hiding places",[``Blockout.Zone]⟩]

/-- Topics for puzzles with a soft body that grips with two hands and moves heavy things. Other ways and lost things need a search, because players do not follow the plan. -/
def ragdoll : List Topic := [
  ⟨"Solids",[``Blockout.Rig]⟩, ⟨"Body",[``Blockout.Puppet]⟩, ⟨"Joints and ropes",[``Blockout.Rig]⟩, ⟨"Planned way",[``Blockout.Rig.Act]⟩,
  ⟨"Clumsy players",[``Blockout.Rig.Clumsy]⟩, ⟨"Other ways",[``Blockout.Rig.Probe]⟩, ⟨"One hand",[]⟩, ⟨"Lost things",[``Blockout.Zone]⟩, ⟨"Wedged body",[]⟩]

/-- Topics for team rounds and survival rounds on solid shapes. -/
def arenas : List Topic := [
  ⟨"Rounds",[``Knockout.Round]⟩, ⟨"Solids",[``Blockout]⟩, ⟨"Moving solids",[``Blockout.Solid]⟩,
  ⟨"Team round",[``Blockout.Rules,``Blockout.Race]⟩, ⟨"Survival round",[``Blockout.Race]⟩]

/-- Topics for a physical brawl of many players in several arenas: everybody against everybody, with grabs, throws, knockouts and weapons, and a match of several rounds. -/
def brawlParty : List Topic := [
  ⟨"Characters",[``Blockout.Rumble.Brawler]⟩, ⟨"Solids",[``Blockout.Rumble]⟩, ⟨"Dangers",[``Blockout.Rumble]⟩, ⟨"Round length",[]⟩, ⟨"Ways to leave",[]⟩,
  ⟨"Fair starts",[``Lab.Band]⟩, ⟨"Fair characters",[``Lab.Band]⟩, ⟨"Weapons",[``Blockout.Rumble.Weapon]⟩, ⟨"Knockouts",[``Blockout.Rumble.Sleep]⟩, ⟨"Waiting",[]⟩,
  ⟨"New players",[``Blockout.Rumble.Pilot]⟩, ⟨"Teams",[``Blockout.Rumble]⟩, ⟨"Points of a match",[``PointMatch]⟩, ⟨"Crowding on the leader",[]⟩]

/-- Topics for open land with real sizes, stamina and guards. -/
def expedition : List Topic := [
  ⟨"Land",[``Blockout]⟩, ⟨"Travel rules",[``Blockout.Stamina,``Blockout.Trek]⟩, ⟨"Journeys",[``Blockout.Trek.Journey]⟩,
  ⟨"Closed places",[]⟩, ⟨"Sightlines",[]⟩, ⟨"Guards",[``Blockout.Guard]⟩,
  ⟨"Chases and fights",[``Blockout.Foe,``Blockout.Clash]⟩]

/-- Topics for the balance of a game with fights, upgrades or an economy. They need no map. -/
def balance : List Topic := [
  ⟨"Rules",[]⟩, ⟨"Parameters",[``Lab.Knob]⟩, ⟨"Win rate target",[``Lab.Band]⟩, ⟨"Choices",[]⟩,
  ⟨"Combinations",[]⟩, ⟨"Income and prices",[]⟩, ⟨"Saved results",[``Lab.Mark]⟩]

/-- Topics for a run with a deck of cards over a branching map. `DeckRun` and `CardFight` play the run, and `TurnPlay` bounds the plays of a turn. -/
def deckRun : List Topic := [
  ⟨"Cards and enemies",[``CardFight.Rules]⟩, ⟨"Map",[``Climb.Spec]⟩, ⟨"Every route",[]⟩, ⟨"Choice of routes",[]⟩, ⟨"Win rate target",[``Lab.Band]⟩,
  ⟨"Plans",[``DeckRun.Player]⟩, ⟨"Dead and forced cards",[]⟩, ⟨"Combinations",[]⟩, ⟨"Endless turns",[``TurnPlay]⟩, ⟨"Fight length",[]⟩,
  ⟨"Difficulty by floor",[]⟩, ⟨"Relics",[]⟩, ⟨"Gold and shops",[]⟩, ⟨"Parameters",[``Lab.Knob]⟩, ⟨"Saved results",[``Lab.Mark]⟩]

/-- Topics for a level that two or more players solve together. Try the level with one player less, and look for states from which nobody can finish. -/
def together : List Topic := [
  ⟨"Level and players",[``Blockout.Crew]⟩, ⟨"Player body",[``Blockout.Runner]⟩, ⟨"Complete solution",[]⟩, ⟨"Fewer players",[]⟩,
  ⟨"Exact map",[``AreaMap.Crew]⟩, ⟨"Dead ends",[]⟩, ⟨"Waiting",[]⟩, ⟨"Timing",[]⟩]

/-- Add these topics to `together` if the players have different powers. -/
def powers : List Topic := [⟨"Powers",[``Blockout.Crew.Power]⟩, ⟨"Needed powers",[]⟩]

end Brief.MapTopic

end Gamelib.DesignDoc
