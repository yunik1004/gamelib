import VersoManual
import Gamelib.Logic.Readings
import Gamelib.Space.Blockout.Plan
import Gamelib.Tactic.Brief.BlockWorlds
import Gamelib.Tactic.Brief.BodyGames
import Gamelib.Tactic.Brief.Circuits
import Gamelib.Tactic.Brief.Continents
import Gamelib.Tactic.Brief.Empires
import Gamelib.Tactic.Brief.Flights
import Gamelib.Tactic.Brief.Machines
import Gamelib.Tactic.Brief.OnlineWorlds
import Gamelib.Tactic.Brief.CardBattles
import Gamelib.Tactic.Brief.Draft
import Gamelib.Tactic.Brief.Duels
import Gamelib.Tactic.Brief.Factories
import Gamelib.Tactic.Brief.Fighters
import Gamelib.Tactic.Brief.Interfaces
import Gamelib.Tactic.Brief.Maps
import Gamelib.Tactic.Brief.Measure
import Gamelib.Tactic.Brief.Mysteries
import Gamelib.Tactic.Brief.Probe
import Gamelib.Tactic.Brief.Puppets
import Gamelib.Tactic.Brief.Puzzles
import Gamelib.Tactic.Brief.Racing
import Gamelib.Tactic.Brief.Rhythm
import Gamelib.Tactic.Brief.Monsters
import Gamelib.Tactic.Brief.Shooters
import Gamelib.Tactic.Brief.Sieges
import Gamelib.Tactic.Brief.Tactics
import Gamelib.Tactic.Brief.Tables
import Gamelib.Tactic.Brief.Topic
import Gamelib.Tactic.Brief.Trace
import Gamelib.Tactic.Brief.Village
import Gamelib.Tactic.Brief.Colonies
import Gamelib.Tactic.Brief.HiddenRoles
import Gamelib.Tactic.Brief.Hooks
import Gamelib.Tactic.Brief.Hordes
import Gamelib.Tactic.Brief.PartyBattles
import Gamelib.Tactic.Brief.Sports
import Gamelib.Verification.Balance.Choice
import Gamelib.Verification.Balance.Lab
import Gamelib.Tactic.Brief.Wars
import Gamelib.Tactic.Brief.Whole
import Gamelib.Verification.Evaluation.Brief

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Write a brief for a new game" =>
%%%
tag := "briefs"
%%%

A brief is a Lean file with the design of a game and a list of rows about it. Lean checks the file each time you change a number.

* A *row* has a key, a title, links to declarations of the design and a list of findings.
* A *sample* is a check in a row. It runs a rule or a simulation and compares the result with a *limit*.
* A *review* is an instruction for a person, such as a play test.
* An *aim* tells what the player learns, decides or feels because of a row.
* An *issue* is a problem that a library function finds in a definition, such as two rooms that overlap.

Work in this order:

1. {ref "briefs-start"}[Copy the small brief below] and run it.
2. {ref "brief-kind"}[Choose the topics for your kind of game], and open its example brief.
3. Write the rules, sizes and numbers of the design as definitions. The guide for your area shows how:
   {ref "maps"}[levels and maps], {ref "balance"}[fights, cards and balance], {ref "economy"}[economy], {ref "genres"}[whole kinds of games], {ref "modeling"}[rules, cameras and rhythm],
   {ref "controls"}[controls], {ref "layout"}[screens] or {ref "assets"}[characters].
4. Find a check for each question. Use the tables of [design questions](https://github.com/yunik1004/gamelib/blob/main/docs/Modules.md#find-a-check-for-a-design-question).
5. {ref "brief-rows"}[Write a row for each statement of the design], with samples and reviews.
6. {ref "brief-flow"}[Write the flow of play] and {ref "brief-measure"}[compare it with a simulation].
7. {ref "brief-aims"}[State the aim of each row] and where each limit comes from.
8. {ref "brief-samples"}[Reject samples that test nothing]. A sample that plays many games needs `swaps` or a broken version.
9. {ref "brief-whole"}[Answer the questions of the people who build the game]: camera, look, inputs, units and more.
10. Let people play. Record each play test in the aims. No check replaces this step.

While you work, {ref "brief-draft"}[run only the rows that you change].

If the brief follows a written source, also {ref "brief-sources"}[record what each source says].

# Start with a small brief
%%%
tag := "briefs-start"
%%%

Save this file as `Brief.lean` in your project and run `lake lean Brief.lean`. Lean reports an error at each command that fails.

Import `Gamelib.Tactic.Brief.Probe`, `Gamelib.Tactic.Brief.Topic`.

```lean
namespace BriefExamples.Start
open Gamelib.DesignDoc

/-! The design, in meters. -/
def jump : Nat := 4
def gaps : List Nat := [2,3]
def flow : Flow := {beats := [
  {name := "Meadow", seconds := 30, role := .teach, skill := "jump", strain := 1,
    reward := "a coin", art := ["grass"]},
  {name := "Ravine", seconds := 40, role := .test, skill := "jump", strain := 3,
    reward := "a view", story := "The bridge broke in a storm.", art := ["rocks","wind"]}]}

/-! The brief. -/
def rows : List (Brief Nat) := [
  ⟨1,"Gaps",[``gaps,``jump],[.sample "A jump crosses each gap" (gaps.all (· < jump)),
    .review "Watch a new player at the last gap."]⟩,
  ⟨2,"Flow of play",[``flow],[.sample "The first beat is easy" ((flow.beats.map (·.strain)).head? == some 1),
    .review "Ask a new player what each part taught."]⟩]
def topics : List Brief.Topic := ⟨"Gaps",[]⟩ :: Brief.MapTopic.direction
def aims : List (Brief.Aim Nat) := [
  ⟨1,"The player trusts the jump.",[
    .limit "A jump crosses each gap" (.derived [``jump] "A gap longer than a jump ends the run.")],[]⟩,
  ⟨2,"The player learns before a test.",[
    .limit "The first beat is easy" (.assumed "The first part should not frighten anybody.")],
    flow.gaps⟩]
def version : String := Brief.version (jump,gaps,flow)

/-! The checks. -/
run_cmd do
  let rows := rows
  Brief.together [
    guardBrief [1,2] rows,
    guardBriefTopics rows topics [("Gaps",[1]),("Flow of play",[2])],
    guardBriefFlow aims 2 flow,
    -- Nobody has played the design, so both rows are open.
    guardBriefAims rows aims version (admitted := [1,2]),
    guardBriefSamples rows ``rows]
end BriefExamples.Start
```

Change 3 to 5 in `gaps` and run the file again. Lean then names the sample that fails.
{name Gamelib.DesignDoc.Brief.together}`Brief.together` runs all checks and shows the problems of all of them.

# Choose the topics for your kind of game
%%%
tag := "brief-kind"
%%%

A brief can pass all its samples and still omit an important part, such as the map.
Use {name Gamelib.DesignDoc.guardBriefTopics}`guardBriefTopics` with a topic list for the kind of game.
Each topic needs a row and a sample. Some topics also need a link to a map declaration.

Import `Gamelib.Tactic.Brief.Maps`.

```lean
namespace BriefExamples.Kind
open Gamelib Gamelib.DesignDoc

def plan : Plan String String := {rooms := [⟨"hall",{},⟨8,6,3⟩⟩], doors := []}
def size : Nat := 3
def topics : List Brief.Topic := [⟨"Room plan",[``Plan]⟩]
def rows : List (Brief Nat) := [
  ⟨1,"Room plan",[``plan],[.sample "one room" (plan.issues == [])]⟩,
  ⟨2,"Room size",[``size],[.sample "three doors" (size == 3)]⟩]
run_cmd guardBriefTopics rows topics [("Room plan",[1])]

end BriefExamples.Kind
```

Join the lists for your game with `++`. Always append {name Gamelib.DesignDoc.Brief.MapTopic.direction}`MapTopic.direction`, which asks for the flow of play.
You can also write a topic of your own, as the example does. The lists are in `Gamelib.Tactic.Brief.Maps` and in the modules beside it.

:::table +header
*
  * Kind of game
  * Start with
  * Add if the game has it
  * Example brief
*
  * Side-view or 3D course with obstacles
  * {name Gamelib.DesignDoc.Brief.MapTopic.blockout}`MapTopic.blockout`
  * {name Gamelib.DesignDoc.Brief.MapTopic.courses}`MapTopic.courses`
*
  * Rooms with keys, clues and events
  * {name Gamelib.DesignDoc.Brief.MapTopic.rooms}`MapTopic.rooms`
  * {name Gamelib.DesignDoc.Brief.MapTopic.danger}`MapTopic.danger`
*
  * One tense scene in a few rooms
  * {name Gamelib.DesignDoc.Brief.MapTopic.scene}`MapTopic.scene`
  * None
*
  * Detective story
  * {name Gamelib.DesignDoc.Brief.MysteryTopic.inquiry}`MysteryTopic.inquiry`
  * {name Gamelib.DesignDoc.Brief.MysteryTopic.branches}`MysteryTopic.branches`, {name Gamelib.DesignDoc.Brief.MysteryTopic.places}`MysteryTopic.places`
*
  * Visual novel or quest talks
  * {name Gamelib.DesignDoc.Brief.MysteryTopic.branches}`MysteryTopic.branches`
  * {name Gamelib.DesignDoc.Brief.InterfaceTopic.talk}`InterfaceTopic.talk`
*
  * Open land
  * {name Gamelib.DesignDoc.Brief.MapTopic.expedition}`MapTopic.expedition`
  * {name Gamelib.DesignDoc.Brief.MapTopic.openWorld}`MapTopic.openWorld`
*
  * Puzzle rooms with a device
  * {name Gamelib.DesignDoc.Brief.MapTopic.chambers}`MapTopic.chambers`
  * None
*
  * Puzzles with a soft body
  * {name Gamelib.DesignDoc.Brief.MapTopic.ragdoll}`MapTopic.ragdoll`
  * None
*
  * Level for two or more players together
  * {name Gamelib.DesignDoc.Brief.MapTopic.together}`MapTopic.together`
  * {name Gamelib.DesignDoc.Brief.MapTopic.powers}`MapTopic.powers`
*
  * Party rounds and survival rounds
  * {name Gamelib.DesignDoc.Brief.MapTopic.arenas}`MapTopic.arenas`
  * None
*
  * Brawl of many players
  * {name Gamelib.DesignDoc.Brief.MapTopic.brawlParty}`MapTopic.brawlParty`
  * None
*
  * Two teams with guns
  * {name Gamelib.DesignDoc.Brief.MapTopic.rivalry}`MapTopic.rivalry`
  * None
*
  * Repeated runs through rooms with fights
  * {name Gamelib.DesignDoc.Brief.MapTopic.delve}`MapTopic.delve`
  * None
*
  * Tower defense
  * {name Gamelib.DesignDoc.Brief.MapTopic.sieges}`MapTopic.sieges`
  * {name Gamelib.DesignDoc.Brief.MapTopic.mazes}`MapTopic.mazes`, {name Gamelib.DesignDoc.Brief.MapTopic.campaigns}`MapTopic.campaigns`
*
  * Turn-based squad
  * {name Gamelib.DesignDoc.Brief.MapTopic.squads}`MapTopic.squads`
  * {name Gamelib.DesignDoc.Brief.MapTopic.rosters}`MapTopic.rosters`
*
  * Kitchen or workshop against the clock
  * {name Gamelib.DesignDoc.Brief.MapTopic.workshops}`MapTopic.workshops`
  * None
*
  * Factory
  * {name Gamelib.DesignDoc.Brief.MapTopic.factories}`MapTopic.factories`
  * {name Gamelib.DesignDoc.Brief.MapTopic.electricity}`MapTopic.electricity`, {name Gamelib.DesignDoc.Brief.MapTopic.growing}`MapTopic.growing`, {name Gamelib.DesignDoc.Brief.MapTopic.randomLand}`MapTopic.randomLand`
*
  * Farm or village life
  * {name Gamelib.DesignDoc.Brief.VillageTopic.days}`VillageTopic.days`
  * {name Gamelib.DesignDoc.Brief.VillageTopic.people}`VillageTopic.people`, {name Gamelib.DesignDoc.Brief.VillageTopic.collection}`VillageTopic.collection`, {name Gamelib.DesignDoc.Brief.VillageTopic.home}`VillageTopic.home`, {name Gamelib.DesignDoc.Brief.VillageTopic.fishing}`VillageTopic.fishing`
*
  * Racing
  * {name Gamelib.DesignDoc.Brief.RacingTopic.circuits}`RacingTopic.circuits`
  * {name Gamelib.DesignDoc.Brief.RacingTopic.karts}`RacingTopic.karts`, {name Gamelib.DesignDoc.Brief.RacingTopic.cup}`RacingTopic.cup`, {name Gamelib.DesignDoc.Brief.RacingTopic.splitScreen}`RacingTopic.splitScreen`, {name Gamelib.DesignDoc.Brief.RacingTopic.online}`RacingTopic.online`
*
  * Collect and raise monsters
  * {name Gamelib.DesignDoc.Brief.MonsterTopic.rules}`MonsterTopic.rules`, {name Gamelib.DesignDoc.Brief.MonsterTopic.kinds}`MonsterTopic.kinds`, {name Gamelib.DesignDoc.Brief.MonsterTopic.journey}`MonsterTopic.journey`, {name Gamelib.DesignDoc.Brief.MonsterTopic.screens}`MonsterTopic.screens`
  * None
  * [Gold](https://github.com/yunik1004/gamelib/tree/main/GamelibTest/Gold)
*
  * Shooter with levels
  * {name Gamelib.DesignDoc.Brief.ShooterTopic.fights}`ShooterTopic.fights`, {name Gamelib.DesignDoc.Brief.ShooterTopic.levels}`ShooterTopic.levels`, {name Gamelib.DesignDoc.Brief.ShooterTopic.screens}`ShooterTopic.screens`
  * {name Gamelib.DesignDoc.Brief.ShooterTopic.tactics}`ShooterTopic.tactics`, {name Gamelib.DesignDoc.Brief.ShooterTopic.teams}`ShooterTopic.teams`, {name Gamelib.DesignDoc.Brief.ShooterTopic.lastSquad}`ShooterTopic.lastSquad`
*
  * Role-playing game with battles from a menu
  * {name Gamelib.DesignDoc.Brief.PartyTopic.battles}`PartyTopic.battles`
  * {name Gamelib.DesignDoc.Brief.PartyTopic.dungeons}`PartyTopic.dungeons`, {name Gamelib.DesignDoc.Brief.PartyTopic.duels}`PartyTopic.duels`
*
  * Survival run, bullet hell, arena or hunt for gear, seen from above
  * {name Gamelib.DesignDoc.Brief.HordeTopic.action}`HordeTopic.action`
  * {name Gamelib.DesignDoc.Brief.HordeTopic.runs}`HordeTopic.runs`, {name Gamelib.DesignDoc.Brief.HordeTopic.patterns}`HordeTopic.patterns`, {name Gamelib.DesignDoc.Brief.HordeTopic.rooms}`HordeTopic.rooms`, {name Gamelib.DesignDoc.Brief.HordeTopic.gear}`HordeTopic.gear`, {name Gamelib.DesignDoc.Brief.HordeTopic.together}`HordeTopic.together`
*
  * Real-time strategy, auto battler, card arena or lanes with heroes
  * {name Gamelib.DesignDoc.Brief.WarTopic.armies}`WarTopic.armies`
  * {name Gamelib.DesignDoc.Brief.WarTopic.economies}`WarTopic.economies`, {name Gamelib.DesignDoc.Brief.WarTopic.shops}`WarTopic.shops`, {name Gamelib.DesignDoc.Brief.WarTopic.hands}`WarTopic.hands`, {name Gamelib.DesignDoc.Brief.WarTopic.heroes}`WarTopic.heroes`
*
  * Team sport
  * {name Gamelib.DesignDoc.Brief.SportTopic.matches_}`SportTopic.matches_`
  * {name Gamelib.DesignDoc.Brief.SportTopic.powers}`SportTopic.powers`, {name Gamelib.DesignDoc.Brief.SportTopic.contact}`SportTopic.contact`, {name Gamelib.DesignDoc.Brief.SportTopic.blocks}`SportTopic.blocks`, {name Gamelib.DesignDoc.Brief.SportTopic.leagues}`SportTopic.leagues`
*
  * Colony, town or park with people
  * {name Gamelib.DesignDoc.Brief.ColonyTopic.colonies}`ColonyTopic.colonies`
  * {name Gamelib.DesignDoc.Brief.ColonyTopic.towns}`ColonyTopic.towns`, {name Gamelib.DesignDoc.Brief.ColonyTopic.parks}`ColonyTopic.parks`, {name Gamelib.DesignDoc.Brief.ColonyTopic.chains}`ColonyTopic.chains`, {name Gamelib.DesignDoc.Brief.ColonyTopic.screens}`ColonyTopic.screens`
*
  * World of blocks
  * {name Gamelib.DesignDoc.Brief.BlockTopic.worlds}`BlockTopic.worlds`
  * {name Gamelib.DesignDoc.Brief.BlockTopic.dangers}`BlockTopic.dangers`, {name Gamelib.DesignDoc.Brief.BlockTopic.flows}`BlockTopic.flows`, {name Gamelib.DesignDoc.Brief.BlockTopic.screens}`BlockTopic.screens`
*
  * Machines that the player builds
  * {name Gamelib.DesignDoc.Brief.MachineTopic.machines}`MachineTopic.machines`
  * {name Gamelib.DesignDoc.Brief.MachineTopic.carts}`MachineTopic.carts`, {name Gamelib.DesignDoc.Brief.MachineTopic.wings}`MachineTopic.wings`, {name Gamelib.DesignDoc.Brief.MachineTopic.arms}`MachineTopic.arms`, {name Gamelib.DesignDoc.Brief.MachineTopic.rockets}`MachineTopic.rockets`, {name Gamelib.DesignDoc.Brief.MachineTopic.screens}`MachineTopic.screens`
*
  * Large open world
  * {name Gamelib.DesignDoc.Brief.ContinentTopic.worlds}`ContinentTopic.worlds`
  * {name Gamelib.DesignDoc.Brief.ContinentTopic.growth}`ContinentTopic.growth`, {name Gamelib.DesignDoc.Brief.ContinentTopic.gear}`ContinentTopic.gear`, {name Gamelib.DesignDoc.Brief.ContinentTopic.memory}`ContinentTopic.memory`
*
  * Empires with research, treaties and heirs
  * {name Gamelib.DesignDoc.Brief.EmpireTopic.empires}`EmpireTopic.empires`
  * {name Gamelib.DesignDoc.Brief.EmpireTopic.houses}`EmpireTopic.houses`, {name Gamelib.DesignDoc.Brief.EmpireTopic.parleys}`EmpireTopic.parleys`, {name Gamelib.DesignDoc.Brief.EmpireTopic.screens}`EmpireTopic.screens`
*
  * Online world with a market and groups
  * {name Gamelib.DesignDoc.Brief.OnlineTopic.populations}`OnlineTopic.populations`
  * {name Gamelib.DesignDoc.Brief.OnlineTopic.groups}`OnlineTopic.groups`, {name Gamelib.DesignDoc.Brief.OnlineTopic.alone}`OnlineTopic.alone`, {name Gamelib.DesignDoc.Brief.OnlineTopic.services}`OnlineTopic.services`
*
  * Realistic flight
  * {name Gamelib.DesignDoc.Brief.FlightTopic.flights}`FlightTopic.flights`
  * {name Gamelib.DesignDoc.Brief.FlightTopic.careers}`FlightTopic.careers`, {name Gamelib.DesignDoc.Brief.FlightTopic.cockpits}`FlightTopic.cockpits`
*
  * Realistic races
  * {name Gamelib.DesignDoc.Brief.CircuitTopic.driving}`CircuitTopic.driving`
  * {name Gamelib.DesignDoc.Brief.CircuitTopic.racing}`CircuitTopic.racing`, {name Gamelib.DesignDoc.Brief.CircuitTopic.endurance}`CircuitTopic.endurance`, {name Gamelib.DesignDoc.Brief.CircuitTopic.career}`CircuitTopic.career`
*
  * Headset game with the hands and the body
  * {name Gamelib.DesignDoc.Brief.BodyTopic.bodies}`BodyTopic.bodies`
  * {name Gamelib.DesignDoc.Brief.BodyTopic.charts}`BodyTopic.charts`, {name Gamelib.DesignDoc.Brief.BodyTopic.worlds}`BodyTopic.worlds`, {name Gamelib.DesignDoc.Brief.BodyTopic.tools}`BodyTopic.tools`
*
  * Cards, dice or pieces on a table
  * {name Gamelib.DesignDoc.Brief.TableTopic.tables}`TableTopic.tables`
  * {name Gamelib.DesignDoc.Brief.TableTopic.cooperative}`TableTopic.cooperative`, {name Gamelib.DesignDoc.Brief.TableTopic.rivals}`TableTopic.rivals`
*
  * One against many, or another game without an engine
  * None. Write your own list
  * None
*
  * Secret roles or bluffing
  * {name Gamelib.DesignDoc.Brief.HiddenRoleTopic.tables}`HiddenRoleTopic.tables`
  * {name Gamelib.DesignDoc.Brief.HiddenRoleTopic.nights}`HiddenRoleTopic.nights`, {name Gamelib.DesignDoc.Brief.HiddenRoleTopic.missions}`HiddenRoleTopic.missions`, {name Gamelib.DesignDoc.Brief.HiddenRoleTopic.elections}`HiddenRoleTopic.elections`, {name Gamelib.DesignDoc.Brief.HiddenRoleTopic.crews}`HiddenRoleTopic.crews`, {name Gamelib.DesignDoc.Brief.HiddenRoleTopic.bluffs}`HiddenRoleTopic.bluffs`
*
  * Fighting game
  * {name Gamelib.DesignDoc.Brief.FighterTopic.versus}`FighterTopic.versus`
  * {name Gamelib.DesignDoc.Brief.FighterTopic.guards}`FighterTopic.guards`, {name Gamelib.DesignDoc.Brief.FighterTopic.commands}`FighterTopic.commands`, {name Gamelib.DesignDoc.Brief.FighterTopic.ladder}`FighterTopic.ladder`
*
  * Run with a deck of cards
  * {name Gamelib.DesignDoc.Brief.MapTopic.deckRun}`MapTopic.deckRun`
  * None
*
  * Duel of two built decks
  * {name Gamelib.DesignDoc.Brief.DuelTopic.cards}`DuelTopic.cards`
  * {name Gamelib.DesignDoc.Brief.DuelTopic.answers}`DuelTopic.answers`, {name Gamelib.DesignDoc.Brief.DuelTopic.amounts}`DuelTopic.amounts`
*
  * Battle with cards, a distance and dice
  * {name Gamelib.DesignDoc.Brief.MapTopic.diceBattle}`MapTopic.diceBattle`
  * None
*
  * Battle of decks with a clock
  * {name Gamelib.DesignDoc.Brief.MapTopic.clockBattle}`MapTopic.clockBattle`
  * None
*
  * Tile puzzle with levels
  * {name Gamelib.DesignDoc.Brief.PuzzleTopic.tiles}`PuzzleTopic.tiles`
  * {name Gamelib.DesignDoc.Brief.PuzzleTopic.levels}`PuzzleTopic.levels`, {name Gamelib.DesignDoc.Brief.PuzzleTopic.growth}`PuzzleTopic.growth`, {name Gamelib.DesignDoc.Brief.PuzzleTopic.lives}`PuzzleTopic.lives`
*
  * Music game
  * {name Gamelib.DesignDoc.Brief.RhythmTopic.lanes}`RhythmTopic.lanes`
  * {name Gamelib.DesignDoc.Brief.RhythmTopic.cards}`RhythmTopic.cards`, {name Gamelib.DesignDoc.Brief.RhythmTopic.groups}`RhythmTopic.groups`
*
  * Balance of fights or upgrades, without a map
  * {name Gamelib.DesignDoc.Brief.MapTopic.balance}`MapTopic.balance`
  * None
*
  * Menus and screens
  * {name Gamelib.DesignDoc.Brief.InterfaceTopic.menus}`InterfaceTopic.menus`
  * {name Gamelib.DesignDoc.Brief.InterfaceTopic.battle}`InterfaceTopic.battle`, {name Gamelib.DesignDoc.Brief.InterfaceTopic.talk}`InterfaceTopic.talk`
*
  * Talking portrait
  * {name Gamelib.DesignDoc.Brief.PuppetTopic.portrait}`PuppetTopic.portrait`
  * None
*
  * Side-view figure with bones
  * {name Gamelib.DesignDoc.Brief.PuppetTopic.figure}`PuppetTopic.figure`
  * {name Gamelib.DesignDoc.Brief.PuppetTopic.fighter}`PuppetTopic.fighter`
:::

The check cannot tell whether a sample tests its topic. Read the samples during review.

# Check the rows of a brief
%%%
tag := "brief-rows"
%%%

The brief specifies a delay and a sound. Check the delay in milliseconds.
Keep the listening test open after the timing check passes.

Import `Gamelib.Tactic.Brief`, `Gamelib.Verification.Evaluation.Brief`.

```lean
open Gamelib.DesignDoc
namespace BriefExamples.Rows
def cueDelay := 80
def chime := "bell"
def rows : List (Brief Nat) :=
  [⟨1,"Cue delay",[``cueDelay],[.sample "100 ms limit" (cueDelay ≤ 100)]⟩,
   ⟨2,"Sound",[``chime,``cueDelay],[.sample "ID" (chime == "bell"),
     .review "Listen for the bell during speech"]⟩]
run_cmd guardBrief [1,2] rows
#guard Brief.unsampled rows == []
def previous : List (Brief.Baseline Nat) :=
  [⟨1,"Cue delay",["100 ms limit"]⟩, ⟨2,"Sound",[]⟩]
run_cmd guardBriefRevision previous rows
def expanded := rows ++ [⟨3,"Caption",[``chime],[.sample "Text present" (!chime.isEmpty)]⟩]
run_cmd guardBriefRevision previous expanded [1,2,3]
def corrected : List (Brief Nat) :=
  [⟨1,"Cue delay",[``cueDelay],[.sample "At most 100 ms" (cueDelay ≤ 100)]⟩] ++ expanded.tail
def edits : List (Brief.Correction Nat) :=
  [⟨1,"100 ms limit","At most 100 ms","Include the upper endpoint."⟩]
run_cmd guardBriefRevision previous corrected [1,2,3] edits
#guard Brief.outstanding rows == [(2,.review "Listen for the bell during speech")]
def questions := Brief.designReviews rows fun row index => s!"{row}-{index}"
#guard questions.map (·.key) == ["2-0"]
#guard (Lean.toJson rows).getArr?.toOption.any (·.size == 2)
end BriefExamples.Rows
```

Give {name Gamelib.DesignDoc.guardBrief}`guardBrief` the keys from the source in order.
Use each key once. Its printed form must not be blank.
Give each sample a distinct label within its row.
Use double backticks to link a declaration. A link checks the name only.
Use {name Gamelib.DesignDoc.Brief.outstanding}`Brief.outstanding` to list failed samples and other findings.
Use {name Gamelib.DesignDoc.Brief.unsampled}`Brief.unsampled` to find keys without a sample.
A failed sample still counts as a test.

Keep alternatives under `.option` and incompatible conditions under `.conflict`.
Use {name Lean.toJson}`Lean.toJson` to export the rows for review. Keep the Lean file to rerun the checks.
Set `requireSamplesOnly` to true if each finding must be a passing sample.

## Change a checked brief
%%%
tag := "brief-revision"
%%%

Save each {name Gamelib.DesignDoc.Brief.baseline}`Brief.baseline` after review. Keep that copy separate.
In this example, the previous sound row had no sample.
{name Gamelib.DesignDoc.guardBriefRevision}`guardBriefRevision` accepts the new sound check.
It rejects a missing delay check, a changed title or a repeated label in one row.
To add a caption row, also give the full new list of expected keys.
The old rows must stay in the same relative order. The new row can go anywhere in the list.
Keep the expected keys separate from the rows so a missing row fails the check.
To change a sample label, give a list of {name Gamelib.DesignDoc.Brief.Correction}`Brief.Correction` after the keys.
Each entry has the key, both labels and the reason. Each old label needs a separate replacement.
The check rejects a blank reason. It cannot verify the reason.
Compare the Lean expressions separately. Two tests can have the same label and different limits.

## Ask an evaluator about a brief
%%%
tag := "brief-questions"
%%%

{name Gamelib.DesignDoc.Brief.designReviews}`Brief.designReviews` makes one question for each review.
{name Gamelib.DesignDoc.Brief.limitQuestions}`Brief.limitQuestions` asks whether an assumed, an advised or a fitted limit fits its aim. It sends a few lines in place of the brief.
{name Gamelib.DesignDoc.Brief.opinions}`Brief.opinions` turns the answers into opinions for the brief.
It refuses an evaluator that accepted a decoy. Call it once and store the result.
{name Gamelib.DesignDoc.Brief.hear}`Brief.hear` adds the stored opinions to the aims.
Use the row key and the review index to make a unique key. Each row starts at index zero.
A prediction leaves the original review open.

# Find missing topics in a brief
%%%
tag := "brief-topics"
%%%

Before you write the rows, list the topics you need to cover.
Use {name Gamelib.DesignDoc.guardBriefTopics}`guardBriefTopics` to compare
that list with the rows. Give the row keys of each topic.

Import `Gamelib.Tactic.Brief.Topic`.

```lean
namespace BriefExamples.Coverage
open Gamelib.DesignDoc
def ready (charges : Nat) : Bool := charges > 0
def rows : List (Brief Nat) := [
  ⟨1,"Use a charge",[``ready],[.sample "last charge" (ready 1)]⟩,
  ⟨2,"Empty signal",[``ready],[.review "Listen for the warning"]⟩]
run_cmd guardBrief [1,2] rows
def topics : List Brief.Topic := [⟨"combat",[]⟩,⟨"sound",[]⟩,⟨"recovery",[]⟩]
/--
error: topic 'sound' has no sample
topic 'recovery' has no row
-/
#guard_msgs in
run_cmd guardBriefTopics rows topics [("combat",[1,2]),("sound",[2])]

def revised := rows.take 1 ++ [
  ⟨2,"Empty signal",[``ready],[.sample "empty" (!ready 0),.review "Listen for the warning"]⟩,
  ⟨3,"Recharge",[``ready],[.sample "one more charge" (ready (0 + 1))]⟩]
run_cmd guardBrief [1,2,3] revised
#guard Brief.unsampled revised == []
run_cmd guardBriefTopics revised topics [("combat",[1,2]),("sound",[2]),("recovery",[3])]
end BriefExamples.Coverage
```

One error lists all problems in the order of the topic list. A topic needs a row and one sample.
A failed sample counts as a sample. The check cannot tell whether a sample tests the rule you intended.

The revised brief adds a sample to row 2 and a row for recovery.
Use {name Gamelib.DesignDoc.Brief.unsampled}`Brief.unsampled` if each row must have a sample.
Run {name Gamelib.DesignDoc.guardBrief}`guardBrief` to check the sample results.
The empty gauge check leaves the sound review open.
To demand a map or another part of the design for a topic, see {ref "brief-kind"}[Choose the topics for your kind of game].

# Find gaps in the flow of play
%%%
tag := "brief-flow"
%%%

Write what most players do, in order. Give each {name Gamelib.DesignDoc.Flow.Beat}`Beat` a time, a role, a strain
from zero to ten, a reward, a piece of story and a list of pictures and sounds.
{name Gamelib.DesignDoc.Flow.issues}`Flow.issues` finds what is missing.

Import `Gamelib.Tactic.Brief.Flow`.

```lean
namespace BriefExamples.Play
open Gamelib.DesignDoc

def flow : Flow := {beats := [
  {name := "Meadow", seconds := 30, role := .teach, skill := "climb", strain := 1, art := ["grass"]},
  {name := "Cliff", seconds := 45, role := .test, skill := "climb", strain := 6, art := ["cliff"]}]}
#guard flow.issues == [.steep "Cliff" 1 6,.unrewarded "Cliff" 75,.noStory]

def aims (gaps : List String) : List (Brief.Aim Nat) := [⟨1,"Feels the height.",[],gaps⟩]
run_cmd guardBriefFlow (aims flow.gaps) 1 flow
/--
error: row '1' hides a gap: The strain jumps from 1 to 6 at 'Cliff'.
row '1' hides a gap: The player gets no reward for 75 seconds up to 'Cliff'.
row '1' hides a gap: No beat tells the player about the world.
-/
#guard_msgs in run_cmd guardBriefFlow (aims []) 1 flow
end BriefExamples.Play
```

{name Gamelib.DesignDoc.guardBriefFlow}`guardBriefFlow` accepts a flow with issues only if the aim of its row
lists them. Change the limits `quiet`, `push` and `rise` for your game. The times and the strain are
estimates until a person plays. The check cannot tell whether a reward is worth its effort.

# Compare the flow with a simulation
%%%
tag := "brief-measure"
%%%

Measure each part of a course. {name Gamelib.DesignDoc.Flow.clashes}`Flow.clashes` finds times that nobody can reach
and an easy beat that causes more trouble than a hard one.

Import `Gamelib.Tactic.Brief.Measure`.

```lean
namespace BriefExamples.Measure
open Gamelib Blockout Gamelib.DesignDoc

def ground (name : String) (x0 x1 : Float) : Solid :=
  .slab name x0 x1 (-3) 3
def course : Trail :=
  { level := { solids := #[ground "west" (-4) 30,ground "east" 33 50] }, start := {}
    marks := [⟨24,0,0⟩], near := 1, finish := ⟨⟨45,0,1⟩,⟨4,6,3⟩⟩ }
def measures : List Flow.Measure :=
  -- Each player has 30 seconds. This is more than twice the time of each beat.
  [(course.between 0 1).measure "Meadow" {} [50,90] 30,(course.between 1 2).measure "Gap" {} [50,90] 30]

def flow (seconds : Nat) : Flow := { beats := [
  {name := "Meadow", seconds, role := .teach, skill := "run", strain := 1},
  {name := "Gap", seconds := 10, role := .test, skill := "run", strain := 3}] }
#guard (flow 8).clashes measures == []
#guard (flow 2).clashes measures == [.short "Meadow"]
end BriefExamples.Measure
```

{name Gamelib.Blockout.Trail.between}`Trail.between` counts the start as zero, then the marks and the finish. Give
the measures to {name Gamelib.DesignDoc.guardBriefFlow}`guardBriefFlow` too. Computer players do not read, explore or
learn. A flow without a clash still needs a test with people.

# State the aim behind each row
%%%
tag := "brief-aims"
%%%

A sample shows that the design meets a limit. It does not show why the limit is right or what the player gains.
Add a {name Gamelib.DesignDoc.Brief.Aim}`Brief.Aim` to each row. Give each sample a
{name Gamelib.DesignDoc.Brief.Basis}`Brief.Basis`, and give each review a list of play tests.

Import `Gamelib.Tactic.Brief.Aims`.

```lean
namespace BriefExamples.Aims
open Gamelib.DesignDoc

def climb : Nat := 20
def cliff : Nat := 24
def rows : List (Brief Nat) := [⟨1,"Cliff",[``cliff],[
  .sample "One climb is too short" (climb < cliff), .review "Watch a new player at the cliff."]⟩]
def version : String := Brief.version (climb,cliff)
def aims (results : List Brief.Play) : List (Brief.Aim Nat) := [⟨1,"The player learns to rest.",[
  .limit "One climb is too short" (.derived [``climb,``cliff] "The cliff is higher than one climb."),
  .play "Watch a new player at the cliff." results],[]⟩]

/-- error: row '1' is not confirmed -/
#guard_msgs in run_cmd guardBriefAims rows (aims []) version
run_cmd guardBriefAims rows (aims []) version (admitted := [1])

def test : Brief.Play := ⟨version,"2026-12-23","tester 1",true,"The player rested on the ledge."⟩
run_cmd guardBriefAims rows (aims [test]) version
#guard Brief.unconfirmed rows (aims [{ test with version := "old" }]) version ==
  [(1,[.outdated "Watch a new player at the cliff."])]

-- An AI evaluator found the limit good. The row is still not confirmed.
def answer : Brief.Opinion := ⟨"evaluator 1","2026-12-24","text 1","fits","The player sees why to rest."⟩
def heard : List (Brief.Aim Nat) := (aims []).map fun a =>
  { a with evidence := a.evidence ++ [Brief.Evidence.opinion "One climb is too short" [answer]] }
run_cmd guardBriefAims rows heard version (admitted := [1])
run_cmd do
  let now := Brief.standing (← Lean.getEnv) rows heard version [(1,"One climb is too short","text 1")]
  unless now.all fun s => s.calculated == ["One climb is too short"] && s.opinions.length == 1 &&
    s.played == [] && s.unsupported == ["Watch a new player at the cliff."] do throwError "wrong kinds"
end BriefExamples.Aims
```

Admit each row that nobody has confirmed. The check fails if the list hides a row. Mark a limit as `fitted` if you
set it after you saw the result, and as {name Gamelib.DesignDoc.Brief.Basis.unrecorded}`Basis.unrecorded` if
nobody knows. {name Gamelib.DesignDoc.Brief.version}`Brief.version` changes with the design, so
old play tests become outdated. The check cannot tell whether an aim is good or a reason is true.

Store the answers of AI evaluators as {name Gamelib.DesignDoc.Brief.Opinion}`Brief.Opinion`. They confirm nothing.
{name Gamelib.DesignDoc.Brief.standing}`Brief.standing` lists proofs, passed samples, play tests and opinions
separately. An opinion about an older text goes into `outdated`. If you change a limit because of an opinion, give it
the basis `advised`.

# Reject samples that test nothing
%%%
tag := "brief-samples"
%%%

A sample such as `gap == gap` passes whatever the design says. {name Gamelib.DesignDoc.guardBriefSamples}`guardBriefSamples`
changes the design in many small ways and runs each sample again. It reports a sample that never fails.
A change makes a number larger or zero, removes a list entry, turns a truth value around, repeats a text or a
constant, or replaces a list entry by a copy of the entry before it. If a sample fails only because a changed list is too short for a read such as `a[i]!`, the check reports it as
not decided.

A large design can have several files in one folder, such as `Game.Rules` and `Game.Levels`. A brief in one of them also tests
the definitions of the others that it imports.

Two files also make a design with many trial games much faster. Lean interprets the functions of the file that it checks.
It runs the functions of imported files as compiled code if the library in your `lakefile.toml` has the line
`precompileModules = true`. Put the rules, the players and the function that plays one game into the first file.
Put the results and the brief into the second one. Compiled code computes each definition without arguments as soon as
another file imports it. So keep a definition that plays many games out of the files that others import.

Import `Gamelib.Tactic.Brief.Probe`.

```lean
namespace BriefExamples.Probe
open Gamelib.DesignDoc

def jump : Nat := 4
def gap : Nat := 3
def doors : List String := ["hall","cellar"]
def good : List (Brief Nat) := [⟨1,"Gap",[``gap],[
  .sample "A jump crosses the gap" (gap < jump),
  .sample "The cellar has a door" (doors.contains "cellar")]⟩]
run_cmd guardBriefSamples good ``good

def empty : List (Brief Nat) := [⟨1,"Gap",[``gap],[.sample "The gap is right" (gap == gap)]⟩]
/-- error: sample 'The gap is right' passed after 2 changes of the design -/
#guard_msgs in run_cmd guardBriefSamples empty ``empty
end BriefExamples.Probe
```

1. Write all samples in the definition of the brief.
2. List definitions with settings of the test, such as the number of runs, in `tools`. A test with zero runs fails for no
   useful reason.
3. If a sample needs a special change, such as a lock that disappears, or if it plays many games, write a faulty version of
   one definition. Name both in `swaps`, for example ("The cellar…",\`\`doors,\`\`oneDoor). The check runs the same sample with the faulty version, and it must fail.
   A label can be short if it ends with `…`.
4. If `swaps` is too slow, write the statement about a broken version in `broken`. The check fails if the broken version passes too.
   It cannot compare your statement with the sample, so copy the statement with care.
5. If nothing can break a sample, remove it. Name it in `fixed` only for a good reason.

A sample that fails once can still be weak. The check does not judge whether a limit is the right one.

# Answer the questions of the people who build the game
%%%
tag := "brief-whole"
%%%

A brief can pass all checks above and still leave a programmer with guesses: Where is the camera? Is `late` a number of ticks or of
seconds? What does the key F do? Four checks find such holes.

* {name Gamelib.DesignDoc.guardBriefWhole}`guardBriefWhole` asks for an answer to each question of a list. Join
  {name Gamelib.DesignDoc.Brief.Question.every}`Question.every` with {name Gamelib.DesignDoc.Brief.Question.screen}`Question.screen`,
  {name Gamelib.DesignDoc.Brief.Question.network}`Question.network` or {name Gamelib.DesignDoc.Brief.Question.table}`Question.table`, and add your own questions.
* {name Gamelib.DesignDoc.guardBriefWires}`guardBriefWires` compares a list of the design with a type of the rules: controls with moves, a screen with
  what the player sees, sounds with events. It finds a key without a rule and a rule that no key reaches.
* {name Gamelib.DesignDoc.guardBriefUnits}`guardBriefUnits` asks for a unit and a meaning of each number in the structures that you name.
* {name Gamelib.DesignDoc.guardBriefBorrowed}`guardBriefBorrowed` lists the modules of gamelib that give rules to the design, and asks for a sentence about each one.
  A reader who builds the game in another program does not have these modules.

Import `Gamelib.Simulation.Condition`, `Gamelib.Tactic.Brief.Whole`.

```lean
namespace BriefExamples.Whole
open Gamelib Gamelib.DesignDoc

structure Rules where
  walk : Nat := 80
  late : Nat := 2
structure Move where
  go : Option (Int × Int)
  hit : Bool
def soot : Condition := {name := "soot",ticks := 10,speed := 50}
def speed (r : Rules) : Nat := Condition.over (Condition.add [] soot ()) (·.speed) r.walk
def camera : String := "Behind the body, 2.2 m away and 1.7 m high. It slides nearer at a wall."
def rows : List (Brief Nat) := [
  ⟨1,"Walk",[``speed],[.sample "Soot halves the speed" (speed {} == 40)]⟩,
  ⟨2,"Camera",[``camera],[.review "Look around a corner. The wall must not hide the body."]⟩]

def questions : List Brief.Question := [⟨"Camera","Where is the camera, and what does it do at a wall?"⟩]
run_cmd guardBriefWhole rows questions [("Camera",.rows [2])]
/-- error: question 'Camera' has no answer. Where is the camera, and what does it do at a wall? -/
#guard_msgs in run_cmd guardBriefWhole rows questions []

run_cmd
  guardBriefWires "keys" ["stick","F","escape"] ``Move [("stick",[`go]),("F",[`hit])]
    (loose := [("escape","It opens the menu.")])
  guardBriefUnits [``Rules] [⟨``Rules.walk,"cm in a tick","speed of a body"⟩,
    ⟨``Rules.late,"ticks of 0.2 s","time from the view to the answer of a computer player"⟩]
  guardBriefBorrowed [``speed] [(`Gamelib.Simulation.Condition,
    "A percent of the speed rounds down. The same condition starts again and does not add up.")]
end BriefExamples.Whole
```

If a decision is still open, answer with `.undecided` and name the question in `admitted`. The brief then shows the hole to each reader.
The checks compare names and count entries. They cannot tell whether a row answers its question or whether a unit is right, so let somebody who did not write the
brief build a small part of the game from it. This test found more holes than all checks before it.

# Look for common design mistakes
%%%
tag := "brief-hooks"
%%%

This check is optional. Name a few reasons to go on playing your game. Each kind of reason has a common mistake, and a trial can measure most of these mistakes.

Code cannot tell whether a game is fun. You decide what counts as a mistake: a game can break one of these rules on purpose. Then leave out that reason or the whole check.

Import `Gamelib.Tactic.Brief.Hooks`, `Gamelib.Verification.Balance.Choice`.

```lean
namespace BriefExamples.Hooks
open Gamelib Gamelib.DesignDoc

/-- Mean coins of a new, a usual and an expert player on each road. -/
def roads : List Lab.Way := [⟨"wall",[30,34,35]⟩,⟨"roofs",[12,33,61]⟩]
#guard Lab.unused roads == [] && Lab.obvious? roads == none
/-- With this prize, nobody takes the wall. -/
def draft : List Lab.Way := [⟨"wall",[30,34,35]⟩,⟨"roofs",[31,70,120]⟩]
#guard Lab.unused draft == ["wall"] && Lab.obvious? draft == some "roofs"

def rows : List (Brief Nat) := [⟨1,"Two roads",[``roads],[
  .sample "Each road is the best one for somebody" (Lab.unused roads == []),
  .review "Ask after the run: why did you take this road?"]⟩]
run_cmd guardBriefHooks rows [(.risk,["Each road is…"],[1])]
end BriefExamples.Hooks
```

1. Choose two to five hooks from {name Gamelib.DesignDoc.Brief.Hook.known}`Brief.Hook.known`, or write your own {name Gamelib.DesignDoc.Brief.Hook}`Brief.Hook`. Do not take one that you must force on the game.
2. Read the `trap` of each hook. It asks for the usual mistake.
3. Measure the mistake with the trials of your design. The table below names a function for most of them.
4. If you find the mistake, repair the game, or write why you want it.
5. Name the row in which people judge the fun. Only a play test can show it.

:::table +header
*
  * Question
  * Function
*
  * Is an option always or never the best one?
  * {name Gamelib.Lab.obvious?}`Lab.obvious?`, {name Gamelib.Lab.unused}`Lab.unused`, {name Gamelib.Lab.dullOffers}`Lab.dullOffers`
*
  * Is there a moment to stop, or does everybody go to the end?
  * {name Gamelib.Lab.Pot.issues}`Lab.Pot.issues`
*
  * Does it pay to fail on purpose?
  * {name Gamelib.Lab.feigned}`Lab.feigned`
*
  * Is the end the hardest part?
  * {name Gamelib.Lab.endsHighest}`Lab.endsHighest` for trials, {name Gamelib.DesignDoc.Flow.climax}`Flow.climax` for the plan
*
  * How near to the goal do players lose, and how long is the way back?
  * {name Gamelib.Lab.Defeat.close}`Lab.Defeat.close`, {name Gamelib.Lab.Defeat.slowest}`Lab.Defeat.slowest`
*
  * Is the game decided too early, or is nothing left to wish for?
  * {name Gamelib.Lab.undecided}`Lab.undecided`, {name Gamelib.Lab.wishless}`Lab.wishless`
*
  * Do both uses of one supply matter?
  * {name Gamelib.Lab.neglected}`Lab.neglected`
*
  * Does each thing act on others?
  * {name Gamelib.Lab.loners}`Lab.loners`
:::

{name Gamelib.DesignDoc.guardBriefHooks}`guardBriefHooks` compares names only. It cannot see whether a sample measures the mistake. If a mistake stays, write it with its numbers into the `gaps` of the aim. Do not build tricks against the player, such as a false near miss or chance for real money.

# Run only the rows that you change
%%%
tag := "brief-draft"
%%%

A brief with many trial games can need minutes. {name Gamelib.DesignDoc.Brief.draft}`Brief.draft` runs the samples of a few rows and shows the time of each one.
A failed sample also shows the values that it compared.

Import `Gamelib.Tactic.Brief.Draft`.

```lean
namespace BriefExamples.Draft
open Gamelib.DesignDoc

def wins : List Nat := [48,75]
def rows : List (Brief Nat) := [
  ⟨1,"Two maps",[``wins],[.sample "There are two maps" (wins.length == 2)]⟩,
  ⟨2,"Fair maps",[``wins],[.sample "The best map gives at most 60 wins" (wins.foldl max 0 ≤ 60)]⟩]
#guard_msgs (drop all) in run_cmd Brief.draft ``rows ["2"]
end BriefExamples.Draft
```

The message of the last line is "row 2, FAILED in 0.0 s: The best map gives at most 60 wins", and below it "75 ≤ 60 is false".

1. Write the command below the definition of the brief and above the guards. Write `#exit` in the next line, so that Lean stops there.
2. Give the keys of the rows as texts. An empty list runs all rows and shows which samples are slow.
3. Remove both lines at the end. The command always gives a warning, so a build with `warningAsError` reminds you.

A row that you do not run can fail because of your change. Run the whole brief before you save it.

# Keep a brief with many trials fast
%%%
tag := "brief-fast"
%%%

Several rows often need the same trial games. Play them once and share the result.

Import `Gamelib.Verification.Balance.Lab`.

```lean
namespace BriefExamples.Fast
open Gamelib Lab

/-- The result of 2000 throws. Nothing runs before somebody reads it. -/
def throws : Thunk Trial := .mk fun _ => trial 2000 fun dice => (dice.chance 70).1
#guard 65/100 < throws.get.rate && throws.get.rate < 75/100
#guard throws.get.wins.size == 2000
end BriefExamples.Fast
```

1. Put the rules, the players and the shared results into `Game.lean`, and the rows into `Brief.lean`. Lean runs an imported file as compiled code if the library has `precompileModules = true`.
2. Write each shared result as a `Thunk`, as in the example. A plain constant runs at each load of the file, also for a reader who needs only one number.
3. Read the `Thunk` with `.get` before you start tasks of your own that need it. Tasks that wait for each other's result can stop for ever.
4. Give slow samples a faulty design in `swaps` or a broken version in `broken`, so that {name Gamelib.DesignDoc.guardBriefSamples}`guardBriefSamples` plays them once more and not 48 times.
5. Run the guards in one command with {name Gamelib.DesignDoc.Brief.together}`Brief.together`. Then the rows are evaluated once, and you see all failures at the same time.

If you meet one of these messages, look here first:

* `undefined symbol` when a design loads: the main file of your library does not import a module that the design uses.
* `unknown identifier 'guardBriefSamples'`: import `Gamelib.Tactic.Brief.Probe`. The guards for the whole brief are in `Gamelib.Tactic.Brief.Whole`, and the draft command is in `Gamelib.Tactic.Brief.Draft`.
* `List (String × Prop)` in a long `broken` list: write each entry with {name Gamelib.DesignDoc.Brief.fails}`Brief.fails`.
* `unexpected identifier; expected '}'`: a new line inside `{a := 1, b := 2}` must start in the column of the first field.

# Record what each source says
%%%
tag := "brief-sources"
%%%

A brief can follow several sources, such as a cue sheet and a sketch. Record what each one says, and which rows use it.

Import `Gamelib.Tactic.Brief.Trace`.

```lean
namespace BriefExamples.Sources
open Gamelib.DesignDoc
def delay := 80
def display := "Bell"
def rows : List (Brief Nat) :=
  [⟨1,"Cue",[``display],[.sample "timing" (delay ≤ 100)]⟩]
#guard (Brief.auditCitations rows [20,35,42] [(1,[20,42])]).toOption == some [35]
def sources := [(20,"Cue sheet"), (35,"Sketch"), (42,"Audio brief")]
def notes : List (Nat × List (Brief.Note Nat)) := [(1,[
  .reported 20 "Opening" "Start at 80 ms",
  .reported 42 "Bell" "Start at 90 ms",
  .dispute 20 42 "Start time" (some "Use the cue sheet for this test"),
  .assumed "One clock drives both cues", .unknown "Which clock does the mixer use?"])]
#guard (Brief.auditNotes rows sources notes).toOption == some [35]
#guard Brief.rowsCitingOnly notes (fun id _ => id == 20) == []
#guard Brief.rowsCitingOnly notes (fun id _ => [20,42].contains id) == [1]
#guard Brief.rowsByLocation notes [(20,"Opening"), (20,"Ending"), (42,"Bell")] ==
  [((20,"Opening"),[1]), ((20,"Ending"),[]), ((42,"Bell"),[1])]
#guard Brief.rowsByReportGroup notes (fun id loc => some (id,loc))
  [[(20,"Opening"),(42,"Bell")],[(20,"Ending"),(42,"Bell")]] == [[1],[]]
#guard Brief.missingReports notes [(1,20,"Opening"), (1,20,"Ending")] == [(1,20,"Ending")]
#guard Brief.unexpectedReports notes 20 [(1,"Opening")] == []
#guard Brief.unexpectedReports notes 20 [(1,"Ending")] == [(1,"Opening")]
def ending := ((20,"Ending"),(42,"Bell"))
def fade := ((20,"Opening"),(42,"Fade"))
#guard Brief.missingCitationPairs notes [ending,fade] == [(none,ending),(some 1,fade)]
run_cmd guardBriefNotes rows (sources.filter fun s => s.1 != 35) notes
#guard Brief.openNotes notes == [(1,.unknown "Which clock does the mixer use?")]
def inconsistent : List (Brief.Note Nat) := [
  .reported 20 "Opening" "Start at 80 ms", .reported 20 "Opening" "Start at 90 ms",
  .disputeWithin 20 "Start time" none]
#guard (Brief.auditNotes rows sources [(1,inconsistent)]).toOption == some [35,42]
#guard Brief.conflictKeys rows notes == []
#guard Brief.conflictKeys rows [(1,inconsistent)] == [1]
run_cmd do
  let scopes := [`BriefExamples.Sources]
  let .ok saved := Brief.snapshot (← Lean.getEnv) scopes ``rows |
    throwError "Cannot capture the cue checks"
  unless saved.any (·.key == "BriefExamples.Sources.delay") do
    throwError "Missing delay"
end BriefExamples.Sources
```

Give {name Gamelib.DesignDoc.Brief.auditCitations}`Brief.auditCitations` an independent list of source IDs.
The cue cites sections 20 and 42. Section 35 still needs review.
The check reports an unknown ID or a missing citation list. It cannot verify the meaning of the text.

Use {name Gamelib.DesignDoc.Brief.Note}`Brief.Note` to record what each source says.
Here, the sources disagree. The test uses the cue sheet.
{name Gamelib.DesignDoc.Brief.auditNotes}`Brief.auditNotes` requires a statement from each disputed source in that row.
A local decision, assumption or question cannot replace a source statement.

Use {name Gamelib.DesignDoc.Brief.Note.disputeWithin}`disputeWithin` when both statements come from one source.
Keep the two statements in the same row. The check rejects a repeated statement with a new locator.

Use {name Gamelib.DesignDoc.guardBriefNotes}`guardBriefNotes` when every source must have a citation.
The example limits the catalog to the two sources for the cue.
With the full catalog, Lean reports the unused source 35. Note indices start at zero.

Use {name Gamelib.DesignDoc.Brief.openNotes}`Brief.openNotes` to list open questions and disputes that have no decision.
Use {name Gamelib.DesignDoc.Brief.conflictKeys}`Brief.conflictKeys` to count affected rows.
The cue has a decision in the first example. The question about the clock stays open.
The second example has two start times and no decision, so row 1 needs review.
A separate conflict finding keeps the row in the result even after a local decision.

## Find the rows that use a section
%%%
tag := "brief-citations"
%%%

These queries read the notes of the example above.

Use {name Gamelib.DesignDoc.Brief.rowsCitingOnly}`Brief.rowsCitingOnly` to find rows
that rely on one source or a group of locations. The cue row cites two sources.
The first filter rejects it. The second accepts both sources. The assumption
and the question do not affect either result.

Use {name Gamelib.DesignDoc.Brief.rowsByLocation}`Brief.rowsByLocation` to check individual sections.
Row 1 cites the opening of the cue sheet. The empty list for the ending shows that
no row reports a statement from that section. Source IDs and section names must match exactly.

Use {name Gamelib.DesignDoc.Brief.rowsByReportGroup}`Brief.rowsByReportGroup` to find rows that cite several sections together.
The example uses the source ID and section name as the key. Row 1 cites both the opening and the bell.
No row cites both the ending and the bell. Check the sample separately to see which cues it compares.

Use {name Gamelib.DesignDoc.Brief.missingReports}`Brief.missingReports` to check each required row.
The example returns the missing citation for row 1. A citation in another row cannot satisfy it.
You can change the wording of a statement without changing this result.

Use {name Gamelib.DesignDoc.Brief.unexpectedReports}`Brief.unexpectedReports` to find extra citations from one source.
If the cue sheet permits only the ending in row 1, the check returns the opening.
It ignores the bell because that citation uses source 42.

Use {name Gamelib.DesignDoc.Brief.missingCitationPairs}`Brief.missingCitationPairs` when one citation requires another.
Each row that cites the opening must cite the fade too. The key is `some 1` because row 1 omits the fade.
The key is `none` when no row cites the first location, as for the ending.
Skip the results without a key if the first location can be absent.

## Find changed checks in a brief
%%%
tag := "brief-snapshot"
%%%

Keep a record of the brief definition and local helpers. Include the display label
even when the check uses only the delay.

Pass a quoted definition name to {name Gamelib.DesignDoc.Brief.snapshot}`Brief.snapshot`.
Give the definition an explicit type of `List (Brief K)` and no parameters.
Lean reads the links from that definition.
Save the result with {name Lean.toJson}`Lean.toJson`. Compare it after each edit.
Use the same namespaces and Lean version. A changed hash tells you where to review the code.
It cannot tell you which inputs changed. The snapshot excludes helpers outside the selected namespaces.
