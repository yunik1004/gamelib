import VersoManual
import Gamelib.Simulation.BoardBattle.Classes
import Gamelib.Simulation.Knockout
import Gamelib.Simulation.RoundEconomy
import Gamelib.Simulation.Siege.Site
import Gamelib.Simulation.Workshop.Audit
import Gamelib.Space.AreaMap.Crew
import Gamelib.Space.AreaMap.Hint
import Gamelib.Space.Blockout.Scout
import Gamelib.Space.AreaMap.Roam
import Gamelib.Space.AreaMap.Vital
import Gamelib.Space.Blockout.Brawl
import Gamelib.Space.Blockout.Crew.Bound
import Gamelib.Space.Blockout.Crew.Compare
import Gamelib.Space.Blockout.Crew.Timing
import Gamelib.Space.Blockout.Limits
import Gamelib.Space.Blockout.Plan
import Gamelib.Space.Blockout.Rig.Explore
import Gamelib.Space.Blockout.Rig.Power
import Gamelib.Space.Blockout.Rumble.Contest
import Gamelib.Space.Blockout.Skirmish
import Gamelib.Space.Blockout.Workplace
import Gamelib.Tactic.Brief.Maps
import Gamelib.Tactic.Brief.Probe
import Gamelib.Verification.Balance.Field
import Gamelib.Verification.Balance.Roster

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Levels and maps" =>
%%%
tag := "maps"
%%%

Build maps from rooms, solids and land in meters. Then test them. Complete briefs show the full process:

* [Bolster Bash](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Maps/BolsterBash.lean) has five arenas for eight players who throw each other out, a team round and a match with points.
* [Cloud Isles](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Maps/CloudIsles.lean) has a world map and five side-view courses with clouds, enemies, a spring, water, a ferry and a lift.
* [The Night Conservatory](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Maps/NightConservatory.lean) has 23 rooms on one plan, health, a chase, hiding places and three endings.
* [The Cold Kiln](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Maps/ColdKiln.lean) has eight rooms, twelve clues, lies, hints and three endings.
* [Echo Locks](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Maps/EchoLocks.lean) has three puzzle rooms with portals, a crate and a check of every placement.
* [Lantern Raft](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Maps/LanternRaft.lean) has five kitchens for one to four cooks with orders, stars, a belt and a moving gate.
* [Night Shelf](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Maps/NightShelf.lean) has five side-view levels in which two to four toys need each other.
* [Drowned Clock](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Maps/DrownedClock.lean) has five rooms for two divers with different powers and a flood.
* [Paper Gallery](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Maps/PaperGallery.lean) has three rooms in meters with a hunter and a closet.
* [Salt Quay](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Maps/SaltQuay.lean) has a harbor for two teams with guns, eight plans, smokes, a searched defense and money.
* [Timber Rush](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Maps/Timber.lean) has turning logs, seesaws and loose logs with real sizes and weights.
* [Timber Cup](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Maps/Timber.lean) has rising slime, false doors, a ball round, a
  team round and a raft whose plates disappear.
* [Bell Diver](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Maps/BellDiver.lean) has eight rooms with waves of enemies, 28 upgrades and a shop between repeated runs.
* [Ember Ridge](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Maps/EmberRidge.lean) needs a thrown shell, an animal and a flight.
* [Sleeper Mill](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Maps/SleeperMill.lean) has five puzzle rooms for a soft body with two hands.
* [Slope Hollow](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Maps/SlopeHollow.lean) is a side-view course with round hills, stomps and an icy slide.
* [Windrest Isle](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Maps/WindrestIsle.lean) has smooth hills, a village, three bells, a storm, a cliff and a floating shrine.

# Plan rooms and find a dead end
%%%
tag := "maps-rooms"
%%%

Give each room a corner and a size in meters. Place each door in a wall that two rooms share.
{name Gamelib.Plan.links}`Plan.links` gives the links of the area map, and
{name Gamelib.Plan.solids}`Plan.solids` gives the walls and the shut doors. Write conditions only for the locked doors.

Import `Gamelib.Space.Blockout.Plan`.

```lean
namespace MapExamples.Rooms
open Gamelib

inductive Room where | hall | study | attic | exit
  deriving DecidableEq, Repr, Hashable
open Room

def plan (into : Option Room) : Plan Room String := {
  rooms := [⟨hall,⟨0,6,0⟩,⟨8,6,3⟩⟩,⟨study,⟨8,6,0⟩,⟨8,6,3⟩⟩,⟨attic,⟨0,0,0⟩,⟨8,6,3⟩⟩,⟨exit,⟨8,0,0⟩,⟨8,6,3⟩⟩]
  doors := [{at_ := ⟨8,9,0⟩, width := 2},{at_ := ⟨4,6,0⟩, width := 2, into},
    {at_ := ⟨12,6,0⟩, width := 2, needs := ["key"]}] }
#guard (plan none).issues == []

def house (into : Option Room) : AreaMap Room String := {
  places := [hall,study,attic,exit], doors := (plan into).links, finds := [⟨study,"key",[],[]⟩] }
def won (s : AreaMap.Spot Room String) : Bool := s.place == exit

def safe := house none
#guard safe.issues == []
#guard safe.walkthrough hall won 9 == .found [.go study,.take "key",.go exit]
def trap (m : AreaMap Room String) : Option (List (AreaMap.Act Room String)) :=
  match m.softlock hall won 9 with
  | .safe _ => none
  | .trapped path => some path
  | _ => some []
#guard trap safe == none

def draft := house (some attic)
#guard trap draft == some [.go attic]

/-- Walk from the hall on the floors between the walls. -/
def walk (held : List String) : List Room :=
  (plan none).reached {solids := ((plan none).solids held).toArray} hall
#guard walk [] == [hall,study,attic] && walk ["key"] == [hall,study,attic,exit]
end MapExamples.Rooms
```

In the draft, the attic door opens only inward. {name Gamelib.AreaMap.softlock}`AreaMap.softlock`
returns the moves that lead to the trap. A `safe` result covers every sequence of moves in this model.
The helper gives an empty list if the limit is too small.
Facts are permanent. {name Gamelib.Plan.reached}`Plan.reached` walks on the real floors, so it also finds an opening
that is too narrow.

The search visits each set of facts, so ten more things to collect make it a thousand times longer. If the player can walk back
through each door, use {name Gamelib.AreaMap.reaches?}`AreaMap.reaches?` and {name Gamelib.AreaMap.alwaysReaches?}`AreaMap.alwaysReaches?`.
They take free things at once, and a proof shows that they agree with the full search. The answer `none` means that the map does not fit.

Import `Gamelib.Space.AreaMap.Roam`.

```lean
namespace MapExamples.Clues
open Gamelib AreaMap

/-- Thirty clues lie in two rooms. The ash is gone in the morning. A letter can replace it. -/
def search (letter : Bool) : AreaMap Nat String where
  places := [0,1]
  doors := both 0 1
  finds := (List.range 30).map (fun n => ⟨n % 2,s!"clue {n}",[],[]⟩) ++
    [⟨1,"ash",[],["morning"]⟩,⟨0,"morning",["clue 1"],[]⟩,⟨0,"proof",["ash","morning"],[]⟩] ++
    if letter then [⟨0,"proof",["morning","clue 2"],[]⟩] else []
def proof : Goal Nat String := {facts := [["proof"]]}

#guard (search false).reaches? 0 proof == some true
-- The player can sleep before the ash is found. Then the case is lost.
#guard (search false).alwaysReaches? 0 proof == some false
#guard (search true).alwaysReaches? 0 proof == some true
end MapExamples.Clues
```

# Give hints and check what the player sees
%%%
tag := "maps-hints"
%%%

{name Gamelib.AreaMap.hint?}`AreaMap.hint?` helps a player who is stuck. {name Gamelib.AreaMap.hint_sound}`AreaMap.hint_sound` proves that the step is open and that the goal stays in reach.

Import `Gamelib.Space.AreaMap.Hint`.

```lean
namespace MapExamples.Shed
open Gamelib AreaMap

def shed : AreaMap Nat String where
  places := [0,1]
  doors := both 0 1 ["key"]
  finds := [⟨0,"stone",[],[]⟩,⟨0,"key",[],[]⟩,⟨1,"seeds",[],[]⟩]
def seeds : Goal Nat String := {facts := [["seeds"]]}

-- The hint names the key and not the stone.
#guard (shed.hint? ⟨0,[]⟩ seeds).map (·.fact) == some (some "key")
#guard (shed.hint? ⟨0,["key"]⟩ seeds).map (·.path) == some [.go 1,.take "seeds"]
#guard shed.unguided 0 seeds == some []
#guard (shed.losing ["key"]).reaches? 0 seeds == some false
end MapExamples.Shed
```

{name Gamelib.Plan.paces}`Plan.paces` measures the ways on foot between rooms. {name Gamelib.Plan.views}`Plan.views` finds rooms that see each other.
{name Gamelib.Blockout.clueFaults}`Blockout.clueFaults` finds things that are hidden, out of reach or too small on the screen.

Import `Gamelib.Space.Blockout.Scout`.

```lean
namespace MapExamples.Scout
open Gamelib Blockout

/-- Two rooms side by side, and a third one behind a locked door. -/
def house : Plan Nat String := {
  rooms := [⟨0,{},⟨8,6,3⟩⟩,⟨1,⟨8,0,0⟩,⟨8,6,3⟩⟩,⟨2,⟨0,6,0⟩,⟨8,6,3⟩⟩]
  doors := [{at_ := ⟨8,3,0⟩, width := 2},{at_ := ⟨4,6,0⟩, width := 2, needs := ["key"]}] }
def level (held : List String) : Blockout :=
  { solids := (house.solids held ++ [Solid.box "table" ⟨3,1.5,0.4⟩ ⟨1,1,0.8⟩]).toArray }

-- Eight meters lie between the middles of the first two rooms.
#guard (house.paces (level ["key"])).contains (0,1,8)
#guard house.views (level []) == [(0,1),(1,0)]

-- The ring on the table is easy to see. The ring in the locked room is not.
def ring (at_ : Vec) := clueFaults (level []) ⟨4,3,0⟩ [⟨"ring",at_,0.3⟩]
#guard ring ⟨3,1.5,0.85⟩ == []
#guard ring ⟨4,9,1⟩ == [.unseen "ring"]
end MapExamples.Scout
```

The walk uses only the four main directions, so a way can be up to 1.42 times too long. The check does not judge light, contrast or attention.

The next section adds health. See {ref "maps-clash"}[chases and fights] for hunters.

# Check that lost health cannot trap the player
%%%
tag := "maps-vital"
%%%

Give the damage and the cure of each action. {name Gamelib.AreaMap.Vital.softlock}`Vital.softlock` searches
rooms, items and health together.

Import `Gamelib.Space.AreaMap.Vital`.

```lean
namespace MapExamples.Petals
open Gamelib AreaMap

def halls : AreaMap Nat String := {
  places := [0,1,2,3], doors := both 0 1 ++ both 1 2 ++ both 2 3 ["key"], finds := [⟨2,"key",[],[]⟩] }
def flower (vase : Nat) : Vital Nat String where
  most := 3
  cost _ a := if a = .go 2 then 1 else 0
  cure _ a := if a = .go 1 then vase else 0
def safe (v : Vital Nat String) : Bool :=
  match v.softlock halls 0 3 (fun s => s.1.place == 3) 30 with
  | .safe _ => true
  | _ => false

#guard safe (flower 3)
#guard !safe (flower 0)
end MapExamples.Petals
```

Room 2 hurts the player. Without the vase in room 1, repeated visits use all the health.

# Build a level from solid bodies
%%%
tag := "maps-blockout"
%%%

Use {name}`Gamelib.Blockout` if angles, curves or weight matter. Place solids in meters. The third axis points up.
A {name Gamelib.Blockout.Drive}`Drive` turns a solid, moves it or gives it a weight.

Import `Gamelib.Space.Blockout.Play`.

```lean
namespace MapExamples.Logs
open Gamelib Blockout
open Solid (box)

def log (rate : Float) : Solid :=
  { name := "log", shape := .cylinder 1.2 8, at_ := ⟨6.4,0,-1.2⟩
    turns := [(⟨1,0,0⟩,90)], drive := .spin ⟨0,1,0⟩ rate }
def level (middle : List Solid) : Blockout :=
  { solids := (box "start" ⟨0,0,-0.5⟩ ⟨8,8,1⟩ :: box "end" ⟨13,0,-0.5⟩ ⟨8,8,1⟩ :: middle).toArray }
def trail (middle : List Solid) : Trail :=
  { level := level middle, start := ⟨-2,0,0⟩, finish := ⟨⟨14,0,1⟩,⟨4,8,2⟩⟩ }
def passes (t : Trail) : Bool := (t.run?).script?.any (t.confirms ·)

#guard (level [log 40]).issues == []
#guard passes (trail [log 40])
#guard !passes (trail [])

-- The key opens the door. A key behind its own door is useless. The door is higher and
-- wider than the floor, because the player also jumps over a low door and around a narrow one.
def door : Solid := { box "door" ⟨2,0,2⟩ ⟨0.4,16,4⟩ with needs := ["key"] }
def key (x : Float) : Solid := { name := "key", shape := .ball 0.3, at_ := ⟨x,3,0.6⟩, kind := .item }
def locked (x : Float) : Trail :=
  { trail [log 40,door,key x] with marks := [⟨x,3,0⟩], near := 1, takes := ["key"] }
#guard passes (locked 0) && !passes (locked 13)
end MapExamples.Logs
```

The log turns around its own axis and carries the player on its surface. Without the log the gap is too wide.
{name Gamelib.Blockout.Trail.run?}`Trail.run?` returns `stuck` with the last position if it finds no run. This result
is not a proof. See {ref "maps-limits"}[the next section] for a proof. A {name Gamelib.Blockout.Kind}`Kind` makes an item, a cloud, a vine, a warp or a portal from a solid. Solids can also break after a
touch or move players like a conveyor. A solid with `toss` can be carried and thrown. Use {name Gamelib.Blockout.keeps}`Blockout.keeps` to find checkpoints that a solid can hit, and
{name Gamelib.Blockout.Trail.race}`Trail.race` to see where a crowd falls.

# Turn a fall into a flight
%%%
tag := "maps-portals"
%%%

A player who falls through a portal keeps the speed. The exit turns its direction. The pit in this room is too wide for a jump,
so the player drops from a tower into a portal in the floor and flies out of a wall.

Import `Gamelib.Space.Blockout.Play`.

```lean
namespace MapExamples.Fling
open Gamelib Blockout
open Solid (box portal)

def room (height : Float) (more : List Solid) : Blockout :=
  { solids := (box "tower" ⟨0,0,height/2⟩ ⟨4,6,height⟩ :: box "yard" ⟨5,0,-0.5⟩ ⟨6,6,1⟩ ::
      box "wall" ⟨9,0,2⟩ ⟨2,12,14⟩ :: box "far side" ⟨26,0,-0.5⟩ ⟨8,6,1⟩ :: more).toArray
    runner := { drag := some 1 } }
def portals : List Solid :=
  [portal "floor" "exit" ⟨4,0,0.05⟩ ⟨0,0,1⟩ 3 3,portal "exit" "floor" ⟨10.05,0,6⟩ ⟨1,0,0⟩]
def trail (height : Float) (more : List Solid := portals) : Trail :=
  { level := room height more, start := ⟨-1,0,height⟩, marks := [⟨4,0,0⟩], near := 1, high := some 1
    finish := ⟨⟨26,0,1⟩,⟨8,6,2⟩⟩ }
-- The player can also steer back in the air.
def passes (t : Trail) : Bool := (t.run? { angles := [0,-35,35,180] }).script?.any (t.confirms ·)

#guard (room 10 portals).issues == []
-- A tower of ten meters gives enough speed. The search finds no way from a tower of one meter
-- or without portals.
#guard passes (trail 10) && !passes (trail 1) && !passes (trail 10 [])
end MapExamples.Fling
```

With {name Gamelib.Blockout.Trail.high}`Trail.high` the mark at the floor counts only for a player who has come down to it. Otherwise
the search takes it from the tower and then avoids the fall. Both openings are boxes whose third axis points to the player. {name Gamelib.Blockout.Runner.drag}`Runner.drag` tells how fast extra
speed fades in the air. A door with {name Gamelib.Blockout.Solid.pressed}`Solid.pressed` stays open while a player or a crate stands on its plates.

# Prove that nobody gets past an obstacle
%%%
tag := "maps-limits"
%%%

A search that finds no way can miss one. {name Gamelib.Blockout.Trail.bars}`Trail.bars` covers all inputs. It
computes limits for the speed, the jumps and the gravity, and then searches every movement within them.

Import `Gamelib.Space.Blockout.Limits`.

```lean
namespace MapExamples.Barrier
open Gamelib Blockout

def ground (name : String) (x0 x1 : Float) : Solid :=
  { name, shape := .box ⟨x1-x0,4,3⟩, at_ := ⟨(x0+x1)/2,0,-1.5⟩ }
def ferry : Solid :=
  { name := "ferry", shape := .box ⟨3,4,0.4⟩, at_ := ⟨7.5,0,-0.2⟩
    drive := .path #[{},⟨7,0,0⟩] 8 }
def pit (more : List Solid) : Trail :=
  { level := { solids := (ground "west" (-6) 6 :: ground "east" 16 26 :: more).toArray, floor := -2 }
    start := {}, finish := ⟨⟨20,0,1⟩,⟨4,4,3⟩⟩ }
/-- The region starts far to the left, because a player can also run off that end. -/
def view : Region := { low := ⟨-20,0,-3⟩, high := ⟨28,0,7⟩ }

#guard (pit []).bars view == .proved
#guard (pit []).barred view
#guard (pit [ferry]).bars view != .proved
end MapExamples.Barrier
```

{name Gamelib.Envelope.survey_proved}`Envelope.survey_proved` proves that the search misses no movement within the limits. The limits
come from sample points with a margin, so check them in the game: send a player who breaks a limit back to the start.
{name Gamelib.Blockout.Guarded.run}`Guarded.run` does this, and {name Gamelib.Blockout.Guarded.never_escapes}`Guarded.never_escapes`
proves that no list of inputs leads this player to the finish. {name Gamelib.Blockout.Trail.barred}`Trail.barred` also plays 100
random runs and the best try of a search. It fails if the guard has to act. The proof covers hits too. It works in a side view or in a small region.

The answer `open_` does not show a way. The limits are wider than a jump, so make the gap larger or use smaller cells.
A door that opens counts as open. Close it with {name Gamelib.Blockout.Trail.shut}`Trail.shut`. On open land,
{name Gamelib.Blockout.Trek.sealed}`Trek.sealed` proves that nobody gets over a smooth wall with the stamina, the
jumps and the winds of the level. {name Gamelib.Blockout.Trek.steep?}`Trek.steep?` proves that nobody without a glider
climbs a cliff that has no ledge near it.

# Cross open land with stamina
%%%
tag := "maps-trek"
%%%

{name}`Gamelib.Blockout.Trek` lets the player climb, glide and swim over solids. Make smooth land with
{name Gamelib.Blockout.Shape.ground}`Shape.ground`, then add cliffs and buildings.

Import `Gamelib.Space.Blockout.Trek`.

```lean
namespace MapExamples.Cliff
open Gamelib Blockout

def hill (x _y : Float) : Float := if x < 40 then x/10 else 4
def cliff (ledge : Bool) : List Solid :=
  { name := "cliff", shape := .box ⟨20,30,34⟩, at_ := ⟨60,30,11⟩ } ::
    if ledge then [{ name := "ledge", shape := .box ⟨4,6,1⟩, at_ := ⟨49,30,15.5⟩ }] else []
def land (ledge : Bool) : Trek :=
  let ground : Solid := { name := "land", shape := .ground 4 20 15 hill, at_ := {} }
  { level := { solids := (ground :: cliff ledge).toArray } }
def way (marks : List Vec) : Trek.Journey := { start := ⟨40,30,4⟩, marks, near := 1.6 }

#guard (land true).level.issues == []
#guard ((land false).journey? (way [⟨56,30,28⟩]) 6 60).isNone
#guard ((land true).journey? (way [⟨49,25.5,4⟩,⟨49.4,26,17⟩,⟨48.5,29,16⟩,⟨53,30,28⟩]) 6).isSome
#guard !(land true).level.sees ⟨40,30,6⟩ ⟨75,30,6⟩
end MapExamples.Cliff
```

A climb of 24 meters needs more stamina than the player has. The ledge gives a place to rest. A failed search is
not a proof, so compare the climb time with the stamina too.
{name Gamelib.Blockout.Trek.seen}`Trek.seen` lists the seconds at which a {name Gamelib.Blockout.Guard}`Guard` sees the player.

# Play rounds, chases and fights on solids
%%%
tag := "maps-clash"
%%%

{name Gamelib.Blockout.Trail.play}`Trail.play` runs a race, a survival round or a team round.
{name Gamelib.Blockout.Trek.clash}`Trek.clash` lets enemies patrol, chase the player and attack.

Import `Gamelib.Space.Blockout.Fight`.

```lean
namespace MapExamples.Rounds
open Gamelib Blockout

def floor_ : Solid := { name := "floor", shape := .box ⟨60,60,1⟩, at_ := ⟨0,0,-0.5⟩ }
def arena : Trail :=
  { level := { solids := #[floor_] }, start := {}, finish := ⟨⟨0,0,-50⟩,⟨1,1,1⟩⟩ }
def nest (x : Float) : Zone := ⟨⟨x,0,1⟩,⟨3,20,3⟩⟩
def rules : Rules := .haul (nest 0) #[nest (-8),nest 8] 12 #[0,1]
def bots : List Bot := [{ start := ⟨-8,0,0⟩ },{ start := ⟨8,0,0⟩ }]
def round_ : Race := arena.play rules bots 10
#guard round_.nests.all (0 < ·) && round_.nests.sum + round_.pile == 12

def field : Trek := { level := arena.level }
def hero : Fighter := { health := 100, damage := 20, windup := 0.25, recover := 0.35, speed := 6 }
def giant : Foe :=
  { patrol := { stops := #[⟨8,0,0⟩,⟨8,6,0⟩], period := 8, range := 15 }
    fighter := { health := 300, damage := 34, reach := 3, windup := 0.8, recover := 1 } }
#guard !(field.clash hero [giant] {} (.attack 0)).won
#guard (field.clash hero [giant] {} (.attack 100)).won

def wall : Solid := { name := "wall", shape := .box ⟨0.4,10,3⟩, at_ := ⟨4,0,1.5⟩ }
def room : Blockout := { solids := #[floor_,wall] }
def ground := nav room {} 12
#guard (ground.field (ground.key ⟨8,0,0⟩))[ground.key {}]? == some 20
end MapExamples.Rounds
```

The giant defeats a player who never dodges. {name Gamelib.Blockout.Trek.dodgeNeeded}`Trek.dodgeNeeded` gives the
share of dodges that wins most fights. Use {name Gamelib.Blockout.Stance.follow}`Stance.follow` to test whether a
player who runs away escapes.

Enemies walk around walls. {name Gamelib.Blockout.nav}`Blockout.nav` finds the ground that they use. The way around
the wall has 20 steps of one meter. {name Gamelib.Blockout.Stance.visit}`Stance.visit` walks the player to places in
a room and waits there. Use it with `hides` to test a hiding place. A list of
{name Gamelib.Blockout.Reaction}`Reaction` rules changes the damage of one element after another or
freezes the target. Set `shot` to send missiles that the player can avoid.

# Let players solve a level together
%%%
tag := "maps-crew"
%%%

{name Gamelib.Blockout.Crew}`Crew` puts several players into one level. They can hold plates, push together and stand on
each other. Name the places that matter and write your solution as a list of walks.

Import `Gamelib.Space.AreaMap.Crew`, `Gamelib.Space.Blockout.Crew.Bound`, `Gamelib.Space.Blockout.Crew.Compare`, `Gamelib.Space.Blockout.Crew.Timing`.

```lean
namespace MapExamples.Together
open Gamelib Blockout Blockout.Crew

def block (name : String) (x0 x1 z0 z1 : Float) : Solid :=
  .box name ⟨(x0+x1)/2,0,(z0+z1)/2⟩ ⟨x1-x0,3,z1-z0⟩
/-- The door is open while somebody stands on the plate. The key behind it opens it for good. -/
def level : Blockout := { solids := #[
  block "west" (-4) 5 (-1) 0,block "plate" 5 7 (-1) 0,block "east" 7 18 (-1) 0,
  block "west wall" (-5) (-4) (-1) 8,block "east wall" 18 19 (-1) 8,
  { block "door" 9 9.4 0 8 with pressed := ["plate"], needs := ["key"] },
  { block "key" 12 12.5 0 1 with kind := .item }] }
def toy : Runner := { height := 1, speed := 5 }
def crew : Crew :=
  { level, finish := ⟨⟨16,0,0.6⟩,⟨4,2,2⟩⟩, side := true, firm := true
    mates := [{ name := "Ada", start := ⟨0,0,0⟩, body := toy },
      { name := "Ben", start := ⟨1.5,0,0⟩, body := toy }] }
def quest : Quest :=
  { states := 400, spots := [.near "start" ⟨0.5,0,0⟩ 2,.near "plate" ⟨6,0,0⟩ 0.6] }
def plan : List Order := [.go ["Ben"] "plate",.go ["Ada"] "finish",.go ["Ben"] "finish"]

#guard crew.issues == [] && quest.issues crew == []
#guard (solve? crew quest plan).isSome
-- The search finds no way for one of them.
#guard crew.spare quest == []
#guard (crew.stage.explore quest).dead == []
end MapExamples.Together
```

The search moves one player at a time and tries a finite set of inputs. An empty result is no proof. Ask
{name Gamelib.Blockout.Crew.bound}`Crew.bound` for a guarantee.

Continue in the same file.

```lean
namespace MapExamples.TogetherBound
open Gamelib Blockout Blockout.Crew MapExamples.Together

/-- `Ben` or `Ada` alone never finishes, and both together can. -/
def alone : List Crew := [crew.without "Ada",crew.without "Ben"]
#guard alone.all (·.bound == .impossible)
#guard crew.bound == .open_

/-- With the plate next to the door, one player can run through before it shuts. -/
def nearDoor (s : Solid) : Solid :=
  if s.name == "door" then { s with at_ := { s.at_ with x := 7.4 } } else s
def draft : Crew :=
  { crew with level := { crew.level with solids := crew.level.solids.map nearDoor } }
#guard (draft.without "Ada").bound == .open_
end MapExamples.TogetherBound
```

The bound searches a map that allows each move of the players and often more. So `impossible` covers all plays without a
hit, as long as nobody rams a heavy solid again and again. {name Gamelib.Blockout.Crew.bound_impossible}`bound_impossible`
proves that this map has no way to the finish. The lengths of the map are floating-point numbers with margins.
`open_` and `unknown` are no answers. {name Gamelib.Blockout.Crew.verdict}`Crew.verdict` then starts the search and
returns `possible` with a play or `undecided`. Never read `undecided` as `impossible`.

You can also write the same level as a map. A way can need helpers at a place, and
{name Gamelib.AreaMap.Crew.walkthrough_unreachable}`Crew.walkthrough_unreachable` covers every order of moves.

Continue in the same file.

```lean
namespace MapExamples.TogetherMap
open Gamelib MapExamples.Together

inductive Place where | shop | plate | exit
  deriving DecidableEq, Repr, Hashable
open Place

def held : List (AreaMap.Crew.Guard Place) := [{ place := plate }]
def map : AreaMap.Crew Place String :=
  { places := [shop,plate,exit]
    ways := [{ src := shop, dst := plate },{ src := plate, dst := shop }] ++ [shop,plate].flatMap fun p =>
      [{ src := p, dst := exit, helps := held, sets := ["key"] },{ src := p, dst := exit, needs := ["key"] },
        { src := exit, dst := p, needs := ["key"] }] }
def home (p : AreaMap.Crew.Party Place String) : Bool := p.at_.all (·.2 == exit)
#guard map.walkthrough [(0,shop)] home 9 == .unreachable
#guard map.walkthrough [(0,shop),(1,shop)] home 9 != .unreachable

/-- The same rooms and facts in the level. -/
def reading : Blockout.Crew.Reading Place String :=
  { rooms := [(plate,⟨⟨6,0,3⟩,⟨2.4,3,8⟩⟩),(shop,⟨⟨2,0,3⟩,⟨14,3,8⟩⟩),(exit,⟨⟨14,0,3⟩,⟨10,3,8⟩⟩)]
    facts := [("key",.gone "key")] }
def atlas : Blockout.Crew.Stage.Atlas := crew.stage.explore quest
#guard (crew.stage.compare atlas reading map [(0,shop),(1,shop)] [[0,1]]).none
end MapExamples.TogetherMap
```

{name Gamelib.Blockout.Crew.Stage.compare}`Stage.compare` lists each found walk that the map does not allow. Correct
the map or the level then. {name Gamelib.AreaMap.Crew.softlock}`Crew.softlock` finds moves after which nobody can
finish.

Give a player {name Gamelib.Blockout.Crew.Power}`Power` values to stop, show or hide a solid.
Without `walks` a power acts only while its owner stands still on the ground.
{name Gamelib.Blockout.Crew.unused}`Crew.unused` lists the powers that the crew can spare, and
{name Gamelib.Blockout.Crew.Stage.windows}`Stage.windows` lists the moments at which a power works.
{name Gamelib.Blockout.Crew.Stage.tighten}`Stage.tighten` lets the players act at the same time, and
{name Gamelib.Blockout.Crew.Stage.replay}`Stage.replay` measures how long each of them waits.
If a crate must need two players, run {name Gamelib.Blockout.Crew.Stage.creep}`Stage.creep` for one of them.
Repeated runs move a crate that is too heavy for a steady push.

# Climb and carry with two hands
%%%
tag := "maps-rig"
%%%

A soft body pulls itself up, swings on a load and carries things with both hands. {name Gamelib.Blockout.Rig}`Rig` joins free
solids with ropes and hinges and moves such a body. Each arm has a limited force.

Import `Gamelib.Space.Blockout.Rig.Explore`, `Gamelib.Space.Blockout.Rig.Power`.

```lean
namespace MapExamples.Rig
open Gamelib Blockout Rig

def deck (x : Float) : Solid := .box s!"deck {x}" ⟨x,0,-0.5⟩ ⟨4,3,1⟩
def crate : Solid := { Solid.box "crate" ⟨1,0,0.35⟩ ⟨0.7,0.7,0.7⟩ with drive := .free 35 1e9 }
def ball : Solid := { Solid.box "ball" ⟨3,0,3⟩ ⟨0.4,0.4,0.4⟩ with drive := .free 50 1e9 }
def yard : Rig := {
  level := { solids := #[deck 0,crate,ball], gravity := 10, tick := 0.02 }
  start := ⟨-1,0,0⟩
  joints := [{ a := "ball", link := .rope ⟨3,0,3.2⟩ ⟨2,0,5⟩ 2.1 }] }
#guard yard.issues == []

-- The rope keeps its length while the ball swings for four seconds.
def swung : State := (List.range 200).foldl (fun s _ => yard.step yard.ground s {}) yard.begin_
#guard yard.drift yard.ground swung < 0.01

-- Push the crate off the deck. Then repeat the input.
def push : List Act := [{ name := "push", toward := some { at_ := ⟨3,0,0⟩ }, face := some ⟨1,0,0⟩
                          ends := .past "crate" ⟨2,0,0⟩ ⟨1,0,0⟩ }]
def run := yard.play yard.ground push
#guard run.done && yard.replay yard.ground run.script == run.state

-- Two meters are safe for clumsy players. The body does not climb 2.7 meters.
def climb (height : Float) (faults : Clumsy) : Nat :=
  let test := ({} : Room).ledge height
  test.1.tally test.2 faults 10
def clumsy : Clumsy := { aim := 0.05, stray := 10, late := 0.3 }
#guard climb 2 clumsy == 10 && climb 2.7 {} == 0

-- The search finds a way with two hands. With one hand it finds none here, which proves nothing.
def finds (hands : Nat) : Bool :=
  let wall := (({} : Room).ledge 2.2).1
  (wall.way? { hands } (fun s => s.stands && 2.1 < (wall.feet s).z) (some ⟨2,0,3⟩)).isSome
#guard finds 2 && !finds 1
end MapExamples.Rig
```

1. Put the solids in meters and the masses in kilograms. Then add the joints.
2. Check {name Gamelib.Blockout.Rig.issues}`Rig.issues`. It also reports the features of a solid that this module does not support.
3. Write the planned way as a list of {name Gamelib.Blockout.Rig.Act}`Rig.Act`. Replay it.
4. Count the clumsy runs that succeed with {name Gamelib.Blockout.Rig.tally}`Rig.tally`. Use other seeds than those of the design.
5. Remove the thing that the room needs. If {name Gamelib.Blockout.Rig.way?}`Rig.way?` still finds a way, players can skip the room.
6. Check with {name Gamelib.Blockout.Rig.leak}`Rig.leak` that a needed thing cannot leave its zones. Check with
   {name Gamelib.Blockout.Rig.traps}`Rig.traps` that the body gets out of each place of a shaft.

The search tries random moves. If it finds nothing, there can still be a way. Run the same search with many seeds in a
room that has a way, and state how many of them find it. The limits of
{name Gamelib.Blockout.Trail.bars}`Trail.bars` hold for one capsule and not for this body. A game engine has other physics, so measure the
body there again. Only a play test shows how the body feels.

# Compare two teams on a map with guns
%%%
tag := "maps-skirmish"
%%%

{name Gamelib.Blockout.Skirmish}`Skirmish` plays rounds of two teams. The attackers plant a charge at a site. The
defenders stop them or defuse it.

Import `Gamelib.Space.Blockout.Skirmish`.

```lean
namespace MapExamples.Teams
open Gamelib Blockout Blockout.Skirmish

def yard : Blockout := { solids := #[
  { name := "ground", shape := .box ⟨60,24,1⟩, at_ := ⟨0,0,-0.5⟩ },
  { name := "shed", shape := .box ⟨20,8,4⟩, at_ := ⟨-8,0,2⟩ }] }
def store : Zone := ⟨⟨12,0,1⟩,⟨6,6,3⟩⟩
def rifle : Gun := { name := "rifle", damage := 36, every := 0.3, hit := 0.35, near := 12 }
def soldier (x : Float) (to : Vec) (i : Nat) : Soldier :=
  { start := ⟨x,i.toFloat*2,0⟩, stops := [(to,99)], gun := rifle }
def match_ : Skirmish :=
  { level := yard, sites := #[store]
    attack := (List.range 3).map (soldier (-28) ⟨12,0,0⟩)
    defend := (List.range 3).map (soldier 28 ⟨18,0,0⟩) }
#guard match_.issues == []
-- The defenders are nearer to the site.
def early : Nat × Option Float × Option Float → Bool
  | (_,some a,some d) => d < a
  | _ => false
#guard match_.arrivals.all early
def rich : Skirmish := { match_ with attack := match_.attack.map ({ · with armor := 0.5 }) }
#guard rate (match_.bouts 60) < rate (rich.bouts 60)
end MapExamples.Teams
```

{name Gamelib.Blockout.Skirmish.contact?}`Skirmish.contact?` gives the first moment at which the teams can see each
other. {name Gamelib.Blockout.Skirmish.posts}`Skirmish.posts` searches for places of the defenders that hold against
all listed plans. Give each {name Gamelib.Blockout.Raid}`Raid` its smokes. A defense that was found without smokes can
fail against one smoke. Test the places on seeds that the search did not use.

Money connects the rounds. {name Gamelib.RoundEconomy}`RoundEconomy` holds prices and rewards.

Import `Gamelib.Simulation.RoundEconomy`.

```lean
namespace MapExamples.Money
open Gamelib RoundEconomy

def shop : RoundEconomy :=
  { kits := #[⟨"pistol",0⟩,⟨"rifle",3900⟩], start := 800, cap := 12000, win := 3250
    loss := [1400,1900,2400] }
#guard shop.issues == []
-- Three lost rounds in a row pay for a rifle.
#guard shop.recovery == some 3

/-- The chance of the attackers for each pair of kits. -/
def odds (attack defend : Nat) : Rat :=
  if attack = defend then 1/2 else if attack < defend then 1/5 else 4/5
#guard (shop.report odds eager eager 200).opening < 3/4
end MapExamples.Money
```

Take the chances from {name Gamelib.Blockout.Skirmish.bouts}`Skirmish.bouts`. Then a changed gun also changes the
result of a match.

# Fight waves of enemies in a room
%%%
tag := "maps-brawl"
%%%

Use {name Gamelib.Blockout.Brawl}`Brawl` for action rooms with one hero. An attack has an area, a warning and a pause.
The player leaves the area on foot or dashes through it.

Import `Gamelib.Space.Blockout.Brawl`.

```lean
namespace MapExamples.Brawls
open Gamelib Blockout

def slab (name : String) (x0 x1 : Float) : Solid :=
  .box name ⟨(x0+x1)/2,4,-0.5⟩ ⟨x1-x0,8,1⟩
/-- Two shelves with a gap of three meters. -/
def shelves : Blockout := { solids := #[slab "west" 0 8,slab "east" 11 16] }

def slam (windup : Float) : Brawl.Strike :=
  { name := "slam", area := .ring 2.5, damage := 20, windup, recover := 1, every := 3 }
def crab (windup : Float := 1) : Brawl.Enemy := { name := "crab", health := 60, strikes := [slam windup] }
def room (at_ : Vec) (windup : Float := 1) : Brawl :=
  { name := "shelves", level := shelves, start := ⟨2,4,0⟩,
    waves := [{ foes := [(crab windup,at_)] }] }
def ground := (room ⟨7,4,0⟩).ground
def far := room ⟨13,4,0⟩
#guard (room ⟨7,4,0⟩).issues ground == []
-- A crab on the other shelf never gets here. A short warning is too fast.
#guard far.issues far.ground == [.noWay "crab"]
#guard (room ⟨7,4,0⟩ 0.2).issues ground == [.sudden "crab" "slam"]
-- A player with five meters per second leaves the long slam in time.
#guard ((slam 1).slack 5 0.3).any (0 < ·) && ((slam 0.6).slack 5 0.3).any (· < 0)

def hook : Brawl.Strike :=
  { name := "hook", area := .arc 2 120, damage := 15, windup := 0.15, recover := 0.2, push := 3 }
def diver : Brawl.Hero := { strikes := [hook] }
def fight (seed : Nat) : Brawl.Fight := (room ⟨7,4,0⟩).fight ground diver {} (.ofSeed seed)
#guard (List.range 20).all fun seed => (fight seed).won
-- The hook throws the crab into the gap in some of the fights.
#guard (List.range 20).any fun seed => 0 < (fight seed).falls
end MapExamples.Brawls
```

1. Build the room from solids. Make passages and pits at least two meters wide.
2. Call {name Gamelib.Blockout.Brawl.ground}`Brawl.ground` once and use the result for all checks of the room.
   Call it again if a fighter moves to another island.
3. Clear the list of {name Gamelib.Blockout.Brawl.issues}`Brawl.issues`. Then use
   {name Gamelib.Blockout.Brawl.Strike.slack}`Strike.slack` to find attacks that need a dash.
4. Play many fights. Compare the lost health of the rooms, and of a {name Gamelib.Blockout.Brawl.Pilot}`Pilot` who sees
   few attacks with one who sees most of them.
5. Move the start by one meter in each direction and compare again.

The hero of the simulation follows simple rules, and heights do not count.
[Bell Diver](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Maps/BellDiver.lean) uses these steps for
eight rooms.

# Test a kitchen against the clock
%%%
tag := "maps-workshop"
%%%

Give the stations the names of their solids. {name Gamelib.Blockout.Workplace.fit}`Blockout.Workplace.fit` measures the ways between them. Then play
rounds with teams of different size and strength.

Import `Gamelib.Simulation.Workshop.Audit`, `Gamelib.Space.Blockout.Workplace`.

```lean
namespace MapExamples.Workshops
open Gamelib Blockout Workshop

def counter (name : String) (x : Float) : Solid := .box name ⟨x,1,0.65⟩ ⟨1,1,1.3⟩
/-- One row of counters on a deck of nine by two meters. -/
def place : Workplace := {
  level := {solids := #[.box "deck" ⟨4,-0.5,-0.5⟩ ⟨9,2,1⟩,counter "leek" 0,counter "board" 3,
    counter "pot" 5,counter "bowls" 7,counter "hatch" 8,counter "bin" 1],runner := {speed := 4}}
  stations := [⟨"leek",.crate "leek"⟩,⟨"board",.bench "board"⟩,⟨"pot",.bench "pot"⟩,
    ⟨"bowls",.stack "bowl" 3⟩,⟨"hatch",.hatch⟩,⟨"bin",.bin⟩]
  starts := [⟨2,0,0⟩,⟨6,0,0⟩]}
/-- All times are ticks, with 20 ticks for each second. -/
def kitchen : Workshop := place.fit {
  stations := [],layout := {},starts := [],time := 3600,stream := {every := 300}
  steps := [{name := "cut",at_ := "board",inputs := [("leek",1)],output := "cut leek",work := 40},
    {name := "boil",at_ := "pot",inputs := [("cut leek",3)],output := "soup",alone := 200,
      spoils := some 240,vessel := some "bowl"}]
  dishes := [{item := "soup",price := 20,tip := 6,patience := 1400,returns := some "bowl"}]}
#guard place.issues == [] && kitchen.issues == []

def slow : Staff := {workers := 1,pause := 30,late := 100,early := 0}
def quick (cooks : Nat) : Staff := {workers := cooks,pause := 3}
def rounds (crew : Staff) : List Round := kitchen.engine.rounds crew 100

-- One slow cook makes the soup in time. No plan makes it in five seconds.
#guard kitchen.late slow == ([],[]) && 100 < kitchen.engine.lead "soup"
-- The simulated team is a lower limit and `bound` is an upper limit.
#guard (rounds (quick 2)).all fun r => r.score ≤ kitchen.engine.bound 2
-- Only one cell lies in front of the board, so a second cook is of no use. A second board or pot helps.
def scores : List Rat := kitchen.engine.bySize (quick 1) 2 100
#guard useless scores (1/10) == [2]
def more : List (String × Rat) := kitchen.engine.whatIf ["board","pot"] (quick 2) 40
#guard more.all fun gain => 20 < gain.2

-- Set stars with some seeds and check them with other seeds.
def stars : Stars := fitStars [(rounds slow,80),(rounds (quick 1),80)]
def goals : List StarGoal := [⟨"slow",1,⟨1/2,1⟩⟩,⟨"quick",2,⟨1/2,1⟩⟩,⟨"slow",2,⟨0,1/4⟩⟩]
def later (crew : Staff) : List Round := kitchen.engine.rounds crew 100 5000
#guard starMisses stars [("slow",later slow),("quick",later (quick 1))] goals == []
end MapExamples.Workshops
```

1. Call both `issues` functions before you play a round.
2. Compare {name Gamelib.Workshop.Engine.rounds}`Workshop.Engine.rounds` with {name Gamelib.Workshop.Engine.bound}`Workshop.Engine.bound` for each size of the team.
3. Find stars with {name Gamelib.Workshop.fitStars}`Workshop.fitStars` and check them with other seeds and {name Gamelib.Workshop.starMisses}`Workshop.starMisses`.
4. Look for a worker without a use with {name Gamelib.Workshop.useless}`Workshop.useless` and for a bottleneck with {name Gamelib.Workshop.Engine.whatIf}`Workshop.Engine.whatIf`.
5. Give a solid a path to move a counter, a gate or a raft during the round.

The workers follow simple rules and never talk. Use their scores to compare kitchens. They do not predict real teams.
The upper limit can be much higher than the score of the best team.

# Defend a road with towers
%%%
tag := "maps-siege"
%%%

Describe the roads and the places in meters with {name Gamelib.Siege.Site}`Siege.Site`. Then play waves with a list of orders and with many
players who follow simple rules.

Import `Gamelib.Simulation.Siege.Site`.

```lean
namespace MapExamples.Defense
open Gamelib Siege

def wisp : Foe := { name := "wisp", health := 60, speed := 20, bounty := 6 }
def needle : Tower := { name := "needle", next := [[1]], stages := #[
  { name := "needle", price := 70, every := 3, range := 450, effect := { damage := 10 } },
  { name := "needle II", price := 60, every := 3, range := 480, effect := { damage := 24 } }] }
def chime : Tower := { name := "chime", stages := #[
  { name := "chime", price := 40, every := 5, range := 480, spread := .all,
    effect := { slow := 50, hold := 7 } }] }
def game : Siege := { foes := [wisp], towers := [needle,chime], clear := 25 }

-- A road with a bend and three places beside it, in meters.
def site : Site := {
  size := ⟨30,16,0⟩
  roads := [.through [⟨0,4,0⟩,⟨15,4,0⟩,⟨15,12,0⟩,⟨30,12,0⟩]]
  pads := [⟨12,7,0⟩,⟨18,9,0⟩,⟨5,7,0⟩] }
#guard site.issues == []
#guard { site with pads := [⟨12,5,0⟩] }.issues != []
-- The first two places see more of the road than the last one.
#guard let see := site.shares 4.5; see.getD 2 0 < see.getD 0 0 && see.getD 2 0 < see.getD 1 0

def map : Field := site.field { pads := #[], gold := 150, lives := 5, growth := 40, waves :=
  [[{ foe := 0, count := 5, gap := 10 }],[{ foe := 0, count := 8, gap := 8 }],
   [{ foe := 0, count := 10, gap := 6 }]] }
def play (orders : List Order) : Run Unit Follow := game.play (lanes map) map { orders }
#guard ((play [⟨0,.build 0⟩,⟨1,.build 0⟩,⟨0,.up 1⟩,⟨1,.up 1⟩]).report map).won
-- A tower that only slows wins nothing alone.
#guard !((play [⟨0,.build 1⟩,⟨1,.build 1⟩]).report map).won

-- Good places and upgrades must win more often than towers at any place.
def sensible : List Report := game.sample (lanes map) map (fun d =>
  { orders := learner game map (map.worth 450) d }) 60
def rash : List Report :=
  game.sample (lanes map) map (fun d => { orders := careless game map d }) 60
-- The limit of ticks stopped no game.
#guard unfinished sensible = 0 && unfinished rash = 0
#guard rate rash + 1/10 ≤ rate sensible
end MapExamples.Defense
```

1. Call {name Gamelib.Siege.Site.issues}`Siege.Site.issues` before you play.
2. Compare places with {name Gamelib.Siege.Site.shares}`Siege.Site.shares` and stages with {name Gamelib.Siege.Stage.power}`Siege.Stage.power`.
3. Test each tower alone and each game without one tower. Use other seeds for the last test than for the tuning.
4. For walls that change the way, use {name Gamelib.Siege.Maze.rules}`Siege.Maze.rules`. For enemies without a road, use {name Gamelib.Siege.hunt}`Siege.hunt`.
5. Give a tower an {name Gamelib.Siege.Aura}`Siege.Aura` to help its neighbors.
6. Use {name Gamelib.Road}`Road` alone for a race, a rail or a patrol.

{name Gamelib.Siege.run_frames}`Siege.run_frames` proves that pauses and double speed give the same game for the same commands.
{name Gamelib.Siege.learner}`Siege.learner` is a rule and not a record of people. Its win rate says nothing about real players.

# Lead a squad turn by turn
%%%
tag := "maps-tactics"
%%%

Build the map from solids in meters. {name Gamelib.Board.Layout.ground}`Layout.ground` reads the open cells, the cover and the lines of sight from it.
Then list classes, enemies and goals, and play many battles with captains who follow simple rules.

Import `Gamelib.Simulation.BoardBattle.Classes`.

```lean
namespace MapExamples.Tactics
open Gamelib BoardBattle

def guard : Class := { name := "guard", health := 9, steps := 4, aim := 80, damage := 4 }
def archer : Class :=
  { name := "archer", health := 6, steps := 5, aim := 80, damage := 3, near := 4, reach := 7, clip := 3 }
def raider : Class := { name := "raider", health := 5, steps := 4, aim := 70, damage := 3 }

-- A yard of 24 by 16 meters with two walls and a crate. A cell is two meters wide.
def yard : Blockout := { solids := #[
  .box "ground" ⟨12,8,-0.5⟩ ⟨26,18,1⟩, .box "north wall" ⟨12,3,2⟩ ⟨2,6,4⟩,
  .box "south wall" ⟨12,14,2⟩ ⟨2,4,4⟩, .box "crate" ⟨7,9,0.5⟩ ⟨2,2,1⟩] }
def board : Board := { width := 12, height := 8 }
def layout : Board.Layout := { board, cover := fun high => if high < 1.5 then 20 else 40 }
def ground : Board.Ground := layout.ground yard

def mission : Mission where
  name := "yard"
  start := [board.at_ 0 3,board.at_ 0 4]
  foes := [(raider,board.at_ 9 3,1),(raider,board.at_ 9 5,1),(raider,board.at_ 11 0,2)]
  waves := [(4,[(raider,board.at_ 11 7)])]
  task := { goals := [.rout], limit := 12 }
def site : Site := mission.on ground
def first : Battle Soldier := mission.opening [guard,archer] (.ofSeed 1)

#guard site.rules.faults mission.task first == []
-- The crate protects from the front. Whoever goes around it meets no cover.
#guard ground.sight.cover? (board.at_ 9 4) (board.at_ 2 4) == some 20
#guard ground.sight.cover? (board.at_ 2 0) (board.at_ 2 4) == some 0
-- Two cells between the walls are the only way. Each one alone does not close it.
#guard site.cutOff == [] && site.chokepoints == []
-- Sleeping raiders threaten nothing. An awake group marks cells.
#guard site.threat first 0 == [] && site.threat (first.wake 1 1) 0 != []

def careful : Captain := { name := "careful" }
def reckless : Captain := { name := "reckless", care := 0, pull := 20, wary := 0, flock := 0 }
def rate (captain : Captain) : Rat :=
  let games := site.games [captain] [guard,archer] 600 5000
  (games.countP (·.won == some true) : Nat)/600
#guard rate reckless + 1/50 ≤ rate careful
end MapExamples.Tactics
```

1. Call {name Gamelib.BoardBattle.Rules.faults}`Rules.faults` before you play.
2. Read {name Gamelib.BoardBattle.Site.chokepoints}`Site.chokepoints`, {name Gamelib.BoardBattle.Site.exposed}`Site.exposed` and {name Gamelib.BoardBattle.Site.ambushes}`Site.ambushes` for weak points of the map.
3. Show {name Gamelib.BoardBattle.Site.threat}`Site.threat` to the player. Use {name Gamelib.BoardBattle.Rules.kept}`Rules.kept` to count the shown answers that stay true.
4. Compare captains with other weights. Give {name Gamelib.BoardBattle.Site.games}`Site.games` several plans to get a captain who tries each plan in the head.
5. For other rules, change single entries of {name Gamelib.BoardBattle.Style.rules}`Style.rules` or write your own {name Gamelib.BoardBattle.Rules}`BoardBattle.Rules`.
6. For people who stay through a campaign, continue with {name Gamelib.Roster.run}`Roster.run`.

{name Gamelib.Board.Range.exact_real}`Range.exact_real` and {name Gamelib.Board.Range.exact_least}`Range.exact_least` prove that a tested movement range is exact.
{name Gamelib.BoardBattle.Rules.rounds_add}`Rules.rounds_add` proves that a saved battle goes on in the same way.
A captain is a rule and not a record of people. The win rate says nothing about real players.

# Let many players throw each other out
%%%
tag := "maps-rumble"
%%%

Use {name Gamelib.Blockout.Rumble}`Rumble` for rounds of everybody against everybody. A push moves a light body further. A fighter
without wits sleeps, and others can carry and throw it. Each arena needs a danger that ends the round.

Import `Gamelib.Space.Blockout.Rumble.Contest`, `Gamelib.Verification.Balance.Field`.

```lean
namespace MapExamples.Party
open Gamelib Blockout Rumble

def kick : Blow := { name := "kick", daze := 30, push := 300, windup := 0.4, recover := 0.6 }
def bear : Brawler := { name := "bear", body := { mass := 80, speed := 4.5 }, blows := [kick] }
def hare : Brawler := { name := "hare", body := { mass := 50, speed := 5.5 }, blows := [kick] }
-- The same kick moves the light body more than twice as far.
#guard 2*kick.shoves bear.body < kick.shoves hare.body

def raft : Rumble := {
  name := "raft", level := { solids := #[.box "deck" ⟨0,0,-0.5⟩ ⟨16,16,1⟩], tick := 0.05 },
  starts := #[⟨-5,-5,0⟩,⟨5,5,0⟩,⟨-5,5,0⟩,⟨5,-5,0⟩],
  storm := some { ends := [⟨3,0,0⟩,⟨-3,0,0⟩], wide := 14, first := 10, last := 40 } }
#guard raft.issues [bear,hare] == []
-- Without a danger two careful players can avoid each other for ever.
#guard { raft with storm := none }.issues [bear,hare] == [.endless]

def cast (_ : Nat) (_ : Lab.Dice) : Array Seat :=
  #[bear,hare,hare,bear].map fun fighter => { fighter }
def games := raft.play 200 cast
def rounds : List Round := games.map (·.2)
#guard rounds.all (!·.stalled) && 9/10 ≤ Lab.within 5 60 (lengths rounds)
-- Most players leave because of an opponent.
#guard 1/2 < share (causes rounds).beaten (causes rounds).all
-- With the same kick the heavy body is better. Give the light one another advantage.
def animal (i : Nat) : String := if i = 0 || i = 3 then "bear" else "hare"
#guard 11/20 < Lab.outlast (rounds.map fun r => r.table animal) "bear" "hare"

-- Three points are left, so a lead of four decides the match.
def cup : PointMatch := { places := [3,1], rounds := 3 }
#guard cup.settled 3 [[0,1,2],[0,1,2]] 0 && cup.hopeful 3 [[0,1,2],[0,1,2]] == [0]
#guard { cup with boost := 2 }.hopeful 3 [[0,1,2],[0,1,2]] == [0,1]
end MapExamples.Party
```

1. Build the arena from solids and add a danger. Clear the list of {name Gamelib.Blockout.Rumble.issues}`Rumble.issues`.
2. Play a round of fighters who never attack. The danger must still end it.
3. Read {name Gamelib.Blockout.Rumble.lengths}`lengths` and {name Gamelib.Blockout.Rumble.causes}`causes`. Most players should leave because of
   an opponent.
4. Compare characters with {name Gamelib.Lab.outlast}`Lab.outlast` and starts with
   {name Gamelib.Lab.uneven}`Lab.uneven`. Repeat this with other seeds and with starts one meter away.
5. Play matches with {name Gamelib.Blockout.Rumble.contests}`contests`. Use {name Gamelib.PointMatch.story}`PointMatch.story` to find
   players who watch the last round without a chance.

The fighters of the simulation follow simple rules. The rates compare versions and do not predict real players. The
model has no limbs, so test in the engine whether a wobbly body is fun.
[Bolster Bash](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Maps/BolsterBash.lean) uses these steps for
five arenas.

# Remove players after each round
%%%
tag := "maps-knockout"
%%%

State how many players advance from each field. Test every field size that the server allows.

Import `Gamelib.Simulation.Knockout`.

```lean
namespace MapExamples.Rounds
open Gamelib Knockout

def rounds : List Round := [⟨"Race",fun n => (n+1)/2,.order⟩,⟨"Raft",fun n => (n+1)/2,.keep⟩,
  ⟨"Final",fun _ => 1,.order⟩]
#guard counts rounds 16 == [16,8,4,1]
#guard (List.range' 5 12).all fun n => issues rounds n == []
#guard issues rounds 2 == [.nobodyOut 1 1,.nobodyOut 2 1]

def falls := [("Ada",0),("Ben",12),("Cho",12),("Dee",30)]
#guard (cut .keep 2 falls).map Prod.fst == ["Ada","Ben","Cho"]
#guard (cut .drop 2 falls).map Prod.fst == ["Ada"]
end MapExamples.Rounds
```

A lower number is a better result. {name Gamelib.Knockout.cut_fair}`Knockout.cut_fair` proves that nobody leaves
with a better result than a player who advances. Choose the rule for equal results in advance.
{name Gamelib.Knockout.Ties.keep}`keep` can exceed the planned number and {name Gamelib.Knockout.Ties.drop}`drop`
can remove everybody.

# Reject a brief without a map
%%%
tag := "maps-topics"
%%%

A brief can pass all its samples and still omit the map.
Use {name Gamelib.DesignDoc.guardBriefMap}`guardBriefMap` with a topic list for the kind of game.
Each topic needs a row and a sample. Some topics also need a link to a map declaration.

Import `Gamelib.Tactic.Brief.Maps`.

```lean
namespace MapExamples.Topics
open Gamelib Gamelib.DesignDoc

def plan : Plan String String := {rooms := [⟨"hall",{},⟨8,6,3⟩⟩], doors := []}
def size : Nat := 3
def topics : List Brief.MapTopic := [⟨"Room plan",[``Plan]⟩]
def rows : List (Brief Nat) := [
  ⟨1,"Room plan",[``plan],[.sample "one room" (plan.issues == [])]⟩,
  ⟨2,"Room size",[``size],[.sample "three doors" (size == 3)]⟩]
run_cmd guardBriefMap rows topics [("Room plan",[1])]

/-- error: map topic 'Room plan' links no Gamelib.Plan -/
#guard_msgs in run_cmd guardBriefMap rows topics [("Room plan",[2])]
end MapExamples.Topics
```

Start with {name Gamelib.DesignDoc.Brief.MapTopic.blockout}`MapTopic.blockout`,
{name Gamelib.DesignDoc.Brief.MapTopic.rooms}`MapTopic.rooms`,
{name Gamelib.DesignDoc.Brief.MapTopic.expedition}`MapTopic.expedition`,
{name Gamelib.DesignDoc.Brief.MapTopic.chambers}`MapTopic.chambers`,
{name Gamelib.DesignDoc.Brief.MapTopic.together}`MapTopic.together`,
{name Gamelib.DesignDoc.Brief.MapTopic.delve}`MapTopic.delve`,
{name Gamelib.DesignDoc.Brief.MapTopic.rivalry}`MapTopic.rivalry`,
{name Gamelib.DesignDoc.Brief.MapTopic.brawlParty}`MapTopic.brawlParty` or
{name Gamelib.DesignDoc.Brief.MapTopic.arenas}`MapTopic.arenas`.
Append {name Gamelib.DesignDoc.Brief.MapTopic.courses}`courses`,
{name Gamelib.DesignDoc.Brief.MapTopic.danger}`danger` or
{name Gamelib.DesignDoc.Brief.MapTopic.openWorld}`openWorld` if the game has those features. Always append
{name Gamelib.DesignDoc.Brief.MapTopic.direction}`direction`, which asks for the flow of play.
The check cannot tell whether a sample tests its topic. Read the samples during review.

# Find gaps in the flow of play
%%%
tag := "maps-flow"
%%%

Write what most players do, in order. Give each {name Gamelib.DesignDoc.Flow.Beat}`Beat` a time, a role, a strain
from zero to ten, a reward, a piece of story and a list of pictures and sounds.
{name Gamelib.DesignDoc.Flow.issues}`Flow.issues` finds what is missing.

Import `Gamelib.Tactic.Brief.Flow`.

```lean
namespace MapExamples.Play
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
end MapExamples.Play
```

{name Gamelib.DesignDoc.guardBriefFlow}`guardBriefFlow` accepts a flow with problems only if the aim of its row
lists them. Change the limits `quiet`, `push` and `rise` for your game. The times and the strain are
estimates until a person plays. The check cannot tell whether a reward is worth its effort.

# Compare the flow with a simulation
%%%
tag := "maps-measure"
%%%

Measure each part of a course. {name Gamelib.DesignDoc.Flow.clashes}`Flow.clashes` finds times that nobody can reach
and an easy beat that causes more trouble than a hard one.

Import `Gamelib.Tactic.Brief.Measure`.

```lean
namespace MapExamples.Measure
open Gamelib Blockout Gamelib.DesignDoc

def ground (name : String) (x0 x1 : Float) : Solid :=
  { name, shape := .box ⟨x1-x0,6,1⟩, at_ := ⟨(x0+x1)/2,0,-0.5⟩ }
def course : Trail :=
  { level := { solids := #[ground "west" (-4) 30,ground "east" 33 50] }, start := {}
    marks := [⟨24,0,0⟩], near := 1, finish := ⟨⟨45,0,1⟩,⟨4,6,3⟩⟩ }
def measures : List Flow.Measure :=
  [(course.between 0 1).measure "Meadow" {} [50,90] 10,(course.between 1 2).measure "Gap" {} [50,90] 10]

def flow (seconds : Nat) : Flow := { beats := [
  {name := "Meadow", seconds, role := .teach, skill := "run", strain := 1},
  {name := "Gap", seconds := 10, role := .test, skill := "run", strain := 3}] }
#guard (flow 8).clashes measures == []
#guard (flow 2).clashes measures == [.short "Meadow"]
end MapExamples.Measure
```

{name Gamelib.Blockout.Trail.between}`Trail.between` counts the start as zero, then the marks and the finish. Give
the measures to {name Gamelib.DesignDoc.guardBriefFlow}`guardBriefFlow` too. Computer players do not read, explore or
learn. A flow without a clash still needs a test with people.

# State the aim behind each row
%%%
tag := "maps-aims"
%%%

A sample shows that the design meets a limit. It does not show why the limit is right or what the player gains.
Add a {name Gamelib.DesignDoc.Brief.Aim}`Brief.Aim` to each row. Give each sample a
{name Gamelib.DesignDoc.Brief.Basis}`Brief.Basis`, and give each review a list of play tests.

Import `Gamelib.Tactic.Brief.Aims`.

```lean
namespace MapExamples.Aims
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
end MapExamples.Aims
```

Admit each row that nobody has confirmed. The check fails if the list hides a row. Mark a limit as `fitted` if you
set it after you saw the result. {name Gamelib.DesignDoc.Brief.version}`Brief.version` changes with the design, so
old play tests become outdated. The check cannot tell whether an aim is good or a reason is true.

Store the answers of AI evaluators as {name Gamelib.DesignDoc.Brief.Opinion}`Brief.Opinion`. They confirm nothing.
{name Gamelib.DesignDoc.Brief.standing}`Brief.standing` lists proofs, passed samples, play tests and opinions
separately. An opinion about an older text goes into `outdated`. If you change a limit because of an opinion, give it
the basis `advised`.

# Reject samples that test nothing
%%%
tag := "maps-probe"
%%%

A sample such as `gap == gap` passes whatever the design says. {name Gamelib.DesignDoc.guardBriefSamples}`guardBriefSamples`
changes the design in many small ways and runs each sample again. It reports a sample that never fails.
A change makes a number larger or zero, removes a list entry, turns a truth value around, or repeats a text or a
constant. If a sample fails only because a changed list is too short for a read such as `a[i]!`, the check reports it as
not decided.

Import `Gamelib.Tactic.Brief.Probe`.

```lean
namespace MapExamples.Probe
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
end MapExamples.Probe
```

1. Write all samples in the definition of the brief.
2. List definitions with settings of the test, such as the number of runs, in `tools`. A test with zero runs fails for no
   useful reason.
3. If a sample needs a special change, such as a lock that disappears, write its statement about a broken version in
   `broken`. The check fails if the broken version passes too.
4. If nothing can break a sample, remove it. Name it in `fixed` only for a good reason.

A sample that fails once can still be weak. The check does not judge whether a limit is the right one.
