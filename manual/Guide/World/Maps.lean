import VersoManual
import Gamelib.World.Map.House
import Gamelib.World.Map.Limits
import Gamelib.World.Map.Run
import Gamelib.World.Rules.PeopleArmies
import Gamelib.World.Rules.PeopleLand
import Gamelib.World.Rules.Walk

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Build and test a map" =>
%%%
tag := "world-maps"
%%%

A map is a part of the world. Its walls, doors and keys are things, and its rooms are areas. So each rule works in it: a fight breaks a door, water fills a cellar, and a ship carries a house.

* A {name Gamelib.World.Map.House}`House` builds rooms with walls, doors and keys.
* {name Gamelib.World.Map.ground}`ground` finds all places that a body can reach, and measures the ways.
* {name Gamelib.World.Map.Run}`Map.Run` plays a map with the real rules and looks for a fast run.
* {name Gamelib.World.Map.Obstacle}`Obstacle` proves that nobody gets past a wall or a gap.
* A {name Gamelib.Continent}`Continent` describes a large land with roads, regions and water.

To find dead ends without any meters, see {ref "maps"}[keys, hints and rounds]. Put all blocks into one file.

# Build a house with a locked door
%%%
tag := "map-house"
%%%

Give each room a corner and a size in meters. Put each door into a wall that two rooms share.
{name Gamelib.World.Map.House.issues}`House.issues` finds doors that no wall holds and rooms that overlap.

Import `Gamelib.World.Map.House`, `Gamelib.World.Map.Run`, `Gamelib.World.Rules.Walk`.

```lean
namespace Maps
open Gamelib Gamelib.World Gamelib.World.Rules Gamelib.World.Map
open Gamelib.World.Rules.Fight (Legs)
open Blockout

def house : House := {
  rooms := [.box "hall" {} ⟨8,6,3⟩, .box "study" ⟨8,0,0⟩ ⟨6,6,3⟩, .box "yard" ⟨8,6,0⟩ ⟨6,6,3⟩]
  doors := [{at_ := ⟨8,3,0⟩}, {at_ := ⟨11,6,0⟩, needs := ["key"]}]
  keys := [⟨"key",⟨10,1,0⟩⟩]}
#guard house.issues == []

-- A body walks on the real floors and stops at the locked door.
#guard house.reached .person "hall" == ["hall","study"]
#guard house.reached .person "hall" ["key"] == ["hall","study","yard"]
-- The links and the walls agree, until a cupboard stands in the door.
#guard house.differs .person "hall" == []
#guard house.differs .person "hall" [] [Solid.box "cupboard" ⟨8.5,3,1⟩ ⟨1,2,2⟩] == ["study"]

/-- Nobody can lose the way to the yard. -/
def safe (h : House) : Bool := match h.areaMap.softlock "hall" (·.place == "yard") 9 with
  | .safe _ => true
  | _ => false
#guard safe house
#guard !safe {house with keys := [⟨"key",⟨10,8,0⟩⟩]}
```

{name Gamelib.World.Map.House.world}`House.world` gives the things and the areas to a game. Add the rules `switches` and `doors` for the locks, and `pickups` for the keys. In the last line the key lies behind its own door.

# Measure ways and views
%%%
tag := "map-ways"
%%%

{name Gamelib.World.Map.ground}`ground` makes a net of places from the real solids and the real body. It changes with each wall, stair and crate.

Continue in the same file.

```lean
def open_ : World := ready (house.world ["key"])
def net : Ground := ground open_ .person [⟨4,3,0⟩]
def marks : List (String × Vec) := house.rooms.map fun r => (r.name,r.middle)

-- Meters from the middle of each room to the next one.
#guard ((net.lengths marks).filter (·.1 == "hall")).map (fun x => (x.2.1,x.2.2.round)) ==
  [("study",7),("yard",12)]
-- Each room sees each other one through the doors. A cupboard in the first door takes the view.
def parts : List (String × List Vec) := house.rooms.map fun r => (r.name,net.inside (r.holds · 0.3))
#guard net.views open_ parts == [("hall","study"),("hall","yard"),("study","yard")]
def shut : World := ready {open_ with
  things := open_.things.push (Solid.box "cupboard" ⟨8.5,3,1.5⟩ ⟨1,2,3⟩)}
#guard net.views shut parts == [("study","yard")]
-- Two sides that run at 5 meters per second see each other after less than one second.
#guard (net.contact? open_ [⟨1,1,0⟩] [⟨13,1,0⟩] 5).any (·.1 < 1)
```

{name Gamelib.World.Map.Ground.missing}`Ground.missing` lists the marks without a way, and {name Gamelib.World.Map.Ground.clue?}`Ground.clue?` tells how large a clue is on the screen. Places stand one meter apart, so a narrow gap can be missing. The check does not judge light or attention.

# Look for a run with the real rules
%%%
tag := "map-run"
%%%

The net sees no ferry and no fall. {name Gamelib.World.Map.Run.best?}`Run.best?` plays the rules of your game and looks for a fast run.

Continue in the same file.

```lean
/-- A runner who can jump five meters far. The feet stand on the ground at `x`. -/
def runner (name : String) (x : Float) : Thing where
  name
  mass := 70
  upright := true
  legs := 0.35
  parts := #[{shape := .capsule 0.35 1.45}]
  frame := {at_ := ⟨x,2,1.075⟩}
  stats := [("walk",5),("jump",5)]
def course (gap : Float) (more : List Thing := []) : World := {things := (runner "ann" 1 ::
  Solid.slab "west" 0 10 0 4 :: Solid.slab "east" (10+gap) (22+gap) 0 4 :: more).toArray}
def tour (w : World) (x : Float) : Run Unit := {rules := walk, start := w, who := 0, goal := ⟨x,2,0⟩}

#guard ((tour (course 3) 21).best?).any fun t => 3 < t.seconds && t.seconds < 5
#guard (tour (course 9) 27).best?.isNone
-- A ferry carries the runner over nine meters.
def ferry : Thing := {Solid.slab "ferry" 10.2 13 0.5 3.5 (-0.4) 0 with
  drive := .path #[{},⟨5.8,0,0⟩] 8}
#guard (tour (course 9 [ferry]) 21).best?.isSome
end Maps
```

A run that it finds is certain. If it finds none, a person can still find one. {name Gamelib.World.Map.crewNeeds}`crewNeeds` tells which players of a crew the goal needs, and {name Gamelib.World.Map.powerNeeds}`powerNeeds` which powers. {name Gamelib.World.Map.unseen}`unseen` looks for a way on which no guard notices the body.

# Prove that nobody gets past an obstacle
%%%
tag := "map-proof"
%%%

{name Gamelib.World.Map.Obstacle.bars}`Obstacle.bars` reads the walls and the speed of the body from the world. Then it searches every movement within these limits, for all orders and every timing.

Import `Gamelib.World.Map.House`, `Gamelib.World.Map.Limits`, `Gamelib.World.Rules.Walk`.

```lean
namespace Barrier
open Gamelib Gamelib.World Gamelib.World.Rules Gamelib.World.Map
open Blockout

def body : Thing where
  name := "ann"
  mass := 70
  upright := true
  legs := 0.35
  parts := #[{shape := .capsule 0.35 1.45}]
  frame := {at_ := ⟨0,0,1.075⟩}
  stats := [("walk",5),("jump",5)]
def bank (name : String) (x0 x1 : Float) : Thing := Solid.slab name x0 x1 (-2) 2 (-3) 0
/-- The far side of a gap of so many meters. -/
def far (gap : Float) : Obstacle Unit := {
  rules := walk, who := 0
  start := {things := #[body, bank "west" (-6) 6, bank "east" (6+gap) (16+gap)]}
  goal := {name := "goal", kind := "goal", at_ := ⟨10+gap,0,1⟩, size := ⟨4,4,3⟩}}
/-- The part of the map that the proof covers, with space on all sides. -/
def view : Region := {low := ⟨-20,0,-3⟩, high := ⟨32,0,7⟩, pit := -2}

#guard (far 13).bars view == .proved
#guard (far 3).bars view != .proved

/-- A wall on flat ground between the body and the goal. -/
def fence (height : Float) : Obstacle Unit := {far 0 with
  start := {things := #[body, bank "ground" (-6) 16, Solid.slab "wall" 6 8 (-2) 2 0 height]}
  goal := {name := "goal", kind := "goal", at_ := ⟨12,0,1⟩, size := ⟨4,4,3⟩}}
#guard (fence 4).bars view == .proved
#guard (fence 1).bars view != .proved
end Barrier
```

{name Gamelib.World.Map.Guarded.never_escapes}`Guarded.never_escapes` proves that no list of orders leads past the obstacle in a game with the guard. The guard sends a body back to the start if it breaks the limits. {name Gamelib.World.Map.Obstacle.barred}`Obstacle.barred` plays random runs and fails if the guard has to act.

An answer other than `proved` does not show a way. The limits are wider than a real jump. This body jumps about five meters far, and the proof needs a gap of 13 meters. Leave space on all sides of the region, because its edge counts as a way out. A door counts as open until you name it in `shut`. Water, wind and other bodies have no limits here, and the answer names them.

# Lay out a large land
%%%
tag := "map-land"
%%%

Describe hills, rivers, roads, regions and places on a plan of meters. The land then becomes things and areas of a world, and people and troops find their ways on the roads.

Import `Gamelib.World.Rules.PeopleArmies`, `Gamelib.World.Rules.PeopleLand`.

```lean
namespace Island
open Gamelib Gamelib.World Gamelib.World.Rules Gamelib.World.Rules.People

def island : Continent where
  land := {
    wide := 2400, deep := 1600
    forms := [.raise (.area [(200,200),(2000,200),(2000,1400),(200,1400)]) 20 5 10]
    covers := [{name := "grass"},{name := "road", walk := 125},{name := "wood", walk := 50}]
    paints := [{cover := "wood", on := some (.ball 600 1000 150)}]
    roads := [{name := "South Road", points := [(400,400),(1900,400)]}]}
  regions := [⟨"West",(600,800),1,""⟩,⟨"East",(1800,800),4,""⟩]
  places := [{name := "harbor", kind := "town", at_ := (400,440)},
    {name := "house", kind := "house", at_ := (1860,440)}]
  start := "harbor"
def land : Continent.World := island.build
def world_ : World := {Land.world land with areas := Land.realms land}

#guard island.land.issues == [] && land.issues == []
#guard Land.realm? world_ ⟨500,900,10⟩ == some "West"
-- The road connects the two places.
def joined : Bool := match world_.find? "harbor", world_.find? "house" with
  | some a, some b => (route world_ a b).isSome
  | _, _ => false
#guard joined
end Island
```

{name Gamelib.World.Rules.People.marches}`marches` carries a troop along the roads. {name Gamelib.World.Rules.People.Land.grounds?}`Land.grounds?` makes areas from woods or swamps, so a rule can slow down a cart there.
