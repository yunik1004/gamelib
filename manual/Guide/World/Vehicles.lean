import VersoManual
import Gamelib.World
import Gamelib.World.Rules.VehiclesDamage
import Gamelib.World.Rules.VehiclesDrivers
import Gamelib.World.Rules.VehiclesFoils
import Gamelib.World.Rules.VehiclesHull
import Gamelib.World.Rules.VehiclesMotors
import Gamelib.World.Rules.VehiclesPilots
import Gamelib.World.Rules.VehiclesPlans
import Gamelib.World.Rules.VehiclesRace
import Gamelib.World.Rules.VehiclesSpace
import Gamelib.World.Rules.VehiclesWheels

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Add vehicles" =>
%%%
tag := "world-vehicles"
%%%

A vehicle is a body with parts that push: wheels, wings, propellers, rockets or sails. Choose the parts by stats. The rules give forces, and the world moves the body. {ref "world-ship"}[A simple ship] needs only an engine and a rudder. {name Gamelib.World.Rules.ride}`ride` lets people get on and steer.

Put the blocks of this chapter into one file.

# Drive a car
%%%
tag := "vehicle-car"
%%%

{name Gamelib.World.Rules.Vehicles.Wheels}`Wheels` holds the mounts, the engine and the brakes of a kind of car. Tires slip, and each ground has its own grip. {name Gamelib.World.Rules.Vehicles.impacts}`impacts` makes crashes hurt.

Import `Gamelib.World`, `Gamelib.World.Rules.VehiclesDamage`, `Gamelib.World.Rules.VehiclesDrivers`, `Gamelib.World.Rules.VehiclesFoils`, `Gamelib.World.Rules.VehiclesHull`, `Gamelib.World.Rules.VehiclesMotors`, `Gamelib.World.Rules.VehiclesPilots`, `Gamelib.World.Rules.VehiclesPlans`, `Gamelib.World.Rules.VehiclesRace`, `Gamelib.World.Rules.VehiclesSpace`, `Gamelib.World.Rules.VehiclesWheels`.

```lean
namespace Rides
open Gamelib Gamelib.World Gamelib.World.Rules Gamelib.World.Rules.Vehicles
open Blockout (Vec Frame)

def block (name : String) (at_ size : Vec) (mass : Float := 0) : Thing := {
  name, mass, frame := {at_}, parts := #[{shape := .box size}]}
def floor (grip : Float := 1) : Thing := {block "floor" {} {} with
  parts := #[{shape := .box ⟨2000,2000,1⟩, frame := {at_ := ⟨0,0,-0.5⟩}, grip}]}
/-- Orders of the first thing with an amount, from a second to another one. -/
def script (l : List (Float × Float × Order)) : Rule Unit := .of "script" fun w =>
  (l.filter fun (a,b,_) => a ≤ w.time && w.time < b).toArray.map fun (_,_,o) => .order o
def lever (verb : String) (amount : Float) : Order := {who := 0, verb, amount}
def one (w : World) (i : Id := 0) : Thing := w.things.getD i default

def car : Thing := {block "car" ⟨0,0,0.6⟩ ⟨4,1.7,0.6⟩ 1200 with
  stats := [("car",1),("brittle",5),("tough",4)], meters := [("health",⟨100,100,0⟩)]}
def carSet : Wheels := {stat := "car", mounts := fourWheels 2.5 1.6 (-0.1) 0.5 1200, aids := 1}
def drive (l : List (Float × Float × Order)) := wheels [carSet] ++ impacts ++ script l

-- The car drives for seven seconds and stops.
def trip := run (drive [(1,8,lever "gas" 1),(8,14,lever "brake" 1)]) {things := #[car,floor]} 560
#guard (one trip).at_.x > 100 && (one trip).velocity.length < 0.1
-- On ice the way of the brake is longer.
def stop (grip : Float) : Float := (one (run (drive [(0,9,lever "brake" 1)])
  {things := #[{car with velocity := ⟨20,0,0⟩}, floor grip]} 200)).at_.x
#guard stop 1 + 20 < stop 0.2
-- A fast crash hurts.
def crash (speed : Float) : Float := (one (run (drive [])
  {things := #[{car with velocity := ⟨speed,0,0⟩}, floor, block "wall" ⟨9,0,1⟩ ⟨1,9,4⟩]} 60)).level "health"
#guard crash 20 < 60 && crash 2 == 100
```

# Race through gates
%%%
tag := "vehicle-race"
%%%

{name Gamelib.World.Rules.Vehicles.race}`race` counts gates and laps of anything that moves, also of runners and ships. {name Gamelib.World.Rules.Vehicles.racers}`racers` drives the cars of the computer. {name Gamelib.World.Rules.Vehicles.Book}`Book` plans the stops for tires and fuel.

Continue in the same file.

```lean
def gate (n : Nat) (x y heading : Float) : Thing where
  name := s!"gate {n}"
  solid := false
  frame := {({} : Frame).turn {} ⟨0,0,1⟩ heading with at_ := ⟨x,y,1⟩}
  parts := #[{shape := .box ⟨0.5,16,8⟩}]
  facts := [("course","ring")]
  stats := [("gate",n.toFloat)]
def racer (mind : String) (x y : Float) : Thing := {car with
  name := mind, frame := {at_ := ⟨x,y,0.6⟩}, facts := [("course","ring"),("mind",mind)]}
def ring : World := {things := #[racer "good" (-56) 2, racer "slow" (-62) (-2), floor,
  gate 1 60 0 0, gate 2 100 40 90, gate 3 60 80 180,
  gate 4 (-60) 80 180, gate 5 (-100) 40 (-90), gate 6 (-60) 0 0]}
def cup := wheels [carSet] ++ race {laps := 2, start := 1} ++
  racers [{name := "good"},{name := "slow", trust := 0.5, wobble := 4}]
def finish := (record cup ring 3200).2.toList.filter (·.2.kind == "finish")
#guard finish.map (·.2.who) == [some 0,some 1]

def book : Book := {lap := 90, tires := [
  {name := "soft", wear := [(0,0),(10,1),(20,4)], most := 25},
  {name := "hard", dry := 0.8, wear := [(0,0),(40,2)]}]}
-- A short race needs no stop, and a long one does.
#guard (book.plan 10).any (·.stints == [("soft",10)])
#guard (book.plan 60).any (1 < ·.stints.length)
```

# Fly an aircraft
%%%
tag := "vehicle-aircraft"
%%%

{name Gamelib.World.Rules.Vehicles.foils}`foils` gives the forces of wings, tails, rudders and keels. They need an area with a density, so nothing flies without air. {name Gamelib.World.Rules.Vehicles.fly}`fly` is an autopilot: give it the order `go` with a direction, or `land` with a strip as the target.

Continue in the same file.

```lean
def air : Area where
  name := "air"
  kind := "air"
  at_ := ⟨0,0,2000⟩
  size := ⟨100000,100000,4200⟩
  density := 1.2
  drag := 0.3
def plane_ : Thing where
  name := "plane"
  mass := 1000
  frame := {at_ := ⟨0,0,500⟩}
  velocity := ⟨45,0,0⟩
  parts := #[{shape := .box ⟨7,1.2,1.2⟩},{shape := .box ⟨1.5,10,0.2⟩}]
  stats := [("plane",1)]
def flight :=
  foils [{stat := "plane", foils := plane 10 15 4.5 3 1.6, body := ⟨0.35,4,5⟩, span := 10}] ++
  motors [("plane",#[{at_ := ⟨2,0,0⟩, power := 120000, disk := 2.8, quality := 0.75}])] ++
  fly [{stat := "plane"}]
def north : Rule Unit := script [(0,30,{who := 0, verb := "go", aim := ⟨0,0.8,0⟩})]

def flown := one (run (flight ++ north) {things := #[plane_], areas := #[air]} 800)
#guard flown.at_.y > 300 && (flown.at_.z - 500).abs < 30 && flown.velocity.x.abs < 5
-- Without air the same aircraft falls.
#guard (one (run (flight ++ north) {things := #[plane_]} 200)).at_.z < 400
```

# Flood and sink a hull
%%%
tag := "vehicle-hull"
%%%

{name Gamelib.World.Rules.Vehicles.leaks}`leaks` lets water through holes from room to room. The weight of the water moves the hull, and {name Gamelib.World.Rules.fluid}`fluid` does the rest. Any rule can make a hole: it raises the meter `hole:ROOM`.

Continue in the same file.

```lean
def sea : Area where
  name := "sea"
  kind := "water"
  at_ := ⟨0,0,-100⟩
  size := ⟨9999,9999,200⟩
  density := 1000
  drag := 0.1
def rooms : List Room := [
  {name := "bow", at_ := ⟨10,0,-1⟩, size := ⟨9,8,4⟩, next := ["mid"]},
  {name := "mid", at_ := ⟨0,0,-1⟩, size := ⟨10,8,4⟩, next := ["bow","aft"]},
  {name := "aft", at_ := ⟨-10,0,-1⟩, size := ⟨9,8,4⟩, next := ["mid"]}]
def hull (pumps : Float) : Thing := {block "hull" {} ⟨30,8,6⟩ 700000 with
  stats := [("hulled",1),("pumps",pumps)]}
def holed (area pumps : Float) : Thing :=
  one (run (fluid ++ leaks [("hulled",rooms)] ++ Rule.of "hole" fun w =>
    if w.steps == 20 then #[.fill 0 "hole:bow" area] else #[])
    {things := #[hull pumps], areas := #[sea]} 800)

-- The bow goes down. Pumps win against a small hole.
#guard (holed 0.5 0).level "water:bow" > 20 && (holed 0.5 0).frame.ex.z < -0.01
#guard (holed 0.02 0.3).level "water:bow" < 0.1
```

# Plan an orbit
%%%
tag := "vehicle-orbit"
%%%

Give the world {name Gamelib.World.wells}`wells` instead of one direction of gravity. {name Gamelib.World.Rules.Vehicles.transfer}`transfer` and {name Gamelib.World.Rules.Vehicles.lambert}`lambert` plan flights between orbits, and {name Gamelib.World.Rules.Vehicles.deltaV}`deltaV` tells what the fuel allows. `mu` is the strength of a planet: the gravity at its surface times the square of its radius.

Continue in the same file.

```lean
def mu : Float := 8e8
def ship : Thing := {block "ship" ⟨0,0,5000⟩ ⟨10,4,4⟩ 10000 with velocity := ⟨circular mu 25000,0,0⟩}
def around : World := run (.of "nothing" fun _ => #[])
  {things := #[ship], wells := [{at_ := ⟨0,0,-20000⟩, radius := 20000, gravity := 2}], gravity := 0} 4000

-- With the speed of a circle the ship keeps its height.
#guard (((one around).at_ - ⟨0,0,-20000⟩).length - 25000).abs < 50
def burn := transfer mu 25000 30000
#guard burn.1 + burn.2.1 < deltaV 3000 10 9
end Rides
```
