import VersoManual
import Gamelib.World
import Gamelib.World.Rules.MatterBlocks
import Gamelib.World.Rules.MatterCells
import Gamelib.World.Rules.MatterCraft
import Gamelib.World.Rules.MatterGrow
import Gamelib.World.Rules.MatterHands
import Gamelib.World.Rules.MatterJoints
import Gamelib.World.Rules.MatterLogic

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Add things to use and build" =>
%%%
tag := "world-matter"
%%%

These rules are about matter: loads, goods, machines, doors, ropes, blocks, water and fire. A rule looks at stats and never at the name of a kind, so a horse with the stat `lift` can carry a crate too. Put the blocks of this chapter into one file.

# Carry and throw
%%%
tag := "matter-hands"
%%%

{name Gamelib.World.Matter.carry}`carry` carries out `take`, `put`, `hand` and `throw`. The stat `lift` is the greatest mass that somebody can lift.

Import `Gamelib.World`, `Gamelib.World.Rules.MatterBlocks`, `Gamelib.World.Rules.MatterCells`, `Gamelib.World.Rules.MatterCraft`, `Gamelib.World.Rules.MatterGrow`, `Gamelib.World.Rules.MatterHands`, `Gamelib.World.Rules.MatterJoints`, `Gamelib.World.Rules.MatterLogic`.

```lean
namespace Things
open Gamelib Gamelib.World Gamelib.World.Rules Gamelib.World.Matter
open Blockout (Vec)

def block (name : String) (at_ size : Vec) (mass : Float := 0) : Thing := {
  name, mass, frame := {at_}, parts := #[{shape := .box size}]}
def floor : Thing := block "floor" ⟨0,0,-0.5⟩ ⟨50,50,1⟩
def person (name : String) (at_ : Vec) (goods : List (String × Nat) := []) : Thing where
  name
  goods
  mass := 70
  upright := true
  legs := 0.4
  parts := #[{shape := .capsule 0.3 1.4, grip := 0}]
  frame := {at_}
  stats := [("walk",4),("lift",30),("toss",10),("dig",20)]
  meters := [("health",⟨100,100,0⟩)]
def room (things : Array Thing) : World := {things := #[person "ann" ⟨0,0,1.1⟩, floor] ++ things}

/-- Orders of the first thing. `script` gives them once, and `hold` gives them in each tick. -/
def script (l : List (Float × Order)) : Rule Unit := .of "script" fun w =>
  (l.filter fun (t,_) => w.time ≤ t && t < w.time + w.tick).toArray.map fun (_,o) => .order o
def hold (o : Order) (from_ : Float := 0) : Rule Unit :=
  .of s!"hold {o.verb}" fun w => if from_ ≤ w.time then #[.order o] else #[]
def has (w : World) (name : String) : Thing := ((w.find? name).bind w.thing?).getD {name}
def count (l : Array (Float × Event)) (kind : String) : Nat := l.countP (·.2.kind == kind)

def crate (mass : Float) : Thing := block "crate" ⟨1,0,0.25⟩ ⟨0.5,0.5,0.5⟩ mass
def throw_ := walk ++ carry ++ script [
  (0.5,{who := 0, verb := "take", target := some 2}),(1,{who := 0, verb := "throw", aim := ⟨1,0,0.5⟩})]
#guard (has (run throw_ (room #[crate 10]) 120) "crate").at_.x > 5
-- A crate above the limit stays, and an event tells it.
#guard count (record throw_ (room #[crate 31]) 120).2 "refused" > 0
```

# Make goods in machines
%%%
tag := "matter-craft"
%%%

{name Gamelib.World.Matter.Craft}`Craft` is a recipe with a station and a time. A station with the stat `auto` works alone. {name Gamelib.World.Matter.convey}`convey` moves goods along ties with the name `flow`.

Continue in the same file.

```lean
def recipes : List Craft := [
  {name := "grind", takes := [("corn",1)], gives := [("flour",1)], at_ := "mill", seconds := 1},
  {name := "bake", takes := [("flour",2)], gives := [("bread",1)], at_ := "oven", seconds := 2}]
def bakery (corn : Nat) : World := {things := #[
  {block "mill" {} ⟨1,1,1⟩ with
    goods := [("corn",corn)], stats := [("mill",1),("auto",1),("belt",4)], ties := [(1,"flow",1)]},
  {block "oven" ⟨2,0,0⟩ ⟨1,1,1⟩ with stats := [("oven",1),("auto",1)], facts := [("wants","flour")]}]}
def baked (corn : Nat) := run (craft recipes ++ convey) (bakery corn) 800
#guard (has (baked 7) "oven").count "bread" == 3
#guard (has (baked 1) "oven").count "bread" == 0
```

# Connect doors and levers
%%%
tag := "matter-logic"
%%%

Write the condition of a door in its fact `logic`. The text can name things that are on, and meters and times. {name Gamelib.World.Matter.plates}`plates` and {name Gamelib.World.Matter.switches}`switches` turn things on.

Continue in the same file.

```lean
def vault (load : Float) : World := room #[
  {block "door" ⟨3,0,1⟩ ⟨0.2,3,2⟩ with
    stats := [("door",1),("slidez",2.1)], facts := [("logic","plate & time > 1")]},
  {block "plate" ⟨0,3,0.05⟩ ⟨1,1,0.1⟩ with stats := [("plate",50)]},
  block "load" ⟨0,3,0.6⟩ ⟨1,1,1⟩ load]
def enter := walk ++ plates ++ logic ++ doors ++
  hold {who := 0, verb := "go", aim := ⟨1,0,0⟩} 3
-- The plate needs 50 kilograms.
#guard (has (run enter (vault 60) 200) "ann").at_.x > 4
#guard (has (run enter (vault 20) 200) "ann").at_.x < 3
```

# Join bodies and break them
%%%
tag := "matter-joints"
%%%

{name Gamelib.World.Matter.Joint}`Joint` connects two bodies as a rope, a weld or a hinge with a motor. A weld breaks above its strength. {name Gamelib.World.Matter.support}`support` lets blocks fall that nothing holds.

Continue in the same file.

```lean
def glue : List Joint := [{name := "weld", kind := .weld, strength := 2000}]
def beam (n : Nat) : World := {things := #[block "wall" ⟨0,0,5⟩ ⟨0.5,0.5,0.5⟩] ++
  ((Array.range n).map fun k =>
    {block s!"{k+1}" ⟨0.55*(k.toFloat+1),0,5⟩ ⟨0.5,0.5,0.5⟩ 10 with ties := [(k,"weld",1)]})}
-- A beam of three blocks holds. A beam of five blocks breaks.
#guard count (record (joints glue) (beam 3) 80).2 "broke" == 0
#guard count (record (joints glue) (beam 5) 80).2 "broke" == 1
```

# Let water and fire flow
%%%
tag := "matter-cells"
%%%

{name Gamelib.World.Matter.cells}`cells` fills a part of the world with small cells of rock, sand, water or flame. The world sees the liquids as areas, so {name Gamelib.World.Rules.fluid}`fluid` carries a swimmer in them. {name Gamelib.World.Matter.Reaction}`Reaction` tells what becomes what.

Continue in the same file.

```lean
def stuffs : Array Stuff := #[
  {name := "air", phase := .gas, density := 1.2},
  {name := "rock", phase := .solid, density := 2500},
  {name := "oil", phase := .liquid, density := 800, area := "oil"},
  {name := "flame", phase := .liquid, density := 790, area := "fire"}]
def changes : List Reaction := [
  {kind := "oil", into := "flame", beside := some "flame", chance := 0.5},
  {kind := "flame", into := "air", after := 20}]
def lamp (spark : String) : Land := {
  law := Law.make 10 3 4 stuffs changes
  reactions := changes
  start := fun x _ z =>
    if z = 0 then "rock" else if z = 1 then if x = 0 then spark else "oil" else "air"}
def amount (w : World) (kind : String) : Float :=
  (w.areas.filter (·.kind == kind)).foldl (fun s a => s + a.size.x*a.size.y*a.size.z) 0

-- The fire eats the oil. Without the spark all 30 cells of oil stay.
#guard amount (run (cells (lamp "flame")) {} 300) "oil" == 0
#guard amount (run (cells (lamp "oil")) {} 300) "oil" == 30
-- This proof covers each land and each step: the flow loses no cell.
example (l : Law) (now shut awake : Array Nat) (time k : Nat) :
    (flow l now shut awake time).1.cells.1.count k = now.count k := flow_count ..
```

# Grow plants
%%%
tag := "matter-grow"
%%%

{name Gamelib.World.Matter.Grower}`Grower` is a plant or an animal with its needs, its time and its harvest. Other rules, such as rain or a bucket, fill the meters that it needs.

Continue in the same file.

```lean
def corn : Grower := {
  name := "corn", seconds := 5, needs := [("wet",0.1,0.02)], patience := 4, gives := [("grain",2)]}
def sprout (wet : Float) : Thing := {block "sprout" ⟨0.8,0,0.3⟩ ⟨0.2,0.2,0.6⟩ with
  facts := [("grows","corn")], meters := [("wet",⟨wet,1,0⟩)]}
def season (wet : Float) :=
  record (grow [corn] ++ hold {who := 0, verb := "reap", target := some 2} 7) (room #[sprout wet]) 400
#guard (has (season 1).1 "ann").count "grain" == 2
#guard (has (season 0).1 "ann").count "grain" == 0 && count (season 0).2 "withered" == 1
end Things
```
