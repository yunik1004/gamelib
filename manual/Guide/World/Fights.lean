import VersoManual
import Gamelib.World
import Gamelib.World.Rules.FightArms
import Gamelib.World.Rules.FightDodge
import Gamelib.World.Rules.FightEffect
import Gamelib.World.Rules.FightFrames
import Gamelib.World.Rules.FightGuard
import Gamelib.World.Rules.FightMind
import Gamelib.World.Rules.FightShots
import Gamelib.World.Rules.FightWaves

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Add fights" =>
%%%
tag := "world-fights"
%%%

Write attacks, effects, shots and weapons as data. The rules take all distances from the bodies, so a fight also works on a moving ship, in water and between more than two sides. Put the blocks of this chapter into one file.

# Blows that follow each other
%%%
tag := "fight-blows"
%%%

{name Gamelib.World.Rules.Fight.Attack}`Attack` holds the times, the reach and the harm of a move. `into` names the moves that can follow. {name Gamelib.World.Rules.Fight.Effect}`Effect` is a state with a time, such as a stun or a burn. An attack gives effects by their names.

Import `Gamelib.World`, `Gamelib.World.Rules.FightArms`, `Gamelib.World.Rules.FightDodge`, `Gamelib.World.Rules.FightEffect`, `Gamelib.World.Rules.FightFrames`, `Gamelib.World.Rules.FightGuard`, `Gamelib.World.Rules.FightMind`, `Gamelib.World.Rules.FightShots`, `Gamelib.World.Rules.FightWaves`.

```lean
namespace Fights
open Gamelib Gamelib.World Gamelib.World.Rules Gamelib.World.Rules.Fight
open Blockout (Vec)

def person (name side : String) (at_ : Vec) (stats : List (String × Float) := [])
    (facts : List (String × String) := []) : Thing where
  name
  side
  facts
  kind := "person"
  mass := 70
  upright := true
  legs := 0.4
  parts := #[{shape := .capsule 0.3 1.4, grip := 0}]
  frame := {at_}
  stats := stats ++ [("walk",5),("jump",5)]
  meters := [("health",⟨100,100,0⟩)]
def floor : Thing where
  name := "floor"
  frame := {at_ := ⟨0,0,-0.5⟩}
  parts := #[{shape := .box ⟨60,60,1⟩}]

/-- Orders at fixed times, each with the number of the one who gives it. -/
def script (l : List (Float × Id × String × Vec)) : Rule Unit := .of "script" fun w =>
  (l.filter fun (t,_) => w.time ≤ t && t < w.time + w.tick).toArray.map
    fun (_,who,verb,aim) => .order {who, verb, aim}
def health (w : World) (name : String) : Float :=
  (((w.find? name).bind w.thing?).map (·.level "health")).getD 0
def told (l : Array (Float × Event)) (kind : String) : List String :=
  (l.toList.filter (·.2.kind == kind)).map (·.2.what)
def near (a b : Float) : Bool := (a-b).abs < 0.01
def ahead : Vec := ⟨1,0,0⟩

def stun : Effect := {name := "stun", time := 0.4, soft := true, mods := helpless}
def burn : Effect := {
  name := "burn", time := 2, harm := 2, kind := "fire", every := 0.5, hits := ["flame"]}
def jab : Attack := {
  verb := "hit", name := "jab", amount := 5, reach := 1.2, windup := 0.1, recovery := 0.2
  gives := [("stun",0.4)], into := [{verb := "hit", to := "cross", first := 0.1}]}
def cross : Attack := {
  verb := "hit", name := "cross", opens := false, amount := 8, reach := 1.5
  windup := 0.15, recovery := 0.3}

def duel (apart : Float := 1.2) : World := {things := #[
  person "ann" "red" ⟨0,0,1.1⟩, person "bo" "blue" ⟨apart,0,1.1⟩, floor]}
def base :=
  walk ++ strikes [jab,cross] {buffer := 0.3, harm := #[1,0.8]} ++ effects [stun,burn] ++ mortal

-- The second order comes in time for the link. Later hits of a row do less harm.
def row := record (base ++ script [(0.1,0,"hit",ahead),(0.25,0,"hit",ahead)]) duel 60
#guard told row.2 "landed" == ["jab","cross"]
#guard near (health row.1 "bo") (100 - 5 - 0.8*8)
-- Too late for the link, and too far for a hit.
def slow := record (base ++ script [(0.1,0,"hit",ahead),(0.9,0,"hit",ahead)]) duel 80
#guard told slow.2 "landed" == ["jab","jab"]
#guard told (record (base ++ script [(0.1,0,"hit",ahead)]) (duel 5) 60).2 "landed" == []
```

# Guard, parry and dodge
%%%
tag := "fight-defense"
%%%

{name Gamelib.World.Rules.Fight.guards}`guards` lowers the harm from the front. {name Gamelib.World.Rules.Fight.parries}`parries` and {name Gamelib.World.Rules.Fight.dodges}`dodges` need the right moment. They write stats, and one law for all harm reads these stats. So they also work against attacks that you add later.

Continue in the same file.

```lean
def turn (i : Id) (heading : Float) : Rule Unit :=
  .of s!"turn {i}" fun w => if w.steps == 0 then #[.face i heading] else #[]
def guarding : Rule Unit := .of "guarding" fun _ => #[.order {who := 1, verb := "guard"}]
def struck {σ : Type} (r : Rule σ) (heading : Float) : Float :=
  health (run (base ++ r ++ turn 1 heading ++ script [(0.5,0,"hit",ahead)]) duel 60) "bo"

-- The guard stops most of a blow from the front and nothing from behind.
#guard near (struck (guards ++ guarding) 180) 99 && near (struck (guards ++ guarding) 0) 95
-- A parry works only just before the hit.
def parry (t : Float) := parries ++ (.of "parrying" fun w =>
  if w.time ≤ t && t < w.time + w.tick then #[.order {who := 1, verb := "parry"}] else #[] : Rule Unit)
#guard struck (parry 0.55) 180 == 100 && struck (parry 0.2) 180 == 95
```

# Shots and weapons
%%%
tag := "fight-shots"
%%%

{name Gamelib.World.Rules.Fight.Shot}`Shot` describes what flies: its speed, its drop, its blast or its turn to a target. {name Gamelib.World.Rules.Fight.Weapon}`Weapon` describes the magazine and the rate of fire. A thing owns a weapon as a good, so a shop can sell it.

Continue in the same file.

```lean
def bullet : Shot := {name := "bullet", amount := 10, speed := 100}
def gun : Weapon := {
  name := "gun", shot := "bullet", magazine := 3, every := 0.2, reload := 0.5
  ammo := some "round"}
def wall (x : Float) : Thing := {
  name := "wall", frame := {at_ := ⟨x,0,1⟩}, parts := #[{shape := .box ⟨0.2,4,2⟩}]}
def range (more : List Thing := []) : World := {things := #[
  {person "ann" "red" ⟨0,0,1.1⟩ with goods := [("gun",1),("round",5)]},
  person "bo" "blue" ⟨20,0,1.1⟩, floor] ++ more.toArray}
def trigger : Rule Unit := .of "trigger" fun _ => #[.order {who := 0, verb := "fire", aim := ahead}]
def shoot (w : World) := record (walk ++ shots [bullet] ++ arms [gun] ++ trigger) w 200

-- The magazine starts full, so three rounds and five more hit Bo. A wall stops them all.
#guard (told (shoot range).2 "fire").length == 8 && health (shoot range).1 "bo" == 20
#guard health (shoot (range [wall 10])).1 "bo" == 100
```

# Computer fighters
%%%
tag := "fight-minds"
%%%

{name Gamelib.World.Rules.Fight.Pilot}`Pilot` describes how a computer fighter acts: its moves, its favorite distance and its time of reaction. {name Gamelib.World.Rules.Fight.fighters}`fighters` gives the orders. A thing names its pilot in the fact `mind`. The fighters find ways around walls and stop at cliffs.

Continue in the same file.

```lean
def rush : Pilot := {
  name := "rush", leash := 40, tricks := [{verb := "hit", far := 0.6, row := ["hit"]}]}
def still : Pilot := {name := "still", tricks := []}
def meet (a b : String) : World := {things := #[
  person "ann" "red" ⟨0,0,1.1⟩ [] [("mind",a)],
  person "bo" "blue" ⟨8,0,1.1⟩ [] [("mind",b)], floor]}
def minds := base ++ fighters [rush,still]

-- Ann comes near and wins against somebody who does nothing.
def match_ := run minds (meet "rush" "still") 1200
#guard health match_ "ann" == 100 && health match_ "bo" == 0
```

# Waves and spoils
%%%
tag := "fight-waves"
%%%

{name Gamelib.World.Rules.Fight.waves}`waves` brings things into the world. {name Gamelib.World.Rules.Fight.spoils}`spoils` pays the one who removed a thing. Give `waves` a function for waves without an end.

Continue in the same file.

```lean
def raid : List Raid := [
  {groups := [{thing := person "imp" "imps" {}, count := 3, entry := .around "red" 5}], pause := 1},
  {groups := [{thing := person "ogre" "imps" {}, entry := .around "red" 5}], pause := 1}]
def camp : World := {things := #[person "ann" "red" ⟨0,0,1.1⟩, floor]}
def strong : Attack := {jab with amount := 200, reach := 9, arc := 360}
def days := walk ++ strikes [strong] ++ mortal ++ waves (raid[·]?) ++
  spoils [{kind := "person", goods := [("coin",2,1)]}]
def over := record (days ++ script [(3,0,"hit",ahead),(6,0,"hit",ahead)]) camp 400

-- The second wave comes only after the first one.
#guard (told over.2 "wave").length == 2
#guard ((over.1.thing? 0).map (·.count "coin")) == some 8
#guard (told (record days camp 400).2 "wave").length == 1
```

# Measure moves and ways out
%%%
tag := "fight-measure"
%%%

{name Gamelib.World.Rules.Fight.Bench}`Bench` plays one attack and tells its ticks until the hit and its edge, which is the difference between the moments at which the two fighters are free again. {name Gamelib.World.Rules.Fight.Trial}`Trial` asks whether a body can get through a danger.
Both play your own rules, so the numbers include every effect and every guard.

Continue in the same file.

```lean
def bench := ({rule := base, world := duel, a := 0, b := 1, rival := []} : Bench _)
def press : Order := {who := 0, verb := "hit"}
#guard (bench.row press).met.isSome
#guard (({bench with world := duel 9} : Bench _).row press).met.isNone

/-- Bo strikes to all sides, and Ann has 0.8 seconds to get away. -/
def spin (reach : Float) := ({
  rules := walk ++ strikes [{jab with windup := 0.4, reach, arc := 360}] ++
    script [(0,1,"hit",⟨-1,0,0⟩)]
  world := duel, who := 0, seconds := 0.8} : Trial _)
-- A walk saves Ann from a short reach. Nothing saves her from a long one.
#guard (spin 1.5).flee.passes && !(spin 9).flee.passes
end Fights
```
