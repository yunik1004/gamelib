import Gamelib.World
import Gamelib.World.Rules.FightArmy
import Gamelib.World.Rules.FightArms
import Gamelib.World.Rules.FightCheck
import Gamelib.World.Rules.FightDodge
import Gamelib.World.Rules.FightEffect
import Gamelib.World.Rules.FightGear
import Gamelib.World.Rules.FightGoal
import Gamelib.World.Rules.FightGrab
import Gamelib.World.Rules.FightGuard
import Gamelib.World.Rules.FightMind
import Gamelib.World.Rules.FightScore
import Gamelib.World.Rules.FightSense
import Gamelib.World.Rules.FightShots
import Gamelib.World.Rules.FightWaves
import Gamelib.World.Rules.Ride
import Gamelib.World.Rules.Strike
import Gamelib.World.Rules.VehiclesDamage
import Gamelib.World.Rules.PeopleWork
import Gamelib.World.Rules.MatterBlocks
import Gamelib.World.Rules.MatterBag
import Gamelib.World.Rules.MatterCraft
import Gamelib.World.Rules.TurnsSkill
import Gamelib.World.Rules.FightFrames
import Gamelib.World.Rules.FightPaths
import Gamelib.World.Rules.FightBody
import Gamelib.World.Rules.FightRelics
import Gamelib.World.Rules.FightFlock

/-! The rules of a fight, each one alone and then all of them beside the first rules of the world: on a ship, in water and with three sides. Every rule also has an input at which it does nothing. -/

open Gamelib Gamelib.World
open Gamelib.World.Rules Gamelib.World.Rules.Fight
open Gamelib.World.Rules.People (Task Unlock tasks unlocks dues)
open Gamelib.World.Rules.Turns (Skill skills)
open Blockout (Vec)

private def person (name side : String) (at_ : Vec) (stats : List (String × Float) := []) (facts : List (String × String) := []) : Thing where
  name := name
  side := side
  facts := facts
  kind := "person"
  mass := 70
  upright := true
  legs := 0.4
  parts := #[{shape := .capsule 0.3 1.4,grip := 0}]
  frame := {at_}
  stats := stats ++ [("walk",5),("jump",5),("swim",2)]
  meters := [("health",⟨100,100,0⟩)]
private def block (name : String) (at_ size : Vec) (mass : Float := 0) : Thing := {name,mass,frame := {at_},parts := #[{shape := .box size}]}
private def edit (w : World) (i : Id) (f : Thing → Thing) : World := {w with things := w.things.modify i f}
private def floor : Thing := block "floor" ⟨0,0,-0.5⟩ ⟨50,50,1⟩
private def starts (w : World) (t : Float) : Bool := (w.time - t).abs < w.tick/2
private def script (l : List (Float × Order)) : Rule Unit := .of "script" fun w =>
  (l.filter fun (t,_) => starts w t).toArray.map fun (_,o) => .order o
private def hold (who : Id) (a b : Float) (o : Order) : Rule Unit := .of s!"hold {who} {o.verb}" fun w => if a ≤ w.time && w.time < b then #[.order {o with who := who}] else #[]
private def face (i : Id) (h : Float) : Rule Unit := .of s!"face {i}" fun w => if w.steps == 0 then #[.face i h] else #[]
private def health (w : World) (name : String) : Float := (((w.find? name).bind w.thing?).map (·.level "health")).getD 0
private def at_ (w : World) (name : String) : Vec := (((w.find? name).bind w.thing?).map (·.at_)).getD {}
private def count (l : Array (Float × Event)) (k : String) := l.countP (·.2.kind == k)

private def told (l : Array (Float × Event)) (k : String) : List (Option Id × Option Id × String) := (l.toList.filter (·.2.kind == k)).map fun (_,e) => (e.who,e.whom,e.what)
private def first? (l : Array (Float × Event)) (k : String) : Option Float := (l.find? (·.2.kind == k)).map (·.1)
private def goods (w : World) (name good : String) : Nat := (((w.find? name).bind w.thing?).map (·.count good)).getD 0
private def near (a b : Float) (by_ : Float := 0.01) : Bool := (a-b).abs < by_

/-! ## Blows, links and rows of hits -/

private def stun : Effect := {name := "stun",time := 0.4,soft := true,mods := helpless}
private def up : Effect := {name := "up",time := 3,soft := true,mods := helpless,lands := some 0.1,next := some "down"}
private def down : Effect := {name := "down",time := 0.5,mods := helpless ++ [("immune",1,1)]}
private def burn : Effect := {name := "burn",time := 2,most := 3,harm := 2,kind := "fire",every := 0.5,hits := ["flame"],areas := ["fire"],cures := ["wet"]}
private def jab : Attack :=
  {verb := "hit",name := "jab",amount := 5,reach := 1.2,windup := 0.1,recovery := 0.2,gives := [("stun",0.4)],into := [{verb := "hit",to := "cross",first := 0.1}],cut := some 0.15}
private def cross : Attack :=
  {verb := "hit",name := "cross",opens := false,amount := 8,reach := 1.5,windup := 0.15,recovery := 0.3,gives := [("stun",0.5)],into := [{verb := "heavy",to := "rise",first := 0.15}]}
private def rise : Attack := {verb := "heavy",name := "rise",opens := false,amount := 10,reach := 1.5,windup := 0.2,recovery := 0.3,lift := 6,gives := [("up",0)]}
private def base := walk ++ strikes [jab,cross,rise] {buffer := 0.3,harm := #[1,0.8,0.6]} ++ effects [stun,up,down,burn] ++ mortal
private def duel (d : Float := 1.2) (sa sb : List (String × Float) := []) : World := {things := #[person "a" "x" ⟨0,0,1.1⟩ sa,person "b" "y" ⟨d,0,1.1⟩ sb,floor]}
private def act (t : Float) (who : Id) (verb : String) (aim : Vec := ⟨1,0,0⟩) : Float × Order := (t,{who,verb,aim})

private def moves (w : World) (ticks : Nat) (l : List (Float × Order)) := record (base ++ script l) w ticks
-- Three orders give three linked moves. Each later hit of a row does less, and the last one throws the target up until it lands.
#guard let (w,l) := moves duel 120 [act 0.1 0 "hit",act 0.25 0 "hit",act 0.5 0 "heavy"]
  (told l "landed").map (·.2.2) == ["jab","cross","rise"] && near (health w "b") (100 - 5 - 6.4 - 6) && (told l "effect").map (·.2.2) == ["stun","up","down"]
#guard let (w,_) := moves duel 50 [act 0.1 0 "hit",act 0.25 0 "hit",act 0.5 0 "heavy"]; 2 < (at_ w "b").z
-- Too late for the link: the move starts anew, the heavy move never starts, and both hits are first ones.
#guard let (w,l) := moves duel 120 [act 0.1 0 "hit",act 0.9 0 "hit",act 1.5 0 "heavy"]
  (told l "landed").map (·.2.2) == ["jab","jab"] && near (health w "b") 90
-- A link with `hit` needs a contact, and land does not count as one.
#guard let (_,l) := moves (duel 5) 60 [act 0.1 0 "hit",act 0.25 0 "hit"]; (told l "swing").map (·.2.2) == ["jab","jab"] && count l "landed" == 0
-- Two bodies at the same distance: the faster move lands, and the stun ends the slow one.
#guard let slow : Attack := {jab with verb := "slow",name := "slow",windup := 0.3}
  let (w,l) := record (strikes [jab,slow] ++ effects [stun] ++ walk ++ script [act 0.1 1 "slow" ⟨-1,0,0⟩,act 0.1 0 "hit"]) duel 60
  health w "a" == 100 && (told l "landed").length == 1
-- The same slow move with armor goes on.
#guard let slow : Attack := {jab with verb := "slow",name := "slow",windup := 0.3,sturdy := true}
  let (w,_) := record (strikes [jab,slow] ++ effects [stun] ++ walk ++ script [act 0.1 1 "slow" ⟨-1,0,0⟩,act 0.1 0 "hit"]) duel 60
  health w "a" == 95 && health w "b" == 95
-- Poise keeps off the stun until it is empty. Then the body is open for a while.
#guard let heavy : Attack := {jab with crush := 30,amount := 10}
  let poised : World := edit duel 1 (fun t => {t with meters := ("poise",⟨50,50,0⟩) :: t.meters,stats := ("shell",0.5) :: t.stats})
  let (w,l) := record (strikes [heavy] ++ effects [stun,{stun with name := "open",time := 2,soft := false,empty := some "poise"}] ++ walk ++
      script [act 0.1 0 "hit",act 0.6 0 "hit",act 1.1 0 "hit"]) poised 60
  (told l "effect").map (·.2.2) == ["stun","open","stun"] && near (health w "b") 80
-- A lane and heights: a low sweep misses a body in the air, and a narrow thrust one at the side.
#guard let sweep : Attack := {jab with heights := some (-1.5,-0.6)}
  let hits (a : Attack) (p : Vec) := count (record (strikes [a] ++ script [act 0 0 "hit"]) {things := #[person "a" "x" ⟨0,0,1.1⟩,person "b" "y" p,floor],gravity := 0} 10).2 "landed"
  [hits sweep ⟨1.2,0,1.1⟩,hits sweep ⟨1.2,0,2.2⟩,hits {jab with width := 0.4} ⟨1.2,0,1.1⟩,hits {jab with width := 0.4} ⟨1,1.1,1.1⟩,hits {jab with arc := 120} ⟨1,1.1,1.1⟩] == [1,0,1,0,1]

-- A blow from behind hurts more. An attack can have a safe time. One order starts another attack in the air.
#guard let play (h : Float) := health (run (strikes [{jab with back := 2}] ++ face 1 h ++ script [act 0.5 0 "hit"]) duel 40) "b"; play 0 == 90 && play 180 == 95
#guard let play (l : Float) := health (run (strikes [jab,{jab with verb := "slow",name := "slow",windup := 0.5,safe := (0,l)}] ++ script [act 0.5 0 "hit",act 0.5 1 "slow" ⟨-1,0,0⟩]) duel 40) "b"
  play 0 == 95 && play 0.3 == 100
#guard let (_,l) := record (walk ++ strikes [{jab with air := some true},{jab with name := "low",air := some false}] ++ script [act 0.5 0 "hit",act 1.2 0 "jump",act 1.35 0 "hit"]) duel 90
  (told l "swing").map (·.2.2) == ["low","jab"]
-- Each lift keeps the body in the air longer, and each one is weaker, so the fourth one brings nothing new.
#guard let time (n : Nat) :=
    let a : Attack := {jab with lift := 5,windup := 0.05,recovery := 0.1,reach := 3,gives := [("up",0)]}
    let hits := script ((List.range n).map fun i => act (0.1 + 0.4*i.toFloat) 0 "hit")
    let (_,l) := record (strikes [a] {lifts := #[1,0.8,0.5,0]} ++ walk ++ effects [up,down] ++ hits) duel 130
    ((l.toList.filter (·.2.what == "down")).head?.map (·.1)).getD 99
  time 1 < time 2 && time 2 < time 3 && near (time 3) (time 4) 0.1

/-! ## Guard, parry and dodge -/

private def guarding := base ++ guards {meter := "breath"} ++ hold 1 0 3 {who := 1,verb := "guard"}
#guard let (w,l) := record (guarding ++ face 1 180 ++ script [act 0.5 0 "hit"]) duel 60; near (health w "b") 99 && count l "guarded" == 1 && count l "effect" == 0
-- From behind, and for a blow that breaks guards, it stops nothing. A low guard stops only blows that allow it.
#guard let (w,l) := record (guarding ++ face 1 0 ++ script [act 0.5 0 "hit"]) duel 60; health w "b" == 95 && count l "guarded" == 0
#guard let play (a : Attack) (what : String) := health (run (strikes [a] ++ guards ++ face 1 180 ++ hold 1 0 3 {who := 1,verb := "guard",what} ++ script [act 0.5 0 "hit"]) duel 60) "b"
  near (play {jab with breaks := true} "") 95 && near (play {jab with stops := ["low"]} "") 95 && near (play {jab with stops := ["low"]} "low") 99
-- A guard without breath gives way.
#guard let tired : World := edit duel 1 (fun t => {t with meters := ("breath",⟨3,10,0⟩) :: t.meters})
  let (w,_) := record (guarding ++ face 1 180 ++ script [act 0.5 0 "hit",act 1.1 0 "hit"]) tired 90; near (health w "b") 94
#guard let play (t : Float) := record (base ++ parries {gives := [("stun",1)]} ++ face 1 180 ++ script [act 0.5 0 "hit",act t 1 "parry" {}]) duel 60
  let ((w,l),(v,m)) := (play 0.55,play 0.2)
  health w "b" == 100 && told l "effect" == [(some 1,some 0,"stun")] && health v "b" == 95 && count m "parried" == 0
#guard let play (t : Float) := record (base ++ dodges {late := 0.2,gives := [("stun",1)]} ++ face 1 180 ++ script [act 0.5 0 "hit",act t 1 "dodge" ⟨0,1,0⟩]) duel 60
  let ((w,l),(v,m)) := (play 0.5,play 0.7)
  health w "b" == 100 && 1.5 < (at_ w "b").y && count l "saved" == 1 && health v "b" == 95 && count m "saved" == 0

/-! ## Grabs -/

private def strong (a b : Float) := duel 1 [("lift",a)] [("lift",b)]
#guard let (w,l) := record (base ++ grabs ++ script [act 0.5 0 "grab",act 1 0 "hurl"]) (strong 80 60) 100; 2 < (at_ w "b").x && count l "thrown" == 1
-- Nobody can lift a body that is far too heavy. A weaker one breaks free later than a strong one.
#guard let (_,l) := record (base ++ grabs ++ script [act 0.5 0 "grab"]) (strong 20 60) 60; count l "grabbed" == 0
#guard let free (b : Float) := first? (record (base ++ grabs ++ script [act 0.5 0 "grab"]) (strong 80 b) 300).2 "freed"
  ((free 160).bind fun x => (free 60).map fun y => x < 2 && 3 < y) == some true && free 0 == none

/-! ## Shots and weapons -/

private def bullet : Shot := {name := "bullet",amount := 10,speed := 100}
private def far (d : Float) (l : List Thing := []) : World := {things := #[person "a" "x" ⟨0,0,1.1⟩ [("gun",1)],person "b" "y" ⟨d,0,1.1⟩,floor] ++ l.toArray}
private def fly (s : Shot) (w : World) (aim : Vec := ⟨1,0,0⟩) (more : List Shot := []) (n : Nat := 120) :=
  record (shots (s :: more) ++ effects [stun,burn] ++ walk ++ mortal ++ script [(0.1,{who := 0,verb := "launch",what := s.name,aim})]) w n
private def left (s : Shot) (w : World) (aim : Vec := ⟨1,0,0⟩) (more : List Shot := []) : Float := health (fly s w aim more).1 "b"
private def wall (x : Float) : Thing := block "wall" ⟨x,0,1⟩ ⟨0.2,4,2⟩
#guard left bullet (far 20) == 90 && left bullet (far 20 [wall 10]) == 100 && near (left {bullet with fades := some (5,20,0.5)} (far 20)) 95 0.2
-- An arrow falls. With the right aim it arrives all the same.
private def arrow : Shot := {bullet with speed := 15,drop := 9.8}
#guard left arrow (far 20) == 100 && left arrow (far 20) (Fight.lead ⟨0,0,1.1⟩ ⟨20,0,1.1⟩ {} 15 9.8) == 90
-- It comes around a wall by a bounce, and by a turn to its target.
private def corner := far 6 [block "w" ⟨3,0,1⟩ ⟨0.2,2,2⟩,block "v" ⟨3,6,1⟩ ⟨9,0.2,2⟩]
#guard left {bullet with speed := 15,bounce := 1} corner ⟨1,1.967,0⟩ == 90 && left {bullet with speed := 15} corner ⟨1,1.967,0⟩ == 100
#guard left {bullet with speed := 15,flight := .homing 180 30} (far 10) ⟨0,1,0⟩ == 90 && left {bullet with speed := 15} (far 10) ⟨0,1,0⟩ == 100
-- A blast hurts less at its border, and a wall keeps it off. Its pieces fly on.
private def ball : Shot := {bullet with speed := 15,blast := 3,harm := 40,edge := 0.5}
#guard let x := left ball (far 10 [wall 11]) ⟨1,0.1,0⟩; 60 < x && x < 80
#guard left ball (far 10 [wall 9]) == 100
#guard left {bullet with speed := 20,life := 0.2,splits := some ("bit",3,10)} (far 10) ⟨1,0,0⟩ [{bullet with name := "bit",amount := 1}] == 99
-- A field of fire gives up to three stacks. A mine waits. A beam passes two bodies. A chain goes on to the next enemy.
#guard let (w,l) := fly {bullet with amount := 1,speed := 0,radius := 3,pulse := 0.5,life := 2,kind := "flame"} (far 2); health w "b" == 100 - 5 - (2 + 4 + 6 + 6 + 6) && count l "effect" == 1
#guard let mine : Shot := {bullet with speed := 0,arms := 0.5,near := 1,blast := 2,harm := 30,life := 20}; left mine (far 1.5) == 70 && left mine (far 4) == 100
#guard (told (fly {bullet with beam := true,life := 0.02,pierce := 1} (far 20 [person "c" "y" ⟨10,0,1.1⟩])).2 "landed").length == 2
#guard (told (fly {bullet with speed := 20,chain := 1} (far 6 [person "c" "y" ⟨6,3,1.1⟩])).2 "landed").map (·.2.1) == [some 1,some 3]
-- In water it is slow, and its own side is safe.
#guard let wet : World := {far 20 with areas := #[{name := "sea",kind := "water",at_ := {},size := ⟨90,90,4⟩,density := 1000,drag := 0.3}]}
  ((first? (fly bullet wet).2 "hit").getD 99) > 1
#guard left bullet (edit (far 20) 1 ({· with side := "x"})) == 100

private def gun : Weapon := {name := "gun",shot := "bullet",magazine := 3,every := 0.2,reload := 0.5,ammo := some "round",kick := 1}
private def loaded (n : Nat) (w : World) : World := edit w 0 (fun t => {t with goods := [("round",n)]})
private def trigger (b : Float) := hold 0 0 b {who := 0,verb := "fire",aim := ⟨1,0,0⟩}
-- Three rounds, a reload, three rounds, a reload with the last two, and then it clicks.
#guard let (w,l) := record (shots [bullet] ++ arms [gun] ++ trigger 9) (loaded 5 (far 20)) 200
  count l "fire" == 8 && count l "reload" == 2 && 0 < count l "dry" && goods w "a" "round" == 0
#guard count (record (arms [{gun with single := true}] ++ trigger 9) (loaded 5 (far 20)) 100).2 "fire" == 1
-- Somebody without the weapon, or stunned, does not fire. A half draw has half the force. Pellets go apart.
#guard count (record (arms [gun] ++ hold 1 0 9 {who := 1,verb := "fire",what := "gun"}) (far 20) 50).2 "fire" == 0
#guard let bow : Weapon := {name := "gun",shot := "bullet",pull := 1}; near (health (run (shots [bullet] ++ arms [bow] ++ trigger 0.5) (far 20) 100) "b") 95 0.6
#guard let many : Weapon := {name := "gun",shot := "bullet",count := 5,fan := 4,single := true}
  let hits (d : Float) := count (record (shots [bullet] ++ arms [many] ++ trigger 1) (far d) 60).2 "landed"; hits 2 == 5 && hits 20 == 1
-- The recoil moves a shooter on ice, and the same one on land much less.
#guard let push (grip : Float) :=
    let shooter := edit (far 20) 0 fun t => {t with stats := ("grip",grip) :: t.stats}
    let w := run (walk ++ arms [{gun with recoil := 140,single := true}] ++ trigger 1) shooter 40
    0 - (at_ w "a").x
  1 < push 0.01 && push 1 < 0.3

/-! ## Effects -/

private def ask (t : Float) (whom : Id) (what : String) (kind : String := "inflict") : Rule Unit := .of s!"ask {t} {what}" fun w =>
  if starts w t then #[.event {kind,whom := some whom,what}] else #[]
-- A wet body takes double harm by a shock. This hit ends the wetness and stops the body. A cure ends a burn, and a resistance keeps it off.
#guard let wet : Effect := {name := "wet",time := 5,mods := [("take:shock",2,0)],broken := ["shock"],next := some "stun"}
  let (w,l) := record (effects [wet,stun] ++ shots [{bullet with kind := "shock"}] ++ ask 0.1 1 "wet" ++
      script [(0.5,{who := 0,verb := "launch",what := "bullet"}),(1.5,{who := 0,verb := "launch",what := "bullet"})]) (far 5) 100
  health w "b" == 70 && (told l "effect").map (·.2.2) == ["wet","stun"]
#guard let play (r : Rule Unit) (w : World) := health (run (effects [burn] ++ ask 0.1 1 "burn" ++ r) w 120) "b"
  play (ask 5 0 "") (far 5) == 92 && play (ask 0.9 1 "burn" "cure") (far 5) == 98 &&
      play (ask 5 0 "") (edit (far 5) 1 (fun t => {t with stats := ("resist:burn",0) :: t.stats})) == 100
-- Nobody walks or strikes during a stun, and a push still moves the body.
#guard let w := run (walk ++ effects [{stun with time := 3}] ++ ask 0 0 "stun" ++ hold 0 0.1 9 {who := 0,verb := "go",aim := ⟨1,0,0⟩}) (far 9) 80; (at_ w "a").x < 0.5

/-! ## Gear, upgrades and auras -/

private def sharp : World := edit duel 0 (fun t => {t with goods := [("edge",3)],stats := ("leech",0.5) :: t.stats,meters := [("health",⟨50,100,0⟩)]})
#guard let w := run (strikes [jab] ++ perks [{good := "edge",stat := "power",times := 2,most := 2}] ++ leech ++ script [act 0.1 0 "hit"]) sharp 20
  health w "b" == 80 && health w "a" == 60
private def wares : List Upgrade := [{good := "one",most := 2,price := [("coin",3)],grows := 2},{good := "two",needs := [("one",2)]},{good := "three",closes := ["one"]}]
private def rich (n : Nat) : World := {things := #[{name := "a",goods := [("coin",n)],stats := [("picks",1)]}]}
private def buy (l : List String) : List (Float × Order) := l.zipIdx.map fun (s,k) => (0.5 + k.toFloat*0.1,{who := 0,verb := "upgrade",what := s})
#guard let w := run (upgrades wares ++ script (buy ["two","one","three","one","one","two"])) (rich 20) 80; [goods w "a" "coin",goods w "a" "one",goods w "a" "two",goods w "a" "three"] == [11,2,1,0]
#guard goods (run (upgrades wares ++ script (buy ["one","one"])) (rich 5) 60) "a" "one" == 1
#guard let w := run (upgrades wares (some 1)) (rich 5) 10; ["one","three"].contains ((((w.thing? 0).bind (·.fact? "offer"))).getD "")
example (u : Upgrade) (t : Thing) (h : u.ready t) : t.count u.good < u.most := by
  simp only [Upgrade.ready,Bool.and_eq_true,decide_eq_true_eq] at h; exact h.1.1
-- Two drums do not add up, and the enemy gets nothing.
#guard let drum (n : String) (y : Float) : Thing := {block n ⟨0,y,1⟩ ⟨0.2,0.2,0.2⟩ with side := "x",stats := [("drum",1)]}
  let w := run (auras [{source := "drum",reach := 5,stat := "power",times := 1.5}]) {things := #[person "a" "x" ⟨0,0,1.1⟩,person "b" "y" ⟨1,0,1.1⟩,drum "d" 2,drum "e" 3]} 3
  w.stat 0 "power" 1 == 1.5 && w.stat 1 "power" 1 == 1
#guard let hurt : World := edit duel 1 (fun t => {t with meters := [("health",⟨50,100,0⟩)]})
  let w := run (strikes [jab] ++ regrow [{meter := "health",gain := 10,wait := 1}] ++ script [act 0.1 0 "hit"]) hurt 88; near (health w "b") 57 0.1

/-! ## Style -/

private def full (v : Float) (t : Thing) : Thing := {t with meters := [("health",⟨v,v,0⟩)]}
private def praised : World := {duel with things := #[{full 100 (person "a" "x" ⟨0,0,1.1⟩) with meters := [("style",⟨0,100,0⟩)]},full 1e6 (person "b" "y" ⟨1.2,0,1.1⟩),floor]}
private def praise (l : List (Float × Order)) :=
  let w := run (base ++ style {ranks := [("good",15)],drain := #[0]} ++ script l) praised 100
  (w.thing? 0).map fun (t : Thing) => (t.level "style",t.fact? "rank")
#guard praise [act 0.1 0 "hit",act 0.25 0 "hit"] == some (20,some "good") && praise [act 0.1 0 "hit",act 0.9 0 "hit",act 1.7 0 "hit"] == some (17.5,some "good") &&
    praise [act 0.1 0 "hit"] == some (10,none)

/-! ## Goals -/

private def head (s : String) : Thing := {name := s}
private def zone : Thing := {name := "zone",parts := #[{shape := .cylinder 0.1 2}],frame := {at_ := ⟨0,0,1⟩},stats := [("capture",3)]}
private def field (l : List Thing) : World := {things := #[floor,zone,head "x",head "y",head "z"] ++ l.toArray}
#guard let (w,l) := record (capture {seconds := 2}) (field [person "a" "x" ⟨1,0,1.1⟩]) 300; told l "captured" == [(some 1,none,"x")] && goods w "x" "point" == 5
-- Two sides block each other, unless they have a pact. A third side drives out the owner first.
#guard let two := [person "a" "x" ⟨1,0,1.1⟩,person "b" "y" ⟨-1,0,1.1⟩]
  let pact : World := {field two with things := (field two).things.modify 2 ({· with ties := [(3,"peace",1)]}) |>.modify 3 ({· with ties := [(2,"peace",1)]})}
  count (record (capture {seconds := 2}) (field two) 300).2 "captured" == 0 && count (record (capture {seconds := 2}) pact 300).2 "captured" == 1
#guard let owned : World := edit (field [person "c" "z" ⟨1,0,1.1⟩]) 1 ({· with side := "x"})
  let (w,l) := record (capture {seconds := 2}) owned 200; (first? l "lost").any (near 2.05) && (w.thing? 1).map (·.side) == some "z"
private def cart : Thing := {person "cart" "x" ⟨0,0,1.1⟩ with stats := [("escort",4),("walk",2)]}
private def plain (l : List Thing) : World := {things := #[floor,head "x",head "y"] ++ l.toArray}
private def path : Escort := {way := #[⟨3,0,0⟩,⟨3,3,0⟩],gates := [0]}
#guard let (w,l) := record (escort path ++ walk) (plain [cart,person "a" "x" ⟨1,2,1.1⟩]) 200; count l "arrived" == 1 && goods w "x" "point" == 2
#guard near (at_ (run (escort path ++ walk) (plain [cart,person "a" "x" ⟨1,2,1.1⟩,person "b" "y" ⟨0,2,1.1⟩]) 200) "cart").x 0 0.1
private def prize : Thing := {block "prize" ⟨5,0,0.2⟩ ⟨0.3,0.3,0.3⟩ 2 with side := "y",stats := [("prize",3)]}
private def nest (s : String) (x : Float) : Thing := {block s!"nest {s}" ⟨x,0,0.1⟩ ⟨1,1,0.2⟩ with side := s,solid := false,stats := [("nest",1.5)]}
private def carry (v : Vec) : Rule Unit := .of "carry" fun w => if w.steps == 1 then #[.kick 7 v] else #[]
#guard let w := run (deliver ++ carry ⟨-6,0,2⟩) (field [nest "x" 0,nest "y" 5,prize]) 200; goods w "x" "point" == 3 && near (at_ w "prize").x 5 0.1
#guard goods (run deliver (field [nest "x" 0,nest "y" 5,prize]) 100) "y" "point" == 0
#guard Ring.at_ 50 [⟨10,10,20,1⟩,⟨5,5,0,3⟩] 15 == (35,1) && Ring.at_ 50 [⟨10,10,20,1⟩,⟨5,5,0,3⟩] 22 == (20,1)
#guard let w := run (closing {} 50 [⟨1,1,5,10⟩]) (field [person "a" "x" ⟨3,0,1.1⟩,person "b" "y" ⟨12,0,1.1⟩]) 160; health w "a" == 100 && near (health w "b") 70 10.1

/-! ## Waves and spoils -/

private def foe (n : String) : Thing := person n "z" ⟨0,0,1.1⟩
private def raid (left : Nat) : List Raid := [{groups := [{thing := (foe "f").grown 2 1,count := 3,entry := .places [⟨3,0,1.1⟩,⟨-3,0,1.1⟩],every := 0.5}],pause := 1},
    {groups := [{thing := foe "g",entry := .around "x" 5}],pause := 1,left}]
private def bit : Thing := {foe "bit" with kind := "bit",side := "",meters := [("health",⟨1e6,1e6,0⟩)]}
private def host : World := {things := #[person "a" "x" ⟨0,0,1.1⟩,floor]}
#guard let (w,l) := record (waves ((raid 3)[·]?) ++ walk ++ mortal ++ spoils [{kind := "person",goods := [("coin",2,1)],births := [(bit,1)]}] ++
    script [(4,{who := 0,verb := "launch",what := "big"})] ++ shots [{name := "big",amount := 500,pierce := 9,radius := 2}]) host 400
  count l "wave" == 2 && count l "slain" == 2 && goods w "a" "coin" == 4 && (w.all.filter fun (_,t) => t.name.startsWith "bit").size == 2
-- The pieces of a thing count for its wave, like the things of the wave themselves. The second wave waits while two of the first one live, and an order brings a wave early.
#guard count (record (waves ((raid 1)[·]?)) host 400).2 "wave" == 1 && (first? (record (waves ((raid 1)[·]?) ++ script [(0.2,{who := 0,verb := "call"})]) host 40).2 "wave").any (near 0.25)

/-! ## Senses -/

private def eyes (i : Id) (cone : Float := 90) (w : World) : World := edit w i (fun t => {t with stats := [("sight",30),("cone",cone),("hearing",1)] ++ t.stats})
private def knows (r : Rule σ) (w : World) (n : Nat := 40) : Bool := ((run (senses {time := 0.5} ++ r) w n).thing? 0).any (1 ≤ ·.tie 1 "notice")
private def quiet : Rule Unit := .of "quiet" fun _ => #[]
-- Somebody far away is noticed only after a while.
#guard knows quiet (eyes 0 90 (far 24)) && !knows quiet (eyes 0 90 (far 24)) 8 && !knows quiet (eyes 0 90 (far 10 [wall 5])) && !knows quiet (eyes 0 90 (far (-10))) &&
    knows quiet (eyes 0 360 (far (-10))) && !knows quiet (far 10)
-- Smoke and a bush hide a body. A shot in the back is heard, and gives a place but no certainty.
#guard !knows quiet {eyes 0 90 (far 10) with areas := #[{name := "s",kind := "smoke",at_ := ⟨5,0,1⟩,size := ⟨2,4,4⟩}]}
#guard !knows quiet (edit (eyes 0 90 (far 10)) 1 (fun t => {t with stats := ("hide",0.2) :: t.stats}))
#guard let heard (d : Float) :=
    let back := edit (eyes 0 90 (far (-d))) 1 fun t => {t with goods := [("gun",1),("round",9)]}
    let w := run (senses ++ arms [gun] ++ hold 1 0 0.1 {who := 1,verb := "fire",what := "gun"}) back 12
    ((w.thing? 0).bind (Fight.sighted? · 1)).map fun (_,p) => (p + ⟨d,0,0⟩).length < 0.4*d
  heard 20 == some true && heard 70 == none

/-! ## Ways -/

private def way (w : World) (to : Vec) (from_ : Vec := {}) : Bool × Nat := let w := w.ready; let (l,ok) := (Fight.legs w 0).way w from_ to; (ok,l.size)
private def maze (gap : Bool) : World := far 8 ([block "w1" ⟨4,0,1.5⟩ ⟨0.3,12,3⟩] ++ if gap then [] else [block "w2" ⟨4,0,1.5⟩ ⟨0.3,50,3⟩])
#guard way (maze true) ⟨8,0,0⟩ == (true,14) && (way (maze false) ⟨8,0,0⟩).1 == false && !(Fight.legs (maze true).ready 0).straight (maze true).ready {} ⟨8,0,0⟩
-- Up a stair, up a ledge that a jump reaches, and not up a higher one.
private def stairs : List Thing := (List.range 10).map fun i => block s!"step {i}" ⟨4+i.toFloat*0.4,0,(i.toFloat+1)*0.1⟩ ⟨0.4,2,(i.toFloat+1)*0.2⟩
private def ledge (h : Float) : Thing := block "ledge" ⟨10,0,h/2⟩ ⟨5,3,h⟩
#guard (way (far 0 (ledge 2 :: stairs)) ⟨10,0,2⟩ ⟨0,5,0⟩).1 && (way (far 0 [ledge 1]) ⟨10,0,1⟩).1 && !(way (far 0 [ledge 2]) ⟨10,0,2⟩).1

/-! ## Computer fighters and turrets -/

private def rush : Pilot := {name := "rush",tricks := [{verb := "hit",far := 0.6,row := ["hit","heavy"]}],leash := 40}
private def kite : Pilot := {name := "kite",tricks := [{verb := "fire",far := 30,speed := 40,hold := 0.3}],plans := [{name := "away",least := 6,most := 14,circle := 0.6}],dodge := 0.8}
private def minds := base ++ guards ++ dodges ++ senses ++ arms [{name := "gun",shot := "bullet",every := 0.4,spread := 1}] ++ shots [{bullet with speed := 40}] ++ fighters [rush,kite] ++ sentries 40
private def led (name : String) (w : World) : World := edit w 0 (fun t => {t with facts := [("mind",name)]})
-- It does not know of somebody behind a wall. A noise tells it, and it finds the way around the wall and uses its row of moves.
#guard let (w,l) := record minds (eyes 0 90 (led "rush" (maze true))) 300; count l "swing" == 0 && near (at_ w "a").x 0
#guard let w := eyes 0 90 (led "rush" (maze true)); let w : World := edit w 0 (fun t => {t with stats := ("hearing",6) :: t.stats})
  let (_,l) := record (minds ++ script [(0.5,{who := 1,verb := "jump"})]) w 600; 3 ≤ count l "landed" && ((told l "swing").map (·.2.2)).contains "rise"
-- It stops at a cliff.
#guard let cliff : World := {things := #[person "a" "x" ⟨0,0,1.1⟩ [] [("mind","rush")],person "b" "y" ⟨12,0,1.1⟩,block "floor" ⟨0,0,-0.5⟩ ⟨8,8,1⟩,block "isle" ⟨12,0,-0.5⟩ ⟨3,3,1⟩]}
  let w := run minds cliff 400; 0.5 < (at_ w "a").z
-- A shooter keeps away from a fighter who wants to come near.
#guard let w : World := led "kite" (far 10); let (w,l) := record minds (edit w 1 (fun t => {t with facts := [("mind","rush")]})) 800
  health w "b" == 0 && count l "incoming" > 5
-- Of six attackers only one strikes at a time, or only two, so there are fewer blows.
private def many (n : Nat) (side : Nat → String) (far : Float) (l : List Thing) : World :=
  {things := l.toArray ++ (Array.range n).map fun i => person s!"g{i}" (side i) ((Vec.heading (360*i.toFloat/n.toFloat)).scale far + ⟨0,0,1.1⟩) [] [("mind","rush")]}
#guard let gang := many 6 (fun _ => "y") 5 [full 1e6 (person "a" "x" ⟨0,0,1.1⟩),floor]
  let swings (n : Nat) := count (record (base ++ fighters [{rush with together := n,tricks := [{verb := "hit",far := 0.6}]}]) gang 600).2 "swing"
  0 < swings 1 && 2*swings 1 < swings 6 && swings 2 < swings 6
private def tower (aims : String) : Thing := {block "tower" ⟨0,0,2⟩ ⟨0.5,0.5,4⟩ with side := "x",upright := true,stats := [("gun",1),("watch",20)],facts := [("aims",aims)]}
#guard let play (aims : String) := told (record (arms [gun] ++ sentries) {things :=
    #[tower aims,person "b" "y" ⟨5,0,1.1⟩,{person "c" "y" ⟨0,9,1.1⟩ with meters := [("health",⟨30,100,0⟩)]},person "d" "y" ⟨30,0,1.1⟩,floor]} 12).2 "fire"
  (play "near").all (·.2.1 == some 1) && (play "weak").all (·.2.1 == some 2) && play "near" != [] && play "weak" != []

/-! ## What the law does for every rule -/

private def raised (w : World) (v : Float) : World := edit w 1 fun t => {t with meters := [("health",⟨v,100,0⟩)]}
-- A chip through a guard never kills, and the same blow without a guard does. A sparing blow never kills.
#guard let play (a : Attack) (heading : Float) := health (run (strikes [a] ++ guards ++ mortal ++ face 1 heading ++ hold 1 0 3 {who := 1,verb := "guard"} ++
    script [act 0.5 0 "hit"]) (raised duel 2) 40) "b"
  play {jab with amount := 20,chips := true} 180 == 1 && play {jab with amount := 20} 180 == 0 && play {jab with amount := 20,chips := true} 0 == 0 && play {jab with amount := 20,spare := true} 0 == 1
-- A blow that no parry turns. The harm of a crash of another rule meets the same guard.
#guard let play (p : Bool) := health (run (strikes [{jab with parry := p}] ++ parries ++ face 1 180 ++ script [act 0.5 0 "hit",act 0.55 1 "parry" {}]) duel 40) "b"; play true == 100 &&
    play false == 95
-- At a wall the attacker moves back, and in the open field it does not.
#guard let play (l : List Thing) := (at_ (run (walk ++ strikes [{jab with corner := 3,knock := 2}] ++ script [act 0.1 0 "hit"]) {things := duel.things ++ l.toArray} 20) "a").x
  play [block "w" ⟨1.8,0,1⟩ ⟨0.2,4,2⟩] < -0.02 && play [] == 0

/-! ## Low bodies and bodies on the floor -/

private def high : Attack := {jab with heights := some (0.35,0.9)}
private def ducks (b : Float) := hold 1 0 b {who := 1,verb := "crouch"}
#guard let play (b : Float) := health (run (walk ++ stances ++ strikes [high] ++ ducks b ++ script [act 0.5 0 "hit"]) duel 40) "b"; play 9 == 100 && play 0 == 95
-- It gets up again to the same height, but not under a low roof.
#guard let roof := block "roof" ⟨1.2,0,1.5⟩ ⟨1,1,0.2⟩
  let play (l : List Thing) (n : Nat) := (at_ (run (walk ++ stances ++ ducks 1) {things := duel.things ++ l.toArray} n) "b").z
  near (play [] 30) 0.75 && near (play [] 60) 1.1 && near (play [roof] 60) 0.75
private def frail (n side : String) (x : Float) : Thing := {person n side ⟨x,0,1.1⟩ [("downs",1)] with meters := [("health",⟨5,100,0⟩)]}
private def fallen (x : Float) : World := {things := #[person "a" "x" ⟨0,0,1.1⟩,frail "b" "y" 1.2,person "c" "y" ⟨x,0,1.1⟩,floor]}
private def floored := walk ++ strikes [jab] ++ downs {time := 2,help := 1} ++ stances [{verb := "lie",tall := 0.3}] ++ mortal "blood" ++ script [act 0.1 0 "hit"]
-- A friend near by helps it up. Too far away it dies, and without a friend it dies at once.
#guard let (w,l) := record (floored ++ hold 2 0.5 9 {who := 2,verb := "help",target := some 1}) (fallen 2.5) 160; count l "downed" == 1 && count l "revived" == 1 && near (health w "b") 30 0.1 &&
    near (at_ w "b").z 1.1
#guard let end_ (x : Float) := first? (record (floored ++ hold 2 0.5 9 {who := 2,verb := "help",target := some 1}) (fallen x) 160).2 "gone"; near ((end_ 9).getD 0) 2.3 0.2 && (end_ 2.5).isNone
#guard let w : World := {things := #[person "a" "x" ⟨0,0,1.1⟩,frail "b" "y" 1.2,floor]}; ((first? (record floored w 60).2 "gone").getD 9) < 0.5
-- A computer player comes and helps.
#guard let w : World := {fallen 8 with things := (fallen 8).things.modify 2 fun t => {t with facts := [("mind","medic")]}}
  count (record (floored ++ fighters [{name := "medic",tricks := [],helps := 20,view := 0}]) w 200).2 "revived" == 1

/-! ## More shots, weapons that wear out, bombs -/

-- Two shots meet and both are gone. A stronger one goes on. Shots without `clash` pass.
#guard let play (a b : Float) := record (shots [{bullet with name := "p",speed := 10,clash := a},{bullet with name := "q",speed := 10,clash := b}] ++
    script [(0,{who := 0,verb := "launch",what := "p",aim := ⟨1,0,0⟩,amount := 1}),(0,{who := 1,verb := "launch",what := "q",aim := ⟨-1,0,0⟩,amount := 1})]) (far 10) 60
  let harm (x : World × Array (Float × Event)) := (health x.1 "a",health x.1 "b",count x.2 "clash")
  harm (play 1 1) == (100,100,1) && harm (play 2 1) == (100,90,1) && harm (play 0 1) == (90,90,0)
-- A ball around its owner hits who stands on its circle. An axe comes back and hits twice, and a straight one once.
#guard let orb (d : Float) := left {bullet with speed := 0,flight := .orbit d 360,life := 2,radius := 0.3,pulse := 5} (far 2); orb 2 == 90 && orb 4 == 100
#guard let axe (c : Course) := count (fly {bullet with speed := 20,flight := c,life := 2,pulse := 0.3,radius := 0.2} (far 6)).2 "landed"; axe .returns == 2 && axe .free == 1
private def tools : List Matter.Good := [{name := "gun",slot := "hand",uses := 3,tires := ["fire"]},{name := "club",slot := "hand",uses := 2,tires := ["swing"]}]
private def armed (g : String) (w : World) : World := edit w 0 fun t => {t with stats := [],goods := [(g,1)],facts := [("worn:hand",g)]}
-- The rule for goods breaks a gun after three shots and a club after two swings. The rules for fights know nothing of it.
#guard let (w,l) := record (shots [bullet] ++ arms [{name := "gun",shot := "bullet",every := 0.2}] ++ Matter.wear tools ++ trigger 9) (armed "gun" (far 20)) 200; count l "fire" ≤ 4 &&
    3 ≤ count l "fire" && count l "broke" == 1 && goods w "a" "gun" == 0
#guard let play (g : String) := count (record (strikes [{jab with needs := some "club"}] ++ Matter.wear tools ++ hold 0 0 9 (act 0 0 "hit").2) (armed g duel) 200).2 "swing"; play "club" == 2 &&
    play "gun" == 0
-- Plant a bomb and defuse it, with the rule for long tasks. Who goes away or is stunned does not finish. The bomb is an effect of the place.
private def sapper : List Task := [{name := "plant",seconds := 1,place := "site",does := fun _ i j => [.event {kind := "inflict",who := some i,whom := j,what := "bomb"}]},
  {name := "defuse",seconds := 1,place := "site",does := fun _ _ j => [.event {kind := "cure",whom := j,what := "bomb"}]}]
private def site : World := {things := #[person "a" "x" ⟨0,0,1.1⟩,person "b" "y" ⟨2,0,1.1⟩,{block "spot" ⟨1,0,0.1⟩ ⟨0.2,0.2,0.2⟩ with stats := [("site",1)]},floor]}
private def bombs (l : List (Float × Order)) := record (walk ++ tasks sapper ++ effects [stun,{name := "bomb",time := 3,sends := ["boom"]}] ++
    shots [{name := "boom",speed := 0,life := 0.05,blast := 5,harm := 60,friendly := true}] ++ script l) site 260
#guard let plant := (0.1,({who := 0,verb := "do",what := "plant",target := some 2} : Order)); let defuse := (2.0,({who := 1,verb := "do",what := "defuse",target := some 2} : Order))
  let hurt (l : List (Float × Order)) := count (bombs l).2 "burst"; hurt [plant] == 1 && hurt [plant,defuse] == 0 && hurt [plant,(0.5,{who := 0,verb := "stop"})] == 0

/-! ## Towers, ways and lives -/

private def keep (x : Float) : Thing := {block "core" ⟨x,0,0.5⟩ ⟨0.5,0.5,1⟩ with side := "x",stats := [("core",1)],meters := [("lives",⟨2,2,0⟩)]}
private def creep (n : String) (x y : Float) : Thing := {person n "y" ⟨x,y,1.1⟩ [("leak",1)] [("mind","creep")] with kind := "creep"}
private def creeps : Pilot := {name := "creep",tricks := [],patrol := [⟨8,0,1.1⟩],stroll := 1,view := 0}
#guard let (w,l) := record (walk ++ breach ++ mortal "lives" ++ fighters [creeps]) {things := #[floor,keep 8,creep "a" 0 0,creep "b" (-3) 0]} 200; count l "leaked" == 2 && (w.find? "core").isNone
#guard let (w,l) := record (walk ++ breach ++ fighters [creeps]) {things := #[floor,{keep 8 with side := "y"},creep "a" 0 0]} 100; count l "leaked" == 0 && (w.find? "a").isSome
-- A wall with a gap. Who builds into the gap gets the good back, and a place beside it is fine.
private def lane : World := {things := #[floor,{name := "m",side := "x",upright := true,legs := 0.4,mass := 70,parts := #[{shape := .capsule 0.3 1.4}],frame := {at_ := ⟨2,1,1.1⟩},goods :=
    [("post",3)]},block "w1" ⟨4,13,1.5⟩ ⟨0.3,24,3⟩,block "w2" ⟨4,-13,1.5⟩ ⟨0.3,24,3⟩]}
private def built (aim : Vec) := record (walk ++ Matter.build [("post",block "post" {} ⟨0.9,2,2⟩)] ++ passages [{from_ := {},to := ⟨8,0,0⟩}] ++
    script [(0.5,{who := 1,verb := "build",what := "post",aim})]) lane 60
#guard let (w,l) := built ⟨2,-1,-0.1⟩; count l "built" == 1 && count l "refused" == 1 && goods w "m" "post" == 3 && (w.find? "post").isNone
#guard let (w,l) := built ⟨0,2,-0.1⟩; count l "refused" == 0 && goods w "m" "post" == 2 && (w.find? "post").isSome
-- A tower gets better by the goods of its builder. A part of all its prices comes back.
private def rank_ : List Upgrade := [{good := "star",most := 2,price := [("coin",10)],grows := 2}]
private def yard : World := {things := #[{person "a" "x" ⟨0,0,1.1⟩ with goods := [("coin",50)]},{block "t" ⟨3,0,1⟩ ⟨1,1,2⟩ with side := "x",stats := [("worth:coin",20)]},
    {block "u" ⟨3,5,1⟩ ⟨1,1,2⟩ with side := "y",stats := [("worth:coin",20)]},floor]}
private def order_ (t : Float) (verb what : String) (j : Id) : Float × Order := (t,{who := 0,verb,what,target := some j})
#guard let play (j : Id) := goods (run (upgrades rank_ ++ salvage 0.5 rank_ ++ script [order_ 0.1 "upgrade" "star" j,order_ 0.2 "upgrade" "star" j,order_ 0.5 "salvage" "" j]) yard 40) "a" "coin"
  play 1 == 50 - 10 - 20 + 25 && play 2 == 50 - 10 - 20
-- Each rule of a turret for its choice, and a layer that it cannot reach.
#guard let play (aims : String) (layers : List (String × String) := []) := (told (record (arms [gun] ++ sentries) {things := #[{tower aims with facts := ("aims",aims) :: layers},
      {person "b" "y" ⟨5,0,1.1⟩ with meters := [("health",⟨50,100,0⟩)]},{person "c" "y" ⟨0,9,1.1⟩ with meters := [("health",⟨30,100,0⟩)],facts := [("layer","air")]},person "d" "y" ⟨-12,0,1.1⟩,
          floor,keep 8]} 12).2 "fire").map (·.2.1) |>.eraseDups
  [play "near",play "far",play "strong",play "weak",play "first",play "last",play "far" [("layers","air")]] == [[some 1],[some 3],[some 3],[some 2],[some 1],[some 3],[some 2]]
#guard let pay : List Raid := [{groups := [{thing := foe "f",entry := .places [⟨3,0,1.1⟩]}],pause := 10,pays := [("x","coin",5)],early := [("x","coin",1)]},{groups := [],left := 1}]
  let w : World := {things := #[{name := "x"},floor]}
  goods (run (waves (pay[·]?) ++ script [(1,{who := 0,verb := "call"})]) w 200) "x" "coin" == 13 && goods (run (waves (pay[·]?)) w 200) "x" "coin" == 0

/-! ## Levels, hate, orders for others, slows -/

#guard let w := run (grades (fun k => 10*(k+1)) [("pick",1)]) {things := #[{name := "a",goods := [("xp",35)]},{name := "b",goods := [("xp",9)]}]} 10
  [goods w "a" "level",goods w "a" "pick",goods w "a" "xp",goods w "b" "level"] == [2,2,5,0]
-- Without the good, without the order or without harm these rules change nothing.
#guard let w := run (strikes [jab] ++ perks [{good := "edge",stat := "power",times := 2}] ++ leech ++
    script [act 0.1 0 "hit"]) (edit sharp 0 fun t => {t with goods := [],stats := []}) 20; health w "b" == 95 && health w "a" == 50
private def meters_ (v : Float) (up : Float) : World := {things := #[{person "a" "x" ⟨0,0,up⟩ with meters := [("breath",⟨v,10,0⟩)]},floor]}
private def breath (w : World) : Float := ((w.thing? 0).map (·.level "breath")).getD 0
-- A meter with a need waits for it, and a broken one waits after its end.
#guard let need : List Regrow := [{meter := "breath",gain := 1,needs := some "calm"}]
  let play (stats : List (String × Float)) := breath (run (regrow need) (edit (meters_ 2 1.1) 0 fun t => {t with stats}) 80)
  near (play [("calm",1)]) 4 0.1 && play [] == 2
#guard let empty : Rule Unit := .of "empty" fun w => if w.steps == 0 then #[.fill 0 "breath" (-9)] else #[]
  let play (b : Bool) := breath (run (empty ++ regrow [{meter := "breath",gain := 1,wait := 1,empty := b}]) (meters_ 2 1.1) 80); near (play true) 1 0.1 && near (play false) 2 0.1
-- It goes for the one who did the most harm, and after a taunt for the one who shouted.
private def hated (r : Rule Unit) : List (Option Id) := ((record (base ++ hates ++ fighters [{rush with tricks := [{verb := "hit",far := 0.5}]}] ++ script [act 0.1 2 "hit" ⟨-1,0,0⟩] ++ r)
  {things := #[full 1e4 (person "a" "x" ⟨0,0,1.1⟩ [] [("mind","rush")]),full 1e4 (person "b" "y" ⟨-1.1,0,1.1⟩),full 1e4 (person "c" "y" ⟨1.2,0,1.1⟩ [("threat",10)]),
      floor]} 200).2.toList.filter fun (_,e) => e.kind == "swing" && e.who == some 0).map (·.2.whom)
#guard (hated quiet).getLast? == some (some 2) && (hated (.of "shout" fun w => if w.steps == 60 then #[.event {kind := "taunt",who := some 1,whom := some 0,amount :=
    50}] else #[])).getLast? == some (some 1)
#guard let play (stats : List (String × Float)) := (at_ (run (walk ++ commands ++ fighters [rush] ++ script [(0.1,{who := 1,verb := "command",target := some 0,aim := ⟨6,3,1.1⟩})])
    {things := #[person "a" "x" ⟨0,0,1.1⟩ [] [("mind","rush")],{person "b" "x" ⟨0,-4,1.1⟩ with stats},floor]} 200) "a").x
  near (play [("commands",1)]) 6 1 && near (play []) 0 0.1
-- Three slows together do not go below the floor.
#guard let slow (n : String) : Effect := {name := n,time := 9,mods := [("walk",0.5,0)]}
  let play (floors : List (String × Float)) := (run (effects [slow "p",slow "q",slow "r"] floors ++ ask 0 0 "p" ++ ask 0.1 0 "q" ++
      ask 0.2 0 "r") (far 5) 20).stat 0 "walk"; near (play [("walk",0.3)]) 1.5 && near (play []) 0.625
#guard let play (l : List Thing) := (run (capture {seconds := 2}) (field l) 40).stat 1 "contested"; play [person "a" "x" ⟨1,0,1.1⟩,person "b" "y" ⟨-1,0,1.1⟩] == 1 && play [] == 0
-- Somebody tells a friend near by what it sees.
#guard let play (s : Float) := ((run (senses {shares := s}) (edit (far 10 [person "c" "x" ⟨-3,0,1.1⟩ [("sight",1)]]) 0 fun t => {t with stats :=
    [("sight",30)]}) 60).thing? 3).any (1 ≤ ·.tie 1 "notice"); play 5 && !play 0

-- Two rules for minds side by side each move only their own fighters, and without its rule a fighter stands still.
private def pair (r q : List Pilot) : Bool × Bool :=
  let w : World := {things := #[person "a" "x" ⟨0,0,1.1⟩ [] [("mind","rush")],person "b" "y" ⟨9,0,1.1⟩ [] [("mind","creep")],floor]}
  let v := run (walk ++ fighters r ++ fighters q) w 60
  (1 < (at_ v "a").x,1 < (at_ v "b").y)
#guard let north : Pilot := {creeps with patrol := [⟨9,9,1.1⟩]}
  pair [rush] [north] == (true,true) && pair [rush] [] == (true,false) && pair [] [north] == (false,true)

/-! ## Swimmers, riders and small planets -/

private def lake : List Area := [{name := "sea",kind := "water",at_ := ⟨0,0,-5⟩,size := ⟨200,200,10⟩,density := 1000,drag := 0.3}]
#guard let (_,l) := record (minds ++ fluid) {things := #[person "a" "x" ⟨0,0,0⟩ [] [("mind","rush")],person "b" "y" ⟨8,0,0⟩],areas := lake.toArray} 600; 1 ≤ count l "landed"
-- A rider steers a boat to the enemy by the same orders, and hits from there.
#guard let boat : Thing := {name := "boat",mass := 300,parts := #[{shape := .box ⟨2,1.4,0.6⟩}],frame := {at_ := ⟨0,0,0⟩},stats := [("seats",1),("engine",900),("rudder",300),("draft",0.3)]}
  let w : World := {things := #[boat,{person "a" "x" ⟨0,0,1.2⟩ [] [("mind","rush")] with on := some (0,{at_ := ⟨0,0,1⟩})},person "b" "y" ⟨14,0,0⟩],areas := lake.toArray}
  6 < (at_ (run (minds ++ fluid ++ ride) w 600) "a").x
-- At the side of a small planet blows, throws into the air and dodges follow the ground there.
private def moon : World := {gravity := 0,wells := [{at_ := {},radius := 20}],things := #[person "a" "x" ⟨21.1,0,0⟩,person "b" "y" ⟨21.1,1.2,0⟩,{name := "moon",parts := #[{shape := .ball 20}]}]}
#guard let (w,l) := record (walk ++ strikes [{rise with opens := true}] ++ effects [up,down] ++ script [act 0.5 0 "heavy" ⟨0,1,0⟩]) moon 45; count l "landed" == 1 && 21.6 < (at_ w "b").x
#guard let w := run (walk ++ dodges ++ script [act 0.5 0 "dodge" ⟨0,0,1⟩]) moon 60; 2 < (at_ w "a").z && near (at_ w "a").length 21.1 0.1

/-! ## Frame tables and combos -/

private def bench (l : List Attack) (rival : List Order := []) (c : Combos := {}) :=
  let faced := edit duel 1 fun t => {t with frame := Blockout.Frame.turn t.frame t.at_ Vec.up 180}
  ({rule := walk ++ guards ++ strikes l c ++ effects [stun,up,down],world := faced,a := 0,b := 1,rival} : Fight.Bench _)
private def press (v : String) : String × Order := (v,{who := 0,verb := v,aim := ⟨1,0,0⟩})
-- The jab is good after a hit and bad after a guard without an effect. Out of reach nothing meets.
#guard let hit := (bench [jab]).row (press "hit").2; let stop := (bench [jab] [{who := 1,verb := "guard"}]).row (press "hit").2
  hit.met == some "landed" && stop.met == some "guarded" && 0 < hit.edge && stop.edge < 0 && hit.harm == 5 && near stop.harm 1 && hit.startup == stop.startup && hit.startup < hit.free
#guard let b := bench [jab]; ((({b with world := duel 9} : Fight.Bench _).row (press "hit").2).met) == none && ((bench [jab] [{who := 1,verb := "guard"}]).risky [(press "hit").2] 2).length == 1
-- The search finds the whole row of three moves. Alone, a jab with a short stun is no row, and with a long stun it never ends.
-- The body still flies then, and the search finds that new jabs can keep it in the air.
#guard let x := (bench [jab,cross,rise]).best [press "hit",press "heavy"] 3; x.row == ["hit","hit","heavy"] && near x.harm 23
#guard ((bench [jab,cross,rise]).best [press "hit",press "heavy"] 5).endless && !((bench [jab] [] {harm := #[1,0]}).best [press "heavy"] 3).endless
#guard let solo (time : Float) := (bench [{jab with into := [],gives := [("stun",time)]}]).best [press "hit"] 6; (solo 0.1).row.length == 1 && (solo 2).endless

/-! ## Ways through harm -/

/-- A wall of balls comes, with one gap. -/
private def volley (n gap : Nat) : Rule Unit := .of "volley" fun w => if w.steps != 2 then #[] else (List.range n).toArray.filterMap fun k => if k == gap || k == gap+1 then none else
  some (.spawn {name := s!"ball{k}",mass := 1,solid := false,parts := #[{shape := .ball 0.25}],side := "x",frame := {at_ := ⟨-4,(k.toFloat - n.toFloat/2)*0.5,1.1⟩},stats := [("loose",1)]})
private def thrown : Rule Unit := .of "thrown" fun w => if w.steps != 4 then #[] else w.things.zipIdx.filterMap fun (t,i) =>
  if t.base "loose" == 0 then none else some (.order {who := i,verb := "launch",what := "bullet",aim := ⟨1,0,0⟩,amount := 1})
private def storm (gap : Nat) (speed : Float := 5) :=
  ({rules := walk ++ shots [{bullet with speed := 10,radius := 0.2,life := 2}] ++ volley 24 gap ++ thrown,world := {things := #[person "b" "y" ⟨0,0,1.1⟩ [("walk",speed)],floor]},who := 0,
      seconds := 0.9} : Fight.Trial _)
-- The body reaches the wide gap in time, and the played way hurts nobody. In a closed wall nobody of this speed gets through.
#guard (match (storm 15).flee {far := 3} 0 with | .way _ p => p.any fun (v : Vec) => 1.5 < v.y | _ => false) && ((storm 99).harmed #[]).isSome &&
  match (storm 99 1).flee {} 0 with | .missed t => near t 0.45 | _ => false
private def around (r d : Float) :=
  ({rules := walk ++ dodges ++ strikes [{jab with windup := 0.4,reach := r,arc := 360}] ++ script [act 0 1 "hit" ⟨-1,0,0⟩],world := duel d,who := 0,seconds := 0.8} : Fight.Trial _)
private def sidestep : Check.Choice := .once "dodge" 0.1 #[{who := 0,verb := "dodge",aim := ⟨-1,0,0⟩}]
private def rest_ : Check.Choice := .hold "stand" 0.1 #[]
-- A blow all round: step out of a short one. Nobody is fast enough for the long one, but a dodge at the right moment helps. Without the dodge no row of choices is left.
#guard (around 1.5 1.2).flee.passes && ((around 1.5 1.2).harmed #[]).isSome && ((around 6 1.2).flee {} 0).shuts
#guard let t := around 6 1.2; let l := t.chances sidestep
  (t.dodges [rest_,sidestep]).isSome && (t.weave [rest_]).way.isNone && (t.weave [rest_]).all && 5 ≤ Fight.window l && !l.contains 0

/-! ## Delays and guesses -/
private def rowBench := bench [{jab with gives := [("stun",0.6)]},cross,rise]
#guard rowBench.slack [(press "hit").2,(press "hit").2] == some [20] && ((bench [jab]).slack [(press "heavy").2]).isNone
-- A launcher whose second hit only meets if it comes late
private def safe : Effect := {name := "safe",time := 0.6,mods := [("immune",1,1)]}
private def soon : List Attack := [{jab with into := [],gives := [("stun",1.2),("safe",0)]},{cross with verb := "low",opens := true,into := [],gives := []}]
private def tossed := ({bench [] with rule := walk ++ strikes soon ++ effects [stun,safe]} : Fight.Bench _)
-- The target is safe at first, so only the late blow goes on with the row.
#guard (tossed.best [press "hit",press "low"] 2).row == ["low"] && (tossed.best [press "hit",press "low"] 2 2000 "health" [0,10,20,30]).row == ["hit","low+20"]
private def scripts (who : Id) (x : Float) : List Fight.Script :=
  let o (verb : String) : Order := {who,verb,aim := ⟨x,0,0⟩}
  [.once "blow" (o "hit"),⟨"guard",[(0,0.15,o "guard"),(0.2,0.2,o "hit")]⟩,.once "crush" (o "crush")]
private def guessed := ({rule := walk ++ guards ++ strikes [{jab with windup := 0.08,into := [],recovery := 0.4},
      {jab with verb := "crush",name := "crush",amount := 9,windup := 0.3,breaks := true,into := []}] ++ effects [stun],world := (bench []).world,a := 0,b :=
          1} : Fight.Bench _).guess (scripts 0 1) (scripts 1 (-1)) 1
-- The blow beats the slow one, the slow one breaks the guard, and the guard with an answer beats the blow. So no choice is the best one, and the mix uses all three.
#guard (guessed.rows.map fun i => guessed.columns.map fun j => (guessed.payoff i j).1) == [[0,-4,5],[4,0,-4],[-5,4,0]] && guessed.pureEquilibria.isEmpty &&
  (Lab.shares guessed.rows fun i j => (guessed.payoff i j).1).all fun (_,x) => 1/4 < x

/-! ## Questions for a game -/
private def ambush (time : Float) := ({
  rules := walk ++ dodges ++ strikes [{jab with windup := time,reach := 6,arc := 360}] ++ script [act 0.5 1 "hit" ⟨-1,0,0⟩]
  start := fun _ => duel
  limit := 1.5
  sides := ["x","y"]
  worth := fun w s => health w (if s == "x" then "a" else "b")} : Check.Game _)
private def both_ : List Check.Choice := [rest_,sidestep]
-- With a slow blow the dodge helps. Without time for a reaction nothing does.
#guard ((ambush 0.4).unfair "a" [0] {choices := both_}).isEmpty && (Fight.Unfair.faults ((ambush 0.02).unfair "a" [0] {choices := both_,back := 0.3})).map (·.key) == ["unfair b jab"]
private def ring_ (d : Float) (l : List Attack) := ({
  rules := walk ++ strikes l ++ mortal
  start := fun _ => duel d
  limit := 2
  sides := ["x","y"]
  worth := fun w s => if s == "x" then 100 - health w "b" else 100 - health w "a"} : Check.Game _)
private def pushes (l : List String) : List Check.Choice := l.map fun v => .hold v 0.1 #[{who := 0,verb := v,aim := ⟨1,0,0⟩}]
private def quick : Attack := {jab with into := []}
private def long_ : Attack := {quick with verb := "long",name := "long",reach := 4,amount := 2}
-- The near blow wins every near scene, and a far scene gives the long one its use.
#guard Fight.onlyMove [ring_ 1.2 [quick,long_],ring_ 1.5 [quick,long_]] "a" "x" (pushes ["hit","long"]) == ["hit"] &&
  Fight.onlyMove [ring_ 1.2 [quick,long_],ring_ 4 [quick,long_]] "a" "x" (pushes ["hit","long"]) == [] &&
  Fight.uselessMoves [ring_ 1.2 [quick,{quick with verb := "weak",name := "weak",amount := 1}]] "a" "x" (pushes ["hit","weak"]) == [("weak","hit")]
private def carrying := ({
  rules := walk ++ perks [{good := "boots",stat := "walk",times := 1.5},{good := "charm",stat := "luck",plus := 1}] ++ hold 0 0 9 {who := 0,verb := "go",aim := ⟨1,0,0⟩}
  start := fun _ => far 5
  limit := 1} : Check.Game _)
-- Nothing reads the stat of the charm.
#guard carrying.idle [("boots",carrying.given "a" [("boots",1)]),("charm",carrying.given "a" [("charm",1)])] [0] == ["charm"]
private def good_ : Fight.Arsenal := {attacks := [jab,cross,rise],effects := [stun,up,down,{burn with cures := []}],shots := [bullet],weapons := [gun]}
#guard good_.faults == []
#guard (({good_ with
  attacks := [{jab with into := [{verb := "hit",to := "cros"},{verb := "hit",to := "cross",first := 2}]},cross,rise,{quick with name := "again"},
      {quick with verb := "x",name := "soft",amount := 0,gives := [],frail := true}]
  shots := [bullet,{bullet with name := "seed",splits := some ("seed",2,30)}]
  spoils := [{kind := "slime",births := [({name := "s",kind := "slime"},2)]}]
  raids := [{groups := []}]
  upgrades := [{good := "a",closes := ["b"],needs := [("b",1)]},{good := "b"}]} : Fight.Arsenal).faults.map (·.key)) ==
  ["unknown cros","link jab cross","hidden again","frail soft","harmless soft","endless seed","births slime","empty wave 1","closed a"]

private def unit_ (kind : String) (health : Float) : Thing := {person kind "" ⟨0,0,1.1⟩ [] [("mind","rush")] with kind,meters := [("health",⟨health,health,0⟩)]}
private def trio : List (Thing × Nat) := [(unit_ "strong" 60,10),(unit_ "weak" 20,10),(unit_ "many" 30,5)]
-- For the same price the strong one beats the weak one, and a unit draws against itself.
#guard let r := Fight.counters (base ++ fighters [rush]) {things := #[floor]} trio 20 20; 1/2 < r 0 1 && r 1 0 == 1 - r 0 1 && r 1 2 < 1/2 && r 0 0 == 1/2

/-! ## Armies -/
private def unit (n side kind : String) (x y : Float) (tags : List String := []) : Thing := {person n side ⟨x,y,1.1⟩ (tags.map fun t => (s!"family:{t}",1)) with kind}
private def two : Family := {name := "wood",steps := [(2,[("power",1.5,0)]),(3,[("power",2,0)])]}
private def troop (l : List Thing) : World := {things := l.toArray.push floor}
private def might (w : World) (i : Id) (f : Family := two) : Float := (run (families [f]) w 2).stat i "power" 1
-- Two kinds reach the first step and three the second one. Two of one kind, or a kind of another side, do not count.
#guard
  let a := unit "a" "x" "elf" 0 0 ["wood"]; let b := unit "b" "x" "ent" 2 0 ["wood"]; let c := unit "c" "x" "elf" 4 0 ["wood"]; let d := unit "d" "x" "orc" 6 0
  might (troop [a,b,c,d]) 0 == 1.5 && might (troop [a,b,c,d]) 3 == 1 && might (troop [a,b,c,d]) 3 {two with all := true} == 1.5 && might (troop [a,c,d]) 0 == 1 &&
    might (troop [a,{b with side := "y"}]) 0 == 1 && might (troop [a,b,unit "d" "x" "imp" 6 0 ["wood"]]) 0 == 2
-- Nine become three, and three become one of the third rank with all goods. Two are too few, and an enemy does not count.
#guard
  let l := (List.range 9).map fun k => unit s!"u{k}" "x" "elf" (2*k.toFloat) 0
  let (w,e) := record (unions [{kind := "elf"}]) (troop (l.map fun t => {t with goods := [("gem",1)]})) 12
  let (v,f) := record (unions [{kind := "elf"}]) (troop (l.take 2 ++ [unit "z" "y" "elf" 30 0])) 12
  let all := w.things.filter fun (t : Thing) => !t.gone && t.kind == "elf"
  (told e "joined").length == 4 && all.size == 1 && all.all (fun (t : Thing) => t.base "rank" == 3 && near (t.base "power") 2.25 && near (t.level "health") 324 && t.count "gem" == 9) &&
    (told f "joined").isEmpty && v.all.size == 4
private def pieces : List Ware := [{good := "elf",price := 1},{good := "ent",price := 3,tier := 1},{good := "elf+",of := "elf",price := 3,copies := 3}]
private def stall_ : Stall := {stock := "pool",wares := pieces,odds := #[[1,0],[1,1]],slots := 3,price := [("coin",2)],free := "round"}
private def market (elves ents coins level : Nat) : World :=
  {things := #[{name := "pool",goods := [("elf",elves),("ent",ents)]},{name := "p",stats := [("stall",1)],goods := [("coin",coins),("level",level)]},
      {name := "q",stats := [("stall",1)],goods := [("coin",1),("level",level)]}]}
private def shopped (l : List (Float × Order)) (w : World) := record (stalls stall_ ++ script l) w 60
private def pool (w : World) (g : String) : Nat := w.things.foldl (fun n t => n + t.count g + t.count s!"offer:{g}") 0
-- A unit in an offer is missing in the stock. Somebody without money draws nothing, and nobody buys what is not in the own offer. A unit that comes back is free again.
#guard let (w,e) := shopped [(0.1,{who := 1,verb := "draw"}),(0.2,{who := 2,verb := "draw"}),(0.3,{who := 1,verb := "pick",what := "elf"}),(0.4,{who := 1,verb := "pick",what := "ent"}),
      (0.5,{who := 1,verb := "return",what := "elf"})] (market 10 10 20 0)
  told e "drawn" == [(some 1,none,"")] && told e "refused" == [(some 2,none,""),(some 1,none,"ent")] && goods w "pool" "elf" == 8 && goods w "p" "offer:elf" == 2 && goods w "p" "coin" == 18 &&
    pool w "elf" == 10 && pool w "ent" == 10
-- A higher level offers better goods, an empty stock leaves places empty, and a new round brings a free draw.
#guard let once (w : World) := (shopped [(0.1,{who := 1,verb := "draw"})] w).1
  goods (once (market 10 10 20 1)) "p" "offer:ent" == 2 && goods (once (market 1 0 20 0)) "p" "offer:elf" == 1 && goods (once (market 1 0 20 0)) "p" "offer:ent" == 0 &&
    goods (run (stalls stall_ ++ Rule.of "bell" fun w => if w.steps == 3 then #[.event {kind := "round"}] else #[]) (market 9 9 0 0) 9) "q" "offer:elf" == 3
-- Three equal goods become one by a recipe.
private def table_ : Thing := {block "table" ⟨0,3,0.5⟩ ⟨1,1,1⟩ with stats := [("auto",1),("bench",1)],facts := [("recipe","elf+")],goods := [("elf",7)]}
#guard let w := run (Matter.craft [{name := "elf+",takes := [("elf",3)],gives := [("elf+",1)],at_ := "bench",seconds := 0.1}]) (troop [table_]) 120; goods w "table" "elf+" == 2 &&
    goods w "table" "elf" == 1

private def card (n : String) (zone : String) (k : Nat) : Thing := {name := n,kind := "card",side := "x",facts := [("zone",zone)],ties := [(0,"owner",1)],meters := [("place",⟨k.toFloat,99,0⟩)]}
private def plot : Thing := {block "plot" ⟨3,0,0.05⟩ ⟨2,2,0.1⟩ with kind := "plot",side := "x",stats := [("plot",1)]}
private def caller : Thing := {name := "p",side := "x",meters := [("points",⟨0,10,0⟩)]}
private def soldier : Thing := {person "s" "x" {} [("sight",30)] [("mind","rush")] with meters := [("health",⟨30,30,0⟩)]}
/-- The card takes points, an own plot says where, the unit comes after a second, and the next card comes to the hand. -/
private def summon : Skill where
  name := "soldier"
  card := some (.name .it "soldier" &&& .mine "hand")
  target := some (.kind .it "plot" &&& .friend .it .user)
  costs := [.meter .user "points" 3]
  does := [.later 1 [.spawn soldier .target ⟨0,0,1.1⟩],.draw .user 1 (refill := some "grave")]
  into := "grave"
private def lane_ (t : Float) (target : Nat) (n : Nat) := record (base ++ skills [summon] ++ regrow [{meter := "points",gain := 2}] ++
    fighters [{rush with tricks := [{verb := "hit",far := 0.6}]}] ++ senses ++
    script [(t,{who := 0,verb := "soldier",target := some target})])
  {things := #[caller,plot,{person "b" "y" ⟨5,0,1.1⟩ with parts := #[{shape := .capsule 0.3 1.4,grip := 0}]},floor,card "soldier" "hand" 0,card "soldier" "deck" 0,
      {plot with name := "q",side := "y",frame := {at_ := ⟨9,0,0.05⟩}}]} n
#guard let zones (w : World) := (w.things.toList.filter (·.kind == "card")).map (·.fact? "zone")
  let (w,_) := lane_ 2 1 130
  near (at_ w "s").x 3 && zones w == [some "grave",some "hand"] && health (lane_ 2 1 400).1 "b" < 100
-- Too few points, or a plot of the enemy.
#guard told (lane_ 1 1 130).2 "cannot" == [(some 0,some 1,"soldier>cost")] && told (lane_ 2 6 130).2 "cannot" == [(some 0,some 6,"soldier>target")]

/-- A side that digs, buys units, and then goes to war. -/
private def recruit : Unlock := {name := "troop",price := fun _ _ _ => [("coin",10)],most := 99,seconds := 1,does := fun w i => match w.thing? i with
  | some t => [.spawn {unit "u" t.side "troop" 0 0 with frame := {at_ := t.at_ + ⟨0,(if t.at_.x < 0 then 3 else -3),0⟩},facts := [("mind","rush")],stats :=
      [("worth",1),("walk",5),("jump",5),("sight",30)]}]
  | none => []}
private def digger : Unlock := {recruit with name := "digger",price := fun _ _ _ => [("coin",8)],does := fun _ _ => []}
private def wish (u : Unlock) (n : Nat) (units : Bool) : Aim where
  name := u.name
  least := n
  have_ := fun w i => if units then (kindred w i u.name).size else ((w.thing? i).map (·.count u.name)).getD 0
  price := u.price {} 0 0
  orders := fun _ i => #[{who := i,verb := "acquire",what := u.name}]
private def plan_ : Scheme := {name := "grow",steps := [wish digger 3 false],mix := [wish recruit 1 true]}
private def base_ (side : String) (x : Float) (facts : List (String × String)) : Thing :=
  {person s!"{side}0" side ⟨x,0,1.1⟩ [("core",1),("commands",1)] facts with kind := "hall",goods := [("coin",10)],mass := 0}
private def near_ : Pilot := {rush with leash := 10}
private def war_ (facts : List (String × String)) (g : General := {name := "go",attack := 4}) (n : Nat := 3000) :=
  record (base ++ senses ++ fighters [near_] ++ commands ++ unlocks [recruit,digger] ++ planners [plan_] ++ marshals [g] ++
    dues [{name := "income",every := 1,who := fun w i => (w.things[i]?).any (·.kind == "hall"),payer := .nobody,payee := .self,bill := [("coin",1)],per := none},
      {name := "dig",every := 1,who := fun w i => (w.things[i]?).any (·.kind == "hall"),payer := .nobody,payee := .self,bill := [("coin",1)],per := some "digger"}])
    {things := #[base_ "x" (-15) facts,base_ "y" 15 [],floor]} n
-- It buys three diggers first, then troops, and the army wins against a hall without defence. With a goal out of reach the army waits at home, and without a plan nothing happens.
#guard let (w,_) := war_ [("scheme","grow"),("general","go")]; goods w "x0" "digger" == 3 && 4 ≤ (kindred w 0 "troop").size && health w "y0" ≤ 0
#guard let (w,_) := war_ [("scheme","grow"),("general","go")] {name := "go",attack := 40} 1500
  4 ≤ (kindred w 0 "troop").size && health w "y0" == 100 && ((kindred w 0 "troop").all fun i => (w.things[i]?).any (·.at_.x < 0)) &&
      (kindred (war_ [] {name := "go",attack := 4} 600).1 0 "troop").isEmpty

/-! ## Small rules -/
private def flatness (v : Stance) (l : List Thing) := run (walk ++ stances [v] ++ hold 1 0 1 {who := 1,verb := v.verb}) {things := duel.things ++ l.toArray} 30
-- A body that lies is long and low: a shot over its feet meets it, one at the height of a belt does not, and it gets up again.
#guard let over_ (w : World) := (w.ray ⟨1.8,3,0.35⟩ ⟨0,-1,0⟩ 9).map (·.id)
  over_ (flatness {verb := "lie",flat := true} []) == some 1 && over_ (flatness {verb := "lie",tall := 0.3} []) == none && near (at_ (flatness {verb := "lie",flat := true} []) "b").z 0.35 &&
    near (at_ (run (walk ++ stances [{verb := "lie",flat := true}] ++ hold 1 0 0.5 {who := 1,verb := "lie"}) duel 60) "b").z 1.1
private def fatal : Rule Unit := .of "fatal" fun w => if w.steps == 3 then #[.fill 0 "health" (-99)] else #[]
-- It comes back later with a higher level, at its first place and with full health. Without the stat it stays away.
#guard let play (s : List (String × Float)) := record (walk ++ mortal ++ comebacks ++ fatal) {things :=
    #[{person "a" "x" ⟨2,0,1.1⟩ s with meters := [("health",⟨50,80,0⟩)],goods := [("level",3)]},floor]} 240
  let (w,e) := play [("returns",1),("returns:level",0.5)]
  count e "returned" == 1 && (first? e "returned").any (2.5 ≤ ·) && w.things.any (fun (t : Thing) => !t.gone && t.name == "a" && t.at_.x == 2 && t.level "health" == 80 && t.count "level" == 3) &&
    (play []).1.all.size == 1
#guard let w (h : Float) := (run (follows [{stat := "power",empty := 2}]) {things := #[{person "a" "x" ⟨0,0,1.1⟩ with meters := [("health",⟨h,100,0⟩)]}]} 2).stat 0 "power" 1; w 100 == 1 &&
    w 50 == 1.5 && w 0 == 2
-- A light body flies twice as far, and a fixed one stays.
#guard let go (k : Float) := (at_ (run (walk ++ strikes [{quick with knock := 5}] ++ script [act 0.1 0 "hit"]) (duel 1.2 [] [("light",k)]) 40) "b").x
  let shot (k : Float) := (at_ (run (walk ++ shots [{bullet with knock := 5}] ++ script [(0.1,{who := 0,verb := "launch",what := "bullet",aim := ⟨1,0,0⟩})]) (duel 3 [] [("light",k)]) 40) "b").x
  near (go 2 - 1.2) (2*(go 1 - 1.2)) 0.7 && go 1 + 0.5 < go 2 && near (go 0) 1.2 && shot 1 + 0.5 < shot 2
-- It likes towers, so it goes to the far one.
#guard let play (l : List (String × Float)) := told (record (base ++ senses ++
    fighters [{rush with likes := l}]) (troop [person "a" "x" ⟨0,0,1.1⟩ [("sight",30)] [("mind","rush")],full 1e6 (person "b" "y" ⟨3,0,1.1⟩),
    {full 1e6 (person "c" "y" ⟨-8,0,1.1⟩) with stats := [("tower",1)]}]) 240).2 "landed" |>.map (·.2.1) |>.eraseDups
  play [] == [some 1] && play [("tower",20)] == [some 2]
-- A fair one begins nothing behind the back of its enemy.
#guard let play (f : Float) (h : Float) := count (record (base ++ senses ++ fighters [{rush with fair := f}] ++
    face 1 h) (troop [person "a" "x" ⟨0,0,1.1⟩ [("sight",30)] [("mind","rush")],full 1e6 (person "b" "y" ⟨3,0,1.1⟩)]) 240).2 "swing"
  0 < play 0 0 && play 60 0 == 0 && 0 < play 60 180
-- `c` needs `a`, which needs `b`, which closes `c`. `d` needs itself, and nobody sells `old`.
#guard closedUpgrades [{good := "a",needs := [("b",2)]},{good := "b",most := 2},{good := "c",needs := [("a",1)],closes := ["b"]},{good := "d",needs := [("d",1)]},{good := "e",needs := [("old",1)]}] ==
    ["c","d","e"] && closedUpgrades [{good := "e",needs := [("old",1)]}] [("old",1)] == []

/-! ## Harm on its way -/

private def shows (w : World) : List (String × Float × Float × Float × Float) := w.threats.toList.map fun (x : Threat) => (x.kind,x.at_.x,x.radius,x.due,x.velocity.x)
private def same (l r : List (String × Float × Float × Float × Float)) : Bool :=
  l.length == r.length && (l.zip r).all fun ((k,a,b,c,d),(n,e,f,g,h)) => k == n && near a e && near b f && near c g && near d h
private def launch_ (aim : Vec := ⟨1,0,0⟩) : Rule Unit := script [(0.1,{who := 0,verb := "launch",what := "bullet",aim})]
-- A windup shows where and when the blow lands. After the blow, and without an order, there is nothing to see.
#guard let play (a : Attack) (n : Nat) := shows (run (walk ++ strikes [a] ++ script [act 0.1 0 "hit"]) duel n)
  let slow : Attack := {jab with windup := 0.5}
  same (play slow 8) [("jab",0.95,1.14,0.425,0)] && same (play {slow with arc := 360} 8) [("jab",0,1.9,0.425,0)] && play slow 60 == [] && play slow 2 == []
-- A shot in flight, a beam that warms up, a bomb on the ground, burning ground, somebody near a core, and a bow.
#guard let play (b : Shot) := shows (run (shots [b] ++ launch_) (far 9) 10)
  (match play {bullet with speed := 10} with | [(_,_,_,due,v)] => due == 0 && v == 10 | _ => false) && (play {bullet with beam := true,range := 9,arms := 1,life := 2}).length == 9 &&
    same (play {bullet with speed := 0,blast := 3,harm := 40,life := 2,amount := 0}) [("bullet",0,3,1.875,0)] && play {bullet with amount := 0} == []
#guard same (shows (run (effects [burn]) {duel with areas := #[{name := "f",kind := "fire",at_ := ⟨3,0,0⟩,size := ⟨2,2,1⟩}]} 2)) [("burn",3,1,0,0)] &&
  same (shows (run (walk ++ breach) {things := #[floor,keep 8,{creep "a" 0 0 with velocity := ⟨2,0,0⟩}]} 2)) [("leak",0.05,0.7,3.9863,2)] &&
  (shows (run (arms [{name := "gun",shot := "bullet",pull := 1}] ++ hold 0 0 9 {who := 0,verb := "fire",aim := ⟨1,0,0⟩}) (far 6) 8)).length == 20
private def rain : Rule Unit := .of "rain" fun w => if w.steps%16 != 2 then #[] else
  (Array.range 5).map fun k => .order {who := 0,verb := "launch",what := "orb",aim := Vec.heading (((w.steps/16*7 + k*3)%11).toFloat*4 - 20)}
private def wary (p : Pilot) (walls : List Thing := []) (blind : Bool := false) (n : Nat := 1200) :=
  let w : World := {things := #[{person "a" "x" ⟨0,0,1.1⟩ with mass := 0},
    {person "b" "y" ⟨10,0,1.1⟩ (if blind then [("cone",90)] else []) [("mind","calm")] with meters := [("health",⟨1e6,1e6,0⟩)]},floor] ++ walls.toArray}
  let (_,l) := record (walk ++ shots [{name := "orb",amount := 1,speed := 6,radius := 0.2}] ++ rain ++ fighters [p]) w n
  count l "landed"
private def calm : Pilot := {name := "calm",tricks := [],dodge := 0,guard := 0,leash := 4}
-- Somebody who weaves is hit far less often by rows of shots. It is hit again with slow eyes, with bad eyes, or if the shots come from behind. A wall leaves nothing to do.
#guard let skilled : Pilot := {calm with weaves := some {}}
  25 ≤ wary calm && wary skilled ≤ 3 && 20 ≤ wary {skilled with delay := 2} && 10 ≤ wary {calm with weaves := some {blur := 1.5}} && 20 ≤ wary skilled [] true &&
    wary skilled [block "wall" ⟨5,0,1⟩ ⟨0.2,30,4⟩] == 0
-- It leaves the last hit to itself: at 12 it waits, at 4 it strikes, and from 30 it stops at 15.
#guard let play (h : Float) (l : Option (String × Float)) := count (record (base ++ fighters [{rush with tricks := [{verb := "hit",far := 0.6}],lasts := l}])
    (troop [person "a" "x" ⟨0,0,1.1⟩ [] [("mind","rush")],{full h (person "b" "y" ⟨1.5,0,1.1⟩) with stats := [("mine",1)]}]) 200).2 "swing"
  play 12 (some ("mine",5)) == 0 && play 4 (some ("mine",5)) == 1 && play 30 (some ("mine",5)) == 3 && play 12 none == 3 && play 12 (some ("other",5)) == 3
-- A long arm reaches out of the body, so a blow and a shot can meet it. Without it both miss.
#guard let long (l : Float) : Attack := {quick with verb := "long",name := "long",reach := 1.6,limb := l,windup := 0.1,active := 0.5}
  let blow (l : Float) := health (run (walk ++ strikes [long l,{quick with windup := 0.05}] ++ script [act 0.1 1 "long" ⟨-1,0,0⟩,act 0.3 0 "hit"]) (duel 2.2) 40) "b"
  let shot (l : Float) := health (run (walk ++ strikes [long l] ++ shots [bullet] ++ script [act 0.1 1 "long" ⟨-1,0,0⟩,(0.3,{who := 0,verb := "launch",what := "bullet",aim := ⟨0,1,0⟩})])
    {things := #[person "a" "x" ⟨1,-3,1.1⟩,person "b" "y" ⟨2.2,0,1.1⟩,floor]} 60) "b"
  blow 0 == 100 && blow 1.2 == 95 && shot 0 == 100 && shot 1.2 == 90

/-! ## Random parts, ways under towers, flocks and two economies -/

private def affixes_ : List Affix := [
  {name := "keen",stat := "power",times := (1.1,1.5)},{name := "swift",stat := "haste",times := (1,1.3)},{name := "stout",stat := "armor",plus := (1,5),slots := ["head"]}]
private def kinds_ : List Relic := [{good := "sword",slot := "hand",parts := (1,2),gives := [("power",2,0)]},{good := "charm",parts := (1,1)}]
-- Equal names mean equal parts, and other names other ones. Two parts are never the same, and a part for the head does not come to the hand.
#guard let r (n : Nat) := (kinds_[0]!).rolled affixes_ n
  r 7 == r 7 && r 7 != r 8 && (List.range 60).all (fun n => let l := (r n).map (·.1); 1 ≤ l.length && l.length ≤ 2 && l.eraseDups == l && !l.contains "stout") &&
    (List.range 60).any fun n => (r n).length == 2
-- A plain sword gets a name with a seed and keeps it. It works only in the hand, and somebody cannot wear what they do not have.
#guard let play (g : List (String × Nat)) (l : List (Float × Order)) := run (relics kinds_ affixes_ ++ script l) {things := #[{person "a" "x" {} with goods := g}]} 20
  let w := play [("sword",2),("coin",3)] []
  let wear (s : String) := (0.1,({who := 0,verb := "wear",what := s} : Order))
  goods w "a" "sword" == 0 && ((w.thing? 0).map fun (t : Thing) => (t.goods.filter fun (g,n) => 0 < n && g.startsWith "sword#").length) == some 2 &&
    goods w "a" "coin" == 3 && w.stat 0 "power" 1 == 1 &&
    (play [("sword#7",1)] [wear "sword#7"]).stat 0 "power" 1 == 2 && (play [("sword#7",1)] [wear "sword#9"]).stat 0 "power" 1 == 1 && 1 < (play [("sword#7",1)] [wear "sword#7"]).stat 0 "haste" 1
-- A tower covers the chord of its circle. Out of reach it covers nothing, and a wall hides one half.
#guard let l : List Vec := [⟨-10,0,0⟩,⟨10,0,0⟩]
  let w : World := {things := #[floor]}
  near (covered w ⟨0,3,2⟩ 5 l) (2*(25 - 10 : Float).sqrt) 0.3 && covered w ⟨0,3,2⟩ 2 l == 0 && near (covered {things := #[floor,block "w" ⟨2.5,1.5,1⟩ ⟨5,0.2,8⟩]} ⟨0,3,2⟩ 5 l) 3.75 0.3 &&
    (spots w [⟨9,3,2⟩,⟨0,3,2⟩] 5 [l]).map (·.1.x) == [0,9]
private def birds (f : Flock) (facts : List (String × String)) :=
  run (walk ++ flocks [f]) {things := ((List.range 6).map fun k => person s!"b{k}" "" ⟨(k%3).toFloat*4,(k/3).toFloat*4,1.1⟩ [] facts).toArray.push floor} 400
private def spread (w : World) : Float × Float := Id.run do
  let mut lo := 1e9
  let mut hi := 0
  for (a,i) in w.things.toList.zipIdx do for (b,j) in w.things.toList.zipIdx do if i < j && a.kind == "person" && b.kind == "person" then
    let d := (a.at_ - b.at_).length
    lo := min lo d; hi := max hi d
  return (lo,hi)
-- A flock draws together but keeps its distance, and goes to its goal. Without the fact nobody moves.
#guard let (lo,hi) := spread (birds {name := "f"} [("flock","f")])
  let (_,still) := spread (birds {name := "f"} [])
  0.8 < lo && hi < 5 && 8 < still && 8 < (at_ (birds {name := "f"} [("flock","f"),("post","2000 0 100")]) "b0").x
private def battle (a b : Scheme) (seed : Nat) : Bool :=
  let w := run (base ++ senses ++ fighters [near_] ++ commands ++ unlocks [recruit,digger] ++ planners [a,b] 1 0.2 ++ marshals [{name := "go",attack := 4}] ++
    dues [{name := "income",every := 1,who := fun w i => (w.things[i]?).any (·.kind == "hall"),payer := .nobody,payee := .self,bill := [("coin",1)],per := none},
      {name := "dig",every := 1,who := fun w i => (w.things[i]?).any (·.kind == "hall"),payer := .nobody,payee := .self,bill := [("coin",1)],per := some "digger"}])
    {things := #[base_ "x" (-15) [("scheme",a.name),("general","go")],base_ "y" 15 [("scheme",b.name),("general","go")],floor],seed} 3000
  health w "y0" ≤ 0 && 0 < health w "x0"
private def grow (n : Nat) : Scheme := {name := s!"grow{n}",steps := [wish digger n false],mix := [wish recruit 1 true]}
-- Two economies play a fixed number of games, one on each side and with two seeds. The one that digs first wins on both sides, so the side does not matter. This is a sample and no proof.
#guard (List.range 2).all fun s => battle (grow 2) (grow 0) s && !battle (grow 0) (grow 2) s

/-! ## All rules in one world -/

private def ship : Thing where
  name := "ship"
  mass := 20000
  frame := {at_ := ⟨0,0,0.5⟩}
  parts := #[{shape := .box ⟨12,5,2⟩},{shape := .box ⟨0.2,2,2⟩,frame := {at_ := ⟨2,0,2⟩}}]
  stats := [("seats",1),("engine",30000),("rudder",60000),("draft",1)]
private def sea (things : Array Thing) : World := {things,areas := #[{name := "sea",kind := "water",at_ := ⟨0,0,-20⟩,size := ⟨400,400,40⟩,density := 1000,drag := 0.3}]}
private def turret : Thing :=
  {block "turret" ⟨5,0,1.8⟩ ⟨0.4,0.4,0.4⟩ 50 with side := "x",upright := true,on := some (0,{at_ := ⟨5,0,1.3⟩}),stats := [("gun",1),("watch",40)]}
private def all_ := minds ++ fluid ++ ride ++ trade ++ parries ++ grabs ++ regrow [{meter := "poise",gain := 5}] ++ style ++ perks [] ++ auras [] ++ upgrades [] ++ capture ++ escort path ++ deliver ++
  closing {} 300 [] ++ waves ((raid 1)[·]?) ++ spoils ++ leech
#guard all_.doubles {} == []
private def crew : World :=
  let sailor (n side : String) (x y : Float) := person n side ⟨x,y,2.7⟩ [] [("mind","rush")]
  let deck : Thing := {zone with frame := {at_ := ⟨-3,0,2.5⟩},on := some (0,{at_ := ⟨-3,0,2⟩})}
  sea #[{ship with velocity := ⟨4,0,0⟩},sailor "a" "x" (-3) 0,sailor "b" "y" (-4) 1,sailor "c" "z" (-1) (-1),turret,person "d" "y" ⟨25,0,0⟩,deck,head "x",head "y",head "z"]
-- Three sides fight on a ship that sails. Its turret shoots at a swimmer over the water. Nobody wrote a word about ships into the rules of the fight.
#guard let (w,l) := record (minds ++ fluid ++ ride ++ trade ++ grabs ++ capture {seconds := 1} ++ spoils) crew 1200
  2 ≤ count l "slain" && (told l "landed").any (· == (some 4,some 5,"bullet")) && 0 < (at_ w "ship").z && 4 < (at_ w "ship").x && 1 ≤ count l "captured"
-- The order of the rules makes no difference.
private def after (r : Rule α) : List (Float × Float × Float × Float) := (run r crew 200).things.toList.map fun (t : Thing) => (t.at_.x,t.at_.y,t.at_.z,t.level "health")
#guard after (minds ++ fluid ++ ride ++ capture) ==
  after (capture ++ ride ++ fluid ++ sentries 40 ++ fighters [rush,kite] ++ shots [{bullet with speed := 40}] ++ arms [{name := "gun",shot := "bullet",every := 0.4,spread := 1}] ++ senses ++
      dodges ++ guards ++ base)
-- All rules together, and thirty bodies, stay fast enough for a test.
#guard 20 < count (record all_ (many 30 (fun i => if i%3 == 0 then "x" else if i%3 == 1 then "y" else "z") 8 [floor]) 1200).2 "slain"

/-! ## Friends, a second way and a plane at the start -/

-- A wall has one gap near the straight line and one farther away. With `around` the fighter takes the far gap.
private def gaps : World := {things := #[floor,person "a" "x" ⟨0,0,1.1⟩ [] [("mind","walker")],block "w1" ⟨8,12,1.5⟩ ⟨0.3,16,3⟩,block "w2" ⟨8,0,1.5⟩ ⟨0.3,4,3⟩,block "w3" ⟨8,-15,1.5⟩ ⟨0.3,18,3⟩]}
#guard let play (around : Float) : List Vec := (List.range 8).map fun k => at_ (run (walk ++ fighters [{calm with name := "walker",patrol := [⟨16,1,1.1⟩],stroll := 1,around}]) gaps (20*(k+1))) "a"
  (play 0).any (2 < ·.y) && (play 0).all (-1 < ·.y) && (play 1).any (·.y < -2) && ([play 0,play 1].all fun l => l.any fun p => (p - ⟨16,1,1.1⟩).length < 1)
-- A fighter waits for a friend that comes, at most for its time, and not for a friend who is too far away.
private def meet (gathers : Option (Float × Float)) (x : Float := -14) : Float := (first? (record (base ++ fighters [{rush with gathers}]) {things := #[floor,{person "e" "y" ⟨10,0,1.1⟩ with
  meters := [("health",⟨1000,1000,0⟩)]},person "a" "x" ⟨0,0,1.1⟩ [] [("mind","rush")],person "b" "x" ⟨x,3,1.1⟩ [] [("mind","rush")]]} 300).2 "landed").getD 99
#guard let now := meet none; now < 2.5 && now + 1.5 < meet (some (9,4)) && meet (some (9,4)) < 6 && near (meet (some (1,4))) (now + 1) 0.2 && meet (some (9,4)) (-20) == now
-- A plane crosses the land. Its rider jumps out nearest to the chosen place and walks there.
private def plane : Thing :=
  {block "plane" ⟨-60,0,30⟩ ⟨8,3,1⟩ with solid := false,drive := .path #[{},⟨120,0,0⟩] 20,stats := [("seats",4),("drops",1)]}
private def fly_ (x : Float) := record (walk ++ ride ++ fighters [{calm with name := "jumper",patrol := [⟨x,6,1.1⟩],stroll := 1}])
  {things := #[floor,plane,{person "a" "x" ⟨-60,0,32⟩ [] [("mind","jumper")] with on := some (1,{at_ := ⟨0,0,2⟩})}]} 500
#guard ([0,-20] : List Float).all fun x => let (w,l) := fly_ x; count l "left" == 1 && (at_ w "a" - ⟨x,6,1.1⟩).length < 1
