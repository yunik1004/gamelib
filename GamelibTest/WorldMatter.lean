import Gamelib.World
import Gamelib.World.Rules.MatterHands
import Gamelib.World.Rules.MatterBag
import Gamelib.World.Rules.MatterCraft
import Gamelib.World.Rules.MatterHelp
import Gamelib.World.Rules.MatterLogic
import Gamelib.World.Rules.MatterJoints
import Gamelib.World.Rules.MatterBlocks
import Gamelib.World.Rules.MatterRopes
import Gamelib.World.Rules.MatterCells
import Gamelib.World.Rules.MatterSky
import Gamelib.World.Rules.MatterGrow
import Gamelib.World.Rules.MatterPlaces
import Gamelib.World.Rules.MatterWild
import Gamelib.World.Rules.MatterWishes
import Gamelib.World.Rules.MatterTerrain
import Gamelib.World.Rules.MatterCounts
import Gamelib.World.Rules.MatterMine
import Gamelib.World.Rules.MatterPuzzle
import Gamelib.World.Rules.MatterMeasure
import Gamelib.World.Rules.MatterBuild
import Gamelib.World.Rules.MatterAudit
import Gamelib.World.Rules.MatterWay
import Gamelib.World.Rules.FightMind
import Gamelib.World.Check.Reach
import Gamelib.Verification.Production.Audit

/-! Matter in the one world: hands, bags, jobs, belts, wires, doors, joints, ropes, blocks, cells, fire and plants. Each rule has a case that works and an input that fails.
At the end all of them stand in one list with the
first rules of the world. -/

open Gamelib Gamelib.World Gamelib.World.Rules Gamelib.World.Matter
open Blockout (Vec)
open Fight (Attack Pilot fighters)

private def block (name : String) (at_ size : Vec) (mass : Float := 0) : Thing := {name,mass,frame := {at_},parts := #[{shape := .box size}]}
private def floor : Thing := block "floor" ⟨0,0,-0.5⟩ ⟨50,50,1⟩
private def person (name : String) (at_ : Vec) (goods : List (String × Nat) := []) : Thing where
  name
  goods
  mass := 70
  upright := true
  legs := 0.4
  parts := #[{shape := .capsule 0.3 1.4,grip := 0}]
  frame := {at_}
  stats := [("walk",4),("jump",5),("swim",2),("lift",30),("toss",10),("dig",20)]
  meters := [("health",⟨100,100,0⟩)]
private def ball (name : String) (at_ : Vec) (radius mass : Float) : Thing := {name,mass,frame := {at_},parts := #[{shape := .ball radius}]}

private def say (who : Id) (verb : String) (target : Option Id := none) (what : String := "") (aim : Vec := {}) (amount : Float := 1) : Order := {who,verb,target,what,aim,amount}
private def script (l : List (Float × Order)) : Rule Unit := .of "script" fun w => (l.filter fun (t,_) => w.time - 1e-6 ≤ t && t < w.time + w.tick - 1e-6).toArray.map fun (_,o) => .order o
private def hold (o : Order) (from_ : Float := 0) : Rule Unit := .of s!"hold {o.who} {o.verb}" fun w => if from_ ≤ w.time then #[.order o] else #[]

private def at_ (w : World) (name : String) : Vec := (((w.find? name).bind w.thing?).map (·.at_)).getD {}
private def have_ (w : World) (name good : String) : Nat := (((w.find? name).bind w.thing?).map (·.count good)).getD 0
private def level (w : World) (name meter : String) : Float := (((w.find? name).bind w.thing?).map (·.level meter)).getD 0
private def fact (w : World) (name fact : String) : String := (((w.find? name).bind w.thing?).bind (·.fact? fact)).getD ""
private def happened (l : Array (Float × Event)) (kind : String) (what : String := "") : Nat := l.countP fun (_,e) => e.kind == kind && (what == "" || e.what == what)
private def near (x y far : Float) : Bool := (x - y).abs ≤ far

private def room (things : Array Thing) : World := {things := #[person "a" ⟨0,0,1.1⟩,floor] ++ things}
private def crate : Thing := block "crate" ⟨1,0,0.25⟩ ⟨0.5,0.5,0.5⟩ 10
private def east : Vec := ⟨1,0,0⟩

/-! ## Hands -/

private def take : Rule Unit := script [(0.5,say 0 "take" (some 2))]
-- A load moves along, and it stops its holder at a wall. A heavy one stays where it is.
#guard let w := run (walk ++ carry ++ take ++ hold (say 0 "go" none "" east) 1) (room #[crate,block "wall" ⟨6,0,1⟩ ⟨0.2,20,3⟩]) 200
  near (at_ w "crate").x 5.65 0.05 && near (at_ w "a").x 5.05 0.05
#guard let (w,l) := record (walk ++ carry ++ take) (room #[{crate with mass := 31}]) 60; (at_ w "crate").z < 0.3 && happened l "refused" "take" == 1
-- Somebody who cannot act takes nothing.
#guard (at_ (run (walk ++ carry ++ take ++ Rule.of "sleep" fun _ => #[.mark {who := 0,stat := "act",times := 0}]) (room #[crate]) 60) "crate").z < 0.3
-- A throw, a shelf with one place, and another person with free hands.
#guard (at_ (run (walk ++ carry ++ take ++ script [(1,say 0 "throw" none "" ⟨1,0,0.5⟩)]) (room #[crate]) 120) "crate").x > 5
private def shelf : Thing := {block "shelf" ⟨0,1.2,0.4⟩ ⟨1,1,0.8⟩ with stats := [("shelf",1)]}
#guard let w := run (walk ++ carry ++ take ++ script [(1,say 0 "put" (some 3)),(1.5,say 0 "take" (some 4)),(2,say 0 "put" (some 3))]) (room #[crate,shelf,
            block "next" ⟨-1,0,0.25⟩ ⟨0.5,0.5,0.5⟩ 10]) 120
  near (at_ w "crate").z 1.05 0.02 && near (at_ w "crate").y 1.2 0.01 && near (at_ w "next").z 1.1 0.05
#guard let game (y : Float) := record (walk ++ carry ++ take ++ script [(1,say 0 "hand" (some 3))]) (room #[crate,person "b" ⟨0,y,1.1⟩]) 80
  near (at_ (game 1.3).1 "crate").y 1.3 0.01 && happened (game 1.3).2 "handed" == 1 && happened (game 3).2 "refused" == 1

/-! ## Bags, piles, stores and clothes -/

private def goods : List Good := [{name := "ore",stack := 10,mass := 2},{name := "cap",slot := "head",gives := [("walk",0.5,0)],uses := 2,tires := ["hit"]},
            {name := "apple",food := [("food",4)]},{name := "sand",stack := 50}]
private def lone (stats : List (String × Float)) (goods : List (String × Nat)) : Thing := {person "a" ⟨0,0,1.1⟩ goods with stats := stats ++ [("walk",4)]}
-- What does not fit falls out, and nothing gets lost.
private def heap (w : World) : Nat := w.all.foldl (fun n ((_,t) : Nat × Thing) => n + t.count "ore") 0
#guard let w := run (piles goods) {things := #[lone [("slots",2)] [("ore",25)],floor]} 20; have_ w "a" "ore" == 20 && have_ w "pile" "ore" == 5
#guard let w := run (piles goods) {things := #[lone [("cargo",30)] [("ore",25)],floor]} 20; have_ w "a" "ore" == 15 && heap w == 25
#guard let w := run (piles goods ++ script [(0.5,say 0 "drop" none "ore" {} 5),(1,say 0 "take" (some 2))]) {things := #[lone [] [("ore",25)],floor]} 60; have_ w "a" "ore" == 25 && w.all.size == 2
-- A hopper collects without an order, and a chest that breaks spills a part of its goods.
#guard let w := run (piles goods) {things := #[floor,pileOf [("ore",7)] ⟨1,0,0.1⟩,{block "hopper" ⟨0,0,0.2⟩ ⟨0.4,0.4,0.4⟩ with stats := [("collect",1.5)]}]} 20; have_ w "hopper" "ore" == 7
#guard let w := run (piles goods ++ Rule.of "end" fun w => if w.steps == 5 then #[.remove 1] else #[]) {things := #[floor,
            {block "chest" ⟨0,0,0.5⟩ ⟨1,1,1⟩ with goods := [("ore",8)],stats := [("spill",0.5)]}]} 20; have_ w "pile" "ore" == 4
example (n : Nat) : n ≤ stacks 10 n*10 := stacks_hold 10 n (by decide)
-- A lock holds a chest closed until somebody has the key. The same order works after that.
private def chest : Thing := {block "chest" ⟨1,0,0.5⟩ ⟨1,1,1⟩ with goods := [("ore",8)],stats := [("store",1)],facts := [("lock","key")]}
#guard let game (bag : List (String × Nat)) := have_ (run (store goods ++ switches ++ script [(0.5,say 0 "unlock" (some 2)),(1,say 0 "fetch" (some 2) "ore" {} 20)])
            {things := #[lone [("slots",1)] bag,floor,chest]} 60) "a" "ore"
  game [] == 0 && game [("key",1)] == 0 && game [("other",1)] == 0
#guard let game (bag : List (String × Nat)) := have_ (run (store goods ++ switches ++ script [(0.5,say 0 "unlock" (some 2)),(1,say 0 "fetch" (some 2) "ore" {} 20)])
            {things := #[lone [] bag,floor,chest]} 60) "a" "ore"
  game [("key",1)] == 8 && game [("other",1)] == 0
-- A cap slows a walk by half, as long as it is whole.
#guard let game (o : List (Float × Order)) := run (walk ++ wear goods ++ script o ++ hold (say 0 "go" none "" east) 1) {things := #[lone [] [("cap",1)],floor]} 80
  let w := game [(0.5,say 0 "wear" none "cap")]; fact w "a" "worn:head" == "cap" && near (at_ w "a").x 2 0.3 && near (at_ (game []) "a").x 4 0.4
#guard let w := run (wear goods ++ script [(0.5,say 0 "wear" none "cap")] ++ Rule.of "blows" fun w => if w.steps == 30 || w.steps == 40 then #[.event {kind := "hit",who := some 0}]
            else #[]) {things := #[lone [] [("cap",1)],floor]} 60
  have_ w "a" "cap" == 0 && fact w "a" "worn:head" == ""

/-! ## Jobs, power, belts and helpers -/

private def recipes : List Craft := [{name := "ruin",takes := [("bread",1)],gives := [("ash",1)],at_ := "oven",seconds := 5},
            {name := "bake",takes := [("dough",1)],gives := [("bread",1)],at_ := "oven",seconds := 2},
  {name := "knead",takes := [("flour",2)],gives := [("dough",1)],at_ := "bench",seconds := 1},{name := "raft",takes := [("log",4)],builds := [block "raft" {} ⟨2,1,0.3⟩ 50]}]
private def bench : Thing := {block "bench" ⟨2,0,0.5⟩ ⟨1,1,1⟩ with stats := [("bench",1),("store",1)]}
private def oven : Thing := {block "oven" ⟨4,4,0.5⟩ ⟨1,1,1⟩ with stats := [("oven",1),("auto",1)],facts := [("wants","dough")]}
#guard let game (n hands : Nat) : World := run (craft recipes ++ script [(0.5,say 0 "make" (some 1) "knead")] ++ hold (say 0 "work" (some 1)) 0.6 ++
            hold (say 2 "work" (some 1)) (if hands = 2 then 0.6 else 99))
          {things := #[person "a" ⟨1,0,1.1⟩ [("flour",n)],bench,person "b" ⟨2,1,1.1⟩,floor]} 50
  have_ (game 2 2) "bench" "dough" == 1 && have_ (game 2 1) "bench" "dough" == 0 && have_ (game 1 2) "a" "flour" == 1
-- The own hands build a thing. Food that stays in the oven goes bad.
#guard let game (n : Nat) := run (craft recipes ++ script [(0.5,say 0 "make" none "raft")] ++ hold (say 0 "work") 0.6) {things := #[person "a" ⟨0,0,1.1⟩ [("log",n)],floor]} 100
  (game 4).all.size == 3 && have_ (game 4) "a" "log" == 0 && (game 3).all.size == 2
#guard let game (n : Nat) := run (craft recipes) {things := #[{oven with goods := [("dough",1)]}]} n
  have_ (game 120) "oven" "bread" == 1 && have_ (game 400) "oven" "ash" == 1
-- A helper fetches, works and brings the result to the oven. Without the station nothing happens.
private def kitchen (helper : Float) : World :=
  {things := #[{person "a" ⟨1,3,1.1⟩ with stats := [("walk",4),("helper",helper)]},floor,{bench with facts := [("recipe","knead")]},
            {block "sack" ⟨-4,0,0.5⟩ ⟨1,1,1⟩ with stats := [("store",1)],goods := [("flour",3)]},oven]}
#guard let game (h : Float) := run (walk ++ trade ++ store ++ craft recipes ++ helpers recipes) (kitchen h) 400
  have_ (game 1) "oven" "bread" == 1 && have_ (game 1) "sack" "flour" + have_ (game 1) "a" "flour" + have_ (game 1) "bench" "flour" == 1 && have_ (game 0) "sack" "flour" == 3
-- A generator with half of the power makes a mill half as fast. A belt stops at a full box, and a sorter passes one good only.
private def plant (coal : Nat) : World :=
  let mill := {block "mill" ⟨2,0,0.5⟩ ⟨1,1,1⟩ with goods := [("corn",20)],stats := [("mill",1),("auto",1),("draw",100),("belt",4)],ties := [(2,"flow",1),(3,"flow",1)],facts := [("net","n"),
            ("only 2","flour")]}
  {things := #[{block "gen" {} ⟨1,1,1⟩ with goods := [("coal",coal)],stats := [("gen",1),("auto",1),("yields",50)],facts := [("net","n")]},mill,
    {block "box" ⟨4,0,0.5⟩ ⟨1,1,1⟩ with stats := [("most:flour",3)]},{block "bin" ⟨2,2,0.5⟩ ⟨1,1,1⟩ with facts := [("wants","husk")]}]}
private def mill : List Craft :=
  [{name := "fire",takes := [("coal",1)],at_ := "gen",seconds := 4},{name := "grind",takes := [("corn",1)],gives := [("flour",1),("husk",1)],at_ := "mill",seconds := 1}]
#guard let game (coal : Nat) := run (craft mill ++ mains ++ convey) (plant coal) 480
  have_ (game 9) "box" "flour" == 3 && 1 ≤ have_ (game 9) "mill" "flour" && have_ (game 9) "bin" "husk" == have_ (game 9) "box" "flour" + have_ (game 9) "mill" "flour" &&
            near (have_ (game 9) "mill" "corn").real 14 1 && have_ (game 0) "mill" "corn" == 20

/-! ## Wires, doors and joints -/

private def door : Thing := {block "door" ⟨0,0,1⟩ ⟨0.2,3,2⟩ with stats := [("door",1),("slidez",2.1)],facts := [("logic","plate | lever & time > 2")]}
private def lab (load : Float) : World :=
  {things := #[person "a" ⟨-4,0,1.1⟩,floor,door,{block "plate" ⟨-4,3,0.05⟩ ⟨1,1,0.1⟩ with stats := [("plate",50)]},{block "lever" ⟨-4,-0.9,1⟩ ⟨0.1,0.1,0.1⟩ with stats := [("switch",1)]},
            block "load" ⟨-4,3,0.6⟩ ⟨1,1,1⟩ load]}
private def wires := walk ++ plates ++ switches ++ logic ++ doors
#guard let game (load : Float) (press : Bool) := run (wires ++ hold (say 0 "go" none "" east) 1.2 ++ script (if press then [(1,say 0 "press" (some 4))] else [])) (lab load) 200
  0 < (at_ (game 20 true) "a").x && 0 < (at_ (game 60 false) "a").x && (at_ (game 20 false) "a").x < -0.3
#guard (wires? "a & !b | tank.fuel < 2.5").map (·.length) == some 2 && (wires? "a &").isNone && number? "-2.50" == some (-2.5) && number? "x" == none
-- A delay, a latch and a text that nobody can read.
#guard let gate (n : String) (s : List (String × Float)) (text : String) : Thing := {name := n,stats := s,facts := [("logic",text)]}
  let (w,l) := record (logic ++ Rule.of "beat" fun w => #[.learn 0 "on" (if w.steps/20%2 == 0 then "yes" else "no")]) {things := #[{name := "a"},gate "slow" [("delay",1)] "a",
            gate "kept" [("latch",1)] "a",gate "not" [] "!a",gate "bad" [] "a &"]} 99
  fact w "slow" "on" != "yes" && fact w "kept" "on" == "yes" && fact w "not" "on" != fact w "a" "on" && happened l "unclear" == 1

private def kinds : List Joint := [{name := "rope",kind := .rope},{name := "weld",kind := .weld,strength := 2000},
            {name := "axle",kind := .hinge ⟨0,1,0⟩,motor := 60,top := 10,burns := "charge",eats := 0.001}]
-- A rope of eight pieces holds 50 kilograms on its length. Somebody cuts it and the load falls.
#guard let (ties,e) := rope 3 0 ⟨0,0,4⟩ ⟨2,0,4⟩ 8
  let game (o : List (Float × Order)) := run (joints kinds ++ script o) {things := #[block "hook" ⟨0,0,4⟩ ⟨0.1,0.1,0.1⟩,{block "load" ⟨2,0,4⟩ ⟨0.3,0.3,0.3⟩ 50 with ties := [e]},
            person "a" ⟨0,0.5,4⟩] ++ ties} 60
  near ((at_ (game []) "load") - (⟨0,0,4⟩ : Vec)).length 2 0.03 && 2.1 < ((at_ (game [(0.5,say 2 "cut" (some 0))]) "load") - (⟨0,0,4⟩ : Vec)).length
-- A beam of three blocks holds and one of five breaks at its root.
private def beam (n : Nat) : World :=
  {things := #[block "wall" ⟨0,0,5⟩ ⟨0.5,0.5,0.5⟩] ++ (Array.range n).map fun k => {block s!"{k+1}" ⟨0.55*(k.real+1),0,5⟩ ⟨0.5,0.5,0.5⟩ 10 with ties := [(k,"weld",1)]}}
#guard let (w,l) := record (joints kinds) (beam 3) 80; near (at_ w "3").z 5 0.01 && happened l "broke" == 0
#guard let (w,l) := record (joints kinds) (beam 5) 80; (at_ w "5").z < 0 && happened l "broke" "weld" == 1
-- Two stages fly apart.
#guard let w := run (joints kinds) {things := #[block "a" ⟨0,0,9⟩ ⟨1,1,1⟩ 10,{block "b" ⟨1.1,0,9⟩ ⟨1,1,1⟩ 10 with ties := [(0,"weld",1)],stats := [("frees",20)],facts := [("on","yes")]}]} 40
  2 < (at_ w "b").x - (at_ w "a").x
-- A car of a body, four wheels and a charge. The empty one stays.
private def car (charge : Float) : World :=
  let wheel (x y : Float) : Thing := {ball "wheel" ⟨x,y,0.3⟩ 0.3 8 with ties := [(1,"axle",1)],meters := [("charge",⟨charge,9,0⟩)]}
  {things := #[floor,block "car" ⟨0,0,0.5⟩ ⟨2,0.8,0.3⟩ 100,wheel (-0.8) 0.75,wheel 0.8 0.75,wheel (-0.8) (-0.75),wheel 0.8 (-0.75)]}
#guard let game (c : Float) := run (joints kinds) (car c) 160; 4 < (at_ (game 9) "car").x.abs && (at_ (game 0) "car").x.abs < 0.1 && near (at_ (game 9) "car").z 0.5 0.1
-- Cloth hangs still and blows out in the wind.
#guard let game (wind : Float) := run (joints kinds ++ billow) {areas := #[{name := "air",kind := "air",at_ := {},size := ⟨99,99,99⟩,density := 1.2,flow := ⟨wind,0,0⟩}],things :=
          #[block "hook" ⟨0,0,4⟩ ⟨0.1,0.1,0.1⟩,block "hook 2" ⟨0,2,4⟩ ⟨0.1,0.1,0.1⟩] ++ sheet 2 ⟨0,0,4⟩ ⟨0,2,0⟩ ⟨0,0,-2⟩ 4 4 0.3 [(0,0),(4,1)]} 120
  let low (w : World) : Float := (w.things.getD 26 default).at_.x
  1 < low (game 6) && (low (game 0)).abs < 0.01
-- A pipe moves fuel and loses none. A closed one moves nothing.
#guard let game (on : String) := run pipes {things := #[{block "t" {} ⟨1,1,1⟩ with meters := [("fuel",⟨3,10,0⟩)],ties := [(1,"pipe:fuel",2)],facts := [("on",on)]},
            {block "u" ⟨5,0,0⟩ ⟨1,1,1⟩ with meters := [("fuel",⟨8,10,0⟩)]}]} 100
  [level (game "yes") "t" "fuel",level (game "yes") "u" "fuel"].map Float.round == [1,10] && level (game "no") "t" "fuel" == 3

/-! ## Blocks -/

private def brick (n : String) (x z : Float) : Thing :=
  {block n ⟨x,0,z⟩ ⟨1,1,1⟩ with stats := [("block",1),("span",2),("hard",1)],meters := [("health",⟨10,10,0⟩)],goods := [("stone",1)],facts := [("stuff","stone")]}
private def wall : Array Thing := #[brick "p" 0 0.5,brick "q" 0 1.5,brick "r" 1 1.5,brick "s" 2 1.5]
-- Without the lower block everything above it falls. Two blocks hang on the third, but not three.
#guard let (w,l) := record (walk ++ dig ++ support ++ hold (say 0 "dig" (some 2)) 1) {things := #[person "a" ⟨-1.1,0,1.1⟩,floor] ++ wall} 100; happened l "dug" == 1 && happened l "fell" == 3 &&
            near (at_ w "s").z 0.5 0.02
#guard (happened (record support {things := #[floor] ++ wall} 20).2 "fell",happened (record support {things := #[floor] ++ wall ++ #[brick "t" 3 1.5]} 20).2 "fell") == (0,1)
-- A new block needs ground and a good.
#guard let (w,l) := record (walk ++ build [("plank",block "plank" {} ⟨0.5,1,0.1⟩)] ++ script [(0.5,say 0 "build" none "plank" ⟨-1,0,-1.05⟩),(0.7,say 0 "build" none "plank" ⟨-1,0,1⟩)])
            {things := #[person "a" ⟨-1.1,0,1.1⟩ [("plank",2)],floor]} 40
  have_ w "a" "plank" == 1 && happened l "built" == 1 && happened l "refused" == 1

/-! ## Cells -/

private def stuffs : Array Stuff := #[{name := "air",phase := .gas,density := 1.2},{name := "rock",phase := .solid,density := 2500,good := "stone"},
            {name := "sand",phase := .powder,density := 1600,good := "sand",firm := 5},
  {name := "water",phase := .liquid,density := 1000,area := "water",good := "water"},{name := "oil",phase := .liquid,density := 800,area := "oil"},
            {name := "flame",phase := .liquid,density := 790,area := "fire"},
  {name := "roof",phase := .solid,density := 2000,span := some 2,weight := 30},{name := "ice",phase := .solid,density := 900,conducts := 0.1}]
private def turns : List Reaction := [{kind := "oil",into := "flame",beside := some "flame",chance := 0.5},{kind := "flame",into := "air",after := 20},{kind := "ice",into := "water",above := some 50}]
private def land (w d h : Nat) (start : Nat → Nat → Nat → String) : Land := {law := Law.make w d h stuffs turns,reactions := turns,start}
private def sum (w : World) (kind : String) : Float := w.areas.foldl (fun s (a : Area) => if a.kind == kind then s + a.size.x*a.size.y*a.size.z else s) 0
#guard (Law.make 4 4 4 stuffs turns).issues turns == [] && ((Law.make 2 2 2 #[{name := "x",phase := .solid,density := 1,every := 0}]).issues [{kind := "y",into := "x",after := 1}]).length == 3
-- Whatever moves, the amount of each material stays.
example (l : Law) (cells shut awake : Array Nat) (time k : Nat) : (flow l cells shut awake time).1.cells.1.count k = cells.count k := flow_count ..
-- A column of water becomes level, and the world has the same water as areas. It carries a swimmer, and a hut without water stays dry.
private def basin : Land := land 12 4 8 fun x _ z => if z = 0 || x = 0 || x = 11 then "rock" else if x < 6 && z < 5 then "water" else "air"
#guard let w := run (fluid ++ cells basin) {things := #[block "a" ⟨8,2,2⟩ ⟨0.8,0.8,0.8⟩ 200]} 300
  near (sum w "water") 80 1e-6 && w.areas.all (fun (a : Area) => a.at_.z + a.size.z/2 < 3.01) && 2.5 < (at_ w "a").z
-- Somebody digs in a dune and keeps the sand. Nothing gets lost. Somebody without the stat `dig` gets none.
#guard let game (dig : Float) := run (cells (land 8 8 6 fun x y z => if z = 0 then "rock" else if x = 4 && y = 4 then "sand" else "air") goods ++ hold (say 0 "dig" none "" ⟨1,0,-0.2⟩) 1)
            {things := #[{block "a" ⟨2.5,4.5,1.5⟩ ⟨0.5,0.5,1⟩ with stats := [("dig",dig)]}]} 80
  let bulk (w : World) : Float := w.all.foldl (fun s ((_,t) : Nat × Thing) => if t.fact? "stuff" == some "sand"
            then t.parts.foldl (fun s (p : Part) => match p.shape with | .box b => s + b.x*b.y*b.z | _ => s) s else s) 0
  1 ≤ have_ (game 20) "a" "sand" && near (bulk (game 20) + (have_ (game 20) "a" "sand").real) 5 1e-6 && near (bulk (game 0)) 5 1e-6
-- Fire runs over the oil and hurts what stands in it. Without the spark nothing happens.
#guard let game (spark : String) := run (cells (land 10 3 4 fun x _ z => if z = 0 then "rock" else if z = 1 then (if x = 0 then spark else "oil") else "air") ++
            hazards [("fire",20,"fire")]) {things := #[{block "a" ⟨5.5,1.5,1.6⟩ ⟨0.8,0.8,1⟩ with meters := [("health",⟨100,100,0⟩)]}]} 300
  sum (game "flame") "oil" == 0 && level (game "flame") "a" "health" < 90 && level (game "oil") "a" "health" == 100
-- A roof falls where it is too wide, and hurts who stands below. Ice melts at a fire.
#guard let game (x : Nat) := level (run (cells (land 10 3 6 fun a _ z => if z = 0 || a = 0 then "rock" else if z = 4 && a < x then "roof" else "air"))
            {things := #[person "a" ⟨5.5,1.5,2.1⟩]} 40) "a" "health"
  game 6 == 70 && game 3 == 100
#guard let game (burning : String) := sum (run (cells (land 4 4 3 fun _ _ z => if z = 0 then "rock" else if z = 1 then "ice" else "air"))
            {things := #[{block "a" ⟨2,2,2.3⟩ ⟨0.4,0.4,0.4⟩ with facts := [("burning",burning)]}]} 100) "water"
  0 < game "yes" && game "no" == 0
-- Rain fills a pit, a drain takes water out of it, and a tap pours it.
private def pit (rains : Option (String × Float)) : Land := {land 6 6 4 fun x y z => if z = 0 || x = 0 || x = 5 || y = 0 || y = 5 then "rock" else "air" with rains}
private def tap (s : String) (goods : List (String × Nat)) : Thing := {block "tap" ⟨1.5,1.5,if s == "drain" then 1.3 else 2⟩ ⟨0.4,0.4,0.4⟩ with stats := [(s,4)],facts := [("pours","water")],goods}
#guard let game (kind : String) := run (cells (pit (some ("water",0.2)))) {things := #[tap "drain" []],areas := #[{name := "rain",kind,at_ := ⟨3,3,10⟩,size := ⟨6,6,20⟩}]} 200
  0 < sum (game "rain") "water" && 1 ≤ have_ (game "rain") "tap" "water" && sum (game "mist") "water" == 0
#guard let w := run (cells (pit none)) {things := #[tap "spout" [("water",9)]]} 200; sum w "water" == 9 && have_ w "tap" "water" == 0

-- A swinging gate opens by hand and stays closed under a lock. The one with the key can lock it again.
private def gate (facts : List (String × String)) : Thing := {block "gate" ⟨1,0,1⟩ ⟨0.1,1,2⟩ with stats := [("door",0.5),("swing",-90),("hingey",-0.5)],facts}
#guard let game (facts : List (String × String)) (o : List (Float × Order)) := run (switches ++ doors ++ script o) {things := #[lone [] [("key",1)],floor,gate facts]} 90
  let press := (1,say 0 "press" (some 2))
  let turned (w : World) : Bool := near ((w.things.getD 2 default).frame.ex.x) 0 0.01
  turned (game [] [press]) && !turned (game [("lock","key")] [press]) && turned (game [("lock","key")] [(0.5,say 0 "unlock" (some 2)),press]) &&
    !turned (game [("lock","key")] [(0.3,say 0 "unlock" (some 2)),(0.6,say 0 "lock" (some 2)),press])
-- Somebody ties a rope to a hook and hangs, and a winch pulls up. Too far away it does not work.
#guard let game (x : Float) := run (joints kinds ++ script [(0,say 1 "join" (some 0) "rope")] ++
          hold (say 1 "reel" none "" {} (-0.5)) 0.5) {things := #[block "hook" ⟨0,0,4⟩ ⟨0.1,0.1,0.1⟩,block "a" ⟨x,0,2.6⟩ ⟨0.5,0.5,1⟩ 50]} 60
  3 < (at_ (game 0) "a").z && (at_ (game 9) "a").z < 0
-- Half of the throttle gives a slower car.
#guard let drive (x : Float) := (at_ (run (joints kinds ++ Rule.each "lever" (·.name == "wheel") fun _ i _ => #[.mark {who := i,stat := "throttle",times := x}]) (car 9) 120) "car").x.abs
  0.3 < drive 0.5 && drive 0.5 < 0.8*drive 1 && drive 0 < 0.3*drive 0.5
-- Buckets move water, and a blow breaks a cell like a pick.
private def pond : Land := land 6 6 4 fun x y z => if z = 0 || x = 0 || x = 5 || y = 0 || y = 5 then "rock" else if x = 1 && z = 1 then "water" else "air"
private def bucket (goods : List (String × Nat)) : Thing := {block "a" ⟨3.5,2.5,2.5⟩ ⟨0.5,0.5,0.5⟩ with goods,stats := [("most:water",2)]}
#guard let game (bag : List (String × Nat)) (o : Order) := run (cells pond goods ++ script [(0.5,o)]) {things := #[bucket bag]} 60
  let (up,down) := (game [] (say 0 "scoop" none "" ⟨-2,0,-1⟩ 9),game [("water",1)] (say 0 "pour" none "water" ⟨0,1,-1⟩))
  let none_ := game [] (say 0 "pour" none "water" ⟨0,1,-1⟩)
  let all (w : World) : Float := sum w "water" + (have_ w "a" "water").real
  all up == 4 && 1 ≤ have_ up "a" "water" && have_ up "a" "water" ≤ 2 && sum down "water" == 5 && have_ down "a" "water" == 0 && sum none_ "water" == 4
#guard let game (amount : Float) := (record (cells pond goods ++ Rule.of "blow" fun w => if w.steps == 20 then w.all.filterMap fun (i,t) =>
            if t.name.endsWith "rock" then some (.hit {target := i,amount,kind := "blast",at_ := ⟨2.5,2.5,0.9⟩}) else none else #[]) {} 40).1
  have_ (game 10) "pile" "stone" == 1 && have_ (game 9) "pile" "stone" == 0

/-! ## Light, fire, air, food and growth -/

private def lit (name : String) (at_ : Vec) : Thing := {block name at_ ⟨0.2,0.2,0.2⟩ with meters := [("light",⟨0,1,0⟩),("wet",⟨0,1,0⟩)]}
#guard let game (h : Float) : World := run (light ++ wets) {things := #[{name := "clock",stats := [("day",1)],meters := [("hour",⟨h,24,0⟩)]},floor,lit "out" ⟨9,0,0.2⟩,lit "in" ⟨0,0,0.2⟩,
            block "roof" ⟨0,0,3⟩ ⟨6,6,0.2⟩,
      {block "lamp" ⟨0,1,1⟩ ⟨0.1,0.1,0.1⟩ with stats := [("glow",4)]}],areas := #[{name := "rain",kind := "rain",at_ := ⟨0,0,10⟩,size := ⟨60,60,20⟩}]} 400
  near (level (game 12) "out" "light") 1 0.01 && level (game 0) "out" "light" < 0.1 && near (level (game 0) "in" "light") 0.69 0.02 && near (level (game 0) "out" "wet") 0.5 0.01 &&
            level (game 0) "in" "wet" == 0
private def wood (n : String) (x : Float) (wet : Float := 0) : Thing := {block n ⟨x,0,0.5⟩ ⟨1,1,1⟩ with meters := [("heat",⟨0,2,0⟩),("health",⟨50,50,0⟩),("wet",⟨wet,1,0⟩)],stats := [("burns",6)]}
-- Fire goes from one thing to the next one, not over a gap and not to a wet one. Then it ends.
#guard let game (wet : Float) := run (blaze ++ hazards [("fire",5,"fire")]) {things := #[floor,{wood "a" 0 with facts := [("burning","yes")],meters := [("heat",⟨2,2,0⟩),
            ("health",⟨50,50,0⟩)]},wood "b" 1.3 wet,wood "c" 6]} 500
  ["a","b","c"].map (fact (game 0) · "burning") == ["burnt","burnt",""] && fact (game 1) "b" "burning" == "" && (game 0).areas.isEmpty && level (game 0) "c" "health" == 50
private def diver (n : String) (z : Float) : Thing := {block n ⟨0,0,z⟩ ⟨0.5,0.5,1⟩ with meters := [("health",⟨100,100,0⟩),("breath",⟨2,10,0⟩)]}
-- A diver loses breath and then health. Somebody above the water does not.
#guard let w := run (around [{meter := "breath",places := [("water",-1)],else_ := 5,harm := 10}])
            {areas := #[{name := "sea",kind := "water",at_ := ⟨0,0,-5⟩,size := ⟨40,40,10⟩,density := 1000}],things :=
          #[diver "low" (-3),diver "high" 3]} 200
  near (level w "low" "health") 70 2 && level w "high" "breath" == 10 && level w "high" "health" == 100
#guard let w := run (eat goods ++ script [(0.5,say 0 "eat" none "apple"),(1,say 0 "eat" none "ore"),(1.5,say 0 "eat" none "apple")]) {things := #[{lone [] [("apple",1),
            ("ore",1)] with meters := [("food",⟨0,10,0⟩)]}]} 80
  level w "a" "food" == 4 && have_ w "a" "apple" == 0 && have_ w "a" "ore" == 1
private def crop : Grower := {name := "corn",seconds := 5,needs := [("wet",0.1,0.02)],patience := 4,gives := [("grain",2)],again := some 2,most := 2,bonus := 1}
private def sprout (n : String) (x wet : Float) (kind := "corn") : Thing := {block n ⟨x,0,0.3⟩ ⟨0.2,0.2,0.6⟩ with facts := [("grows",kind)],meters := [("wet",⟨wet,1,0⟩),("mood",⟨0,1,0⟩)]}
-- Care gives a larger harvest. The second harvest is the last one, and a dry plant withers.
#guard let game (care : Bool) := record (grow [crop] ++ hold (say 0 "work" (some 2)) (if care then 0 else 999) ++ hold (say 0 "reap" (some 2)) 7)
            {things := #[person "a" ⟨0,0,1.1⟩,floor,sprout "p" 0.8 1,sprout "q" (-4) 0]} 400
  have_ (game true).1 "a" "grain" == 6 && have_ (game false).1 "a" "grain" == 4 && happened (game true).2 "withered" == 1 && happened (game true).2 "reaped" == 2 && (game true).1.all.size == 2
#guard let game (spreads : Float) := (run (grow [{name := "weed",seconds := 2,spreads,crowd := 4}]) {things := #[floor,sprout "p" 0 1 "weed"]} 600).all.size; 3 < game 3 && game 0 == 2

/-! ## Pipes of water, mirrors, threads that tear, and a land from a seed -/

-- Two basins with a wall between them. A pipe makes them level, a pump fills the higher one, and a closed pipe does nothing.
private def twin : Land := land 11 3 8 fun x _ z => if z = 0 || x = 0 || x = 10 || x = 5 then "rock" else if x < 5 && z < 6 then "water" else "air"
private def ends (stat on : String) (x y : Float) : Array Thing := #[{block "end" ⟨x,1.5,1.5⟩ ⟨0.4,0.4,0.4⟩ with stats := [(stat,20)],ties := [(1,"flow",1)],facts := [("on",on)]},
  block "other" ⟨y,1.5,1.5⟩ ⟨0.4,0.4,0.4⟩]
private def water (w : World) (from_ to : Float) : Float := w.areas.foldl (fun s (a : Area) => if a.kind == "water" && from_ < a.at_.x && a.at_.x < to then s + a.size.x*a.size.y*a.size.z else s) 0
#guard let game (stat on : String) (x y : Float) := let w := run (cells twin) {things := ends stat on x y} 400; (water w 0 5,water w 5 10)
  let (a,b) := game "pipe" "yes" 4.5 6.5
  let (c,d) := game "pipe" "yes" 6.5 4.5
  a + b == 60 && (a - b).abs ≤ 24 && c + d == 60 && (c - d).abs ≤ 24 && game "pipe" "no" 4.5 6.5 == (60,0) && (let (a,b) := game "pump" "yes" 4.5 6.5; a < 12 && a + b == 60)
-- A mirror sends the light of a lamp around a wall. Without the mirror it stays dark. A cave has no light of the day.
private def mirror (x y : Float) (heading : Float) (part : Float) : Thing := {block "mirror" ⟨x,y,1⟩ ⟨0.1,2,2⟩ with frame := upright ⟨x,y,1⟩ heading,stats := [("mirror",part)]}
private def nightClock : Thing := {name := "clock",stats := [("day",1)],meters := [("hour",⟨0,24,0⟩)]}
#guard let game (part : Float) := level (run (light 0.25 0.4 0) {things := #[nightClock,{block "lamp" ⟨2,-2,1⟩ ⟨0.1,0.1,0.1⟩ with stats := [("glow",12)]},block "wall" ⟨2.5,0,1⟩ ⟨5,0.1,4⟩,
            mirror 6 0 180 part,lit "a" ⟨2,2,1⟩]} 20) "a" "light"
  near (game 1) (1 - 80.0.sqrt/12) 0.03 && near (game 0.5) (0.5*(1 - 80.0.sqrt/12)) 0.03 && game 0 == 0
#guard let game (roof : Float) := level (run light {things := #[floor,lit "a" ⟨0,0,0.2⟩,block "roof" ⟨0,0,3⟩ ⟨roof,roof,0.2⟩,block "w" ⟨3,0,1.5⟩ ⟨0.2,6,3⟩,block "e" ⟨-3,0,1.5⟩ ⟨0.2,6,3⟩,
            block "n" ⟨0,3,1.5⟩ ⟨6,0.2,3⟩,block "s" ⟨0,-3,1.5⟩ ⟨6,0.2,3⟩]} 20) "a" "light"
  game 8 == 0 && game 1 > 0.1
-- A beam goes over two mirrors to a sensor. A body in its way switches the sensor off.
#guard let game (block_ : Array Thing) := fact (run rays {things := #[{block "source" ⟨0,0,1⟩ ⟨0.2,0.2,0.2⟩ with stats := [("ray",30)]},mirror 5 0 135 1,mirror 5 5 (-135) 1,
            {block "eye" ⟨0,5,1⟩ ⟨0.2,1,0.2⟩ with stats := [("sensor",1)]}] ++ block_} 10) "eye" "on"
  game #[] == "yes" && game #[block "b" ⟨5,2.5,1⟩ ⟨0.5,0.5,0.5⟩] != "yes"
-- A load too heavy pulls a thread apart. An elastic band stretches by the weight over the spring. A rod pushes too.
private def hung (kind : Joint) (mass : Float) (z : Float := 2) : World × Array (Float × Event) :=
  record (joints [kind]) {things := #[block "hook" ⟨0,0,4⟩ ⟨0.1,0.1,0.1⟩,{block "load" ⟨0,0,4-z⟩ ⟨0.2,0.2,0.2⟩ mass with ties := [(0,kind.name,2)]}]} 400
#guard happened (hung {name := "thread",kind := .rope,strength := 100} 15).2 "broke" == 1 && happened (hung {name := "thread",kind := .rope,strength := 100} 8).2 "broke" == 0
#guard near (at_ (hung {name := "band",kind := .rope,spring := 196,damping := 40} 10).1 "load").z 1.5 0.02 && near (at_ (hung {name := "rod",kind := .rod} 10 2).1 "load").z 2 0.02
-- A stroke through the middle of a rope cuts it, and a stroke beside it does not.
#guard let (ties,e) := rope 3 0 ⟨0,0,4⟩ ⟨0,0,2⟩ 2
  let game (z : Float) := record (joints kinds ++ script [(0.5,say 2 "cut" none "" ⟨1,0,z⟩)]) {things := #[block "hook" ⟨0,0,4⟩ ⟨0.1,0.1,0.1⟩,{block "load" ⟨0,0,2⟩ ⟨0.3,0.3,0.3⟩ 5 with ties := [e]},
            block "a" ⟨-0.5,0,2.5⟩ ⟨0.3,0.3,0.3⟩] ++ ties} 40
  happened (game 0).2 "broke" == 1 && happened (game 5).2 "broke" == 0 && (at_ (game 0).1 "load").z < 1.9
-- A sheet tears under a load, and one with diagonals keeps its form.
#guard let thing (strength : Float) := record (joints [{name := "rope",kind := .rope,strength}])
            {things := #[block "l" ⟨0,0,4⟩ ⟨0.1,0.1,0.1⟩,block "r" ⟨0,1,4⟩ ⟨0.1,0.1,0.1⟩] ++ (sheet 2 ⟨0,0,4⟩ ⟨0,1,0⟩ ⟨0,0,-1⟩ 2 2 0.3 [(0,0),(2,1)]).modify 7 fun t => {t with mass := 10}} 60
  0 < happened (thing 40).2 "broke" && happened (thing 4000).2 "broke" == 0
#guard (sheet 0 {} ⟨1,0,0⟩ ⟨0,0,-1⟩ 2 2 (brace := true)).foldl (fun n t => n + t.ties.length) 0 == 12 + 8
private def soils : Array Stuff := stuffs ++ #[{name := "ore",phase := .solid,density := 4000,firm := 5,hard := 2,good := "ore"},
            {name := "wood",phase := .solid,density := 600},{name := "grass",phase := .solid,density := 1500}]
private def terrain : Terrain where
  ground := 11
  layers := [("grass",1),("rock",99)]
  veins := [{stuff := "ore",hosts := ["rock"],low := 3,high := 6,count := 30}]
  caves := [{low := 4,high := 8,count := 3}]
  hollows := [{stuff := "water",low := 5,high := 6,count := 3,radius := 2}]
  shrubs := [{stuff := "wood",on := ["grass"],count := 20,tall := 3}]
  home := [((2,0,0),"wood")]
private def country (seed : Nat) : Ground := terrain.make (Law.make 32 32 20 soils) seed
#guard let (g,h) := (country 1,country 2)
  g.cells == (country 1).cells && g.cells != h.cells && 0 < g.count "ore" && 0 < g.count "water" && 3 < g.count "wood" && (g.depths "ore").any (fun (a,b) => 0 < a && b < 12) &&
      g.count "rock" < 32*32*11 &&
    g.start 18 16 g.home.2.2 == "wood" && g.start 16 16 g.home.2.2 == "air" && g.start 16 16 (g.home.2.2-1) == "grass" && (terrain.make (Law.make 32 32 20 stuffs) 1).count "ore" == 0
-- Somebody stands on the land of a seed. A weak tool breaks ore but gets none.
#guard let g := country 1
  let w := run (cells {law := g.law,start := g.start}) {things := #[person "a" ⟨16.5,16.5,g.home.2.2.real + 1.2⟩]} 60; near (at_ w "a").z (g.home.2.2.real + 1.1) 0.02
#guard let game (tier : Float) := have_ (run (cells {land 3 3 2 (fun x _ z => if x = 2 && z = 1 then "ore" else "air") with law := Law.make 3 3 2 soils} goods ++ hold (say 0 "dig" none "" east) 0.5)
            {things := #[{block "a" ⟨1,1.5,1.5⟩ ⟨0.4,0.4,0.4⟩ with stats := [("dig",20),("tier",tier)]}]} 40) "a" "ore"
  game 2 == 1 && game 1 == 0

/-! ## Creatures, sleep, places in a bag, and wishes -/

private def beast : Thing := {ball "bat" {} 0.3 5 with side := "wild",meters := [("health",⟨20,20,0⟩)]}
private def den (lamp : Float) : World := {things := #[nightClock,floor,{person "a" ⟨0,0,1.1⟩ with stats := [("lures",1)]}] ++
  (if 0 < lamp then #[{block "lamp" ⟨0,0,9⟩ ⟨0.1,0.1,0.1⟩ with stats := [("glow",lamp)]}] else #[])}
private def bats : Haunt := {thing := beast,every := 1,near := 5,far := 12,light := (0,0.3),crowd := 3}
private def wild (w : World) : Nat := w.all.foldl (fun n ((_,t) : Nat × Thing) => if t.side == "wild" then n + 1 else n) 0
-- They come in the dark, not nearer than five meters, and up to the crowd. Bright light and the wrong time of the day keep them away.
#guard let game (h : Haunt) (lamp : Float) := run (haunts [h]) (den lamp) 600
  wild (game bats 0) == 3 && (game bats 0).all.all (fun (_,t) => t.side != "wild" || 4.7 < (t.at_ - ⟨0,0,1.1⟩).length) && wild (game bats 60) == 0 &&
      wild (game {bats with when_ := some ("phase",["noon"])} 0) == 0 &&
    wild (game {bats with high := (5,9)} 0) == 0 && wild (game {bats with ground := ["rock"]} 0) == 0 && wild (game {bats with from_ := 60} 0) == 0
-- Far from everybody they go away again. In the light of the day they burn by the meter of their light.
#guard let w := den 0; wild (run (haunts [{bats with crowd := 0,leaves := 20}]) {w with things := w.things.push {beast with frame := {at_ := ⟨24,0,0.3⟩},facts := [("haunt","bat")]}} 9) == 0
#guard let game (hour : Float) := run (light ++ around [{meter := "health",places := [],else_ := -5,while_ := some ("light",0.8,1)}])
            {things := #[{nightClock with meters := [("hour",⟨hour,24,0⟩)]},floor,{beast with frame := {at_ := ⟨0,0,0.3⟩},meters := [("health",⟨20,20,0⟩),("light",⟨0,1,0⟩)]}]} 80
  level (game 12) "bat" "health" < 12 && level (game 0) "bat" "health" == 20
-- A mind of another rule drives them: nothing of it knows where they came from.
private def hunter : Pilot := {name := "hunter",tricks := [{verb := "bite",far := 1.5}]}
#guard let bat : Thing := {person "bat" {} with side := "wild",facts := [("mind","hunter")]}
  let w := run (walk ++ haunts [{bats with thing := bat,every := 0.1,crowd := 1}] ++ strikes [{verb := "bite",amount := 10,reach := 1.6}] ++ fighters [hunter])
            {(den 0) with things := #[nightClock,floor,{person "a" ⟨0,0,1.1⟩ with side := "x",stats := [("lures",1)]}]} 400
  wild w == 1 && level w "a" "health" < 100
-- An animal follows the one who feeds it with what it likes.
#guard let game (good : String) := run (trade ++ tame ++ script [(0.5,say 0 "give" (some 1) good {} 2)])
            {things := #[{person "a" ⟨0,0,1.1⟩ [("corn",2),("ore",2)] with side := "x"},{ball "pig" ⟨0.9,0,1⟩ 0.4 20 with meters := [("trust",⟨0,2,0⟩)],facts := [("likes","corn")]}]} 40
  let owned (w : World) : Bool := (w.thing? 1).any fun t => t.side == "x" && t.tie 0 "owner" == 1
  owned (game "corn") && !owned (game "ore")
-- Sleep in a bed: nothing else is possible, and rest, a blow or a call ends it. Without a bed nobody sleeps.
private def sleeper (bed : Float) : World := {things := #[{person "a" ⟨0,0,1.1⟩ with meters := [("rest",⟨0,4,0⟩),("health",⟨100,100,0⟩)]},floor,
    {block "bed" ⟨1.2,0,0.3⟩ ⟨1,1,0.6⟩ with stats := [("bed",bed)]},person "b" ⟨0,1,1.1⟩]}
#guard let game (bed : Float) (o : List (Float × Order)) (n : Nat) := record (walk ++ sleeps ++ script ((0.5,say 0 "sleep" (some 2)) :: o) ++ hold (say 0 "go" none "" ⟨0,-1,0⟩) 1 ++
      Rule.of "blow" fun w => if w.steps == 70 && n == 99 then #[.hit {target := 0,amount := 5}] else #[]) (sleeper bed) n
  let still (r : World × Array (Float × Event)) : Bool := (at_ r.1 "a").y.abs < 0.01
  let woke (r : World × Array (Float × Event)) : Nat := happened r.2 "woke"
  still (game 1 [] 150) && woke (game 1 [] 150) == 0 && woke (game 1 [] 240) == 1 && woke (game 2 [] 150) == 1 && !still (game 2 [] 150) && !still (game 0 [] 150) &&
    happened (game 1 [] 99).2 "woke" "hurt" == 1 && happened (game 1 [(1,say 3 "wake" (some 0))] 80).2 "woke" "called" == 1 && level (game 1 [] 240).1 "a" "rest" == 4
-- Places: new goods fill stacks, a part of a stack moves, two stacks change, and nothing gets lost.
private def sack (l : List (String × Nat)) (facts : List (String × String) := []) : Thing := {name := "a",goods := l,facts,stats := [("places",4),("slots",4),("grid",2)]}
#guard let game (l : List (Float × Order)) (facts : List (String × String) := []) := let w := run (places goods ++ script l) {things := #[sack [("ore",13),("sand",5)] facts]} 60
            (List.range 4).map fun k => fact w "a" s!"place:{k+1}"
  game [] == ["10 ore","3 ore","5 sand",""] && game [(0.5,say 0 "arrange" none "1 4" {} 4),(1,say 0 "arrange" none "2 3" {} 0)] == ["6 ore","5 sand","3 ore","4 ore"] &&
    game [(0.5,say 0 "arrange" none "2 1" {} 0),(1,say 0 "arrange" none "4 1" {} 0),(1.2,say 0 "arrange" none "1 9")] == ["10 ore","3 ore","5 sand",""] &&
    game [(0.5,say 0 "arrange" none "1 4" {} 0)] [("keeps:4","sand")] == ["10 ore","3 ore","5 sand",""]
-- A recipe with a pattern looks at the places.
private def pick : List Craft := [.laid "pick" [["ore","sand"],["","ore"]] [("pick",1)] ""]
#guard let game (from_ : String) := have_ (run (places goods ++ craft pick goods ++ script [(0.5,say 0 "arrange" none from_ {} 1),(1,say 0 "make" none "pick")] ++ hold (say 0 "work") 1.2)
          {things := #[sack [("ore",2),("sand",1)]]} 140) "a" "pick"
  game "1 4" == 1 && game "1 3" == 0
-- Wishes: a belt brings bread, the hatch gets coins and a dirty plate comes back. Without bread the guests go and it costs a fine.
private def menu : Stream := {hatch := "hatch",dishes := [{good := "bread",price := 5,tip := 4,patience := 4,back := some ("dirt",1)}],every := 3,most := 2,total := 3,fine := 2}
#guard let game (bread : Nat) := record (wishes menu ++ convey)
            {things := #[{block "hatch" ⟨2,0,0.5⟩ ⟨1,1,1⟩ with goods := [("coin",3)]},
                {block "belt" ⟨0,0,0.5⟩ ⟨1,1,1⟩ with goods := [("bread",bread),("ore",2)],stats := [("belt",2)],ties := [(0,"flow",1)]}]} 600
  let (w,l) := game 9
  happened l "served" == 3 && happened l "missed" == 0 && have_ w "hatch" "dirt" == 3 && have_ w "belt" "bread" == 6 && have_ w "belt" "ore" == 2 && 3 + 15 ≤ have_ w "hatch" "coin" &&
      have_ w "hatch" "coin" ≤ 30 &&
    happened (game 0).2 "missed" == 3 && have_ (game 0).1 "hatch" "coin" == 0
#guard let kinds (bag : Bool) := ((record (wishes {menu with total := 4,every := 0.1,most := 9,bag,dishes := [{good := "bread"},{good := "corn"}]})
            {things := #[{name := "hatch"}]} 60).2.filter (·.2.kind == "wished")).map (·.2.what)
  (kinds true).count "bread" == 2 && (kinds false).size == 4

-- A computer player digs wood, puts a bench down, makes a pick there and gets stone with it. Without wood in the land it gets nothing.
private def works : List Craft := [{name := "bench",takes := [("wood",1)],gives := [("bench",1)]},{name := "pick",takes := [("wood",2)],gives := [("pick",1)],at_ := "bench"}]
private def found : List Source := [{good := "wood",stuff := "wood"},{good := "stone",stuff := "rock",tool := "pick"}]
private def kit : List Good := [{name := "pick",slot := "hand",gives := [("tier",1,1)]}]
private def wilds (tree : String) : Land :=
  let stuffs : Array Stuff := #[{name := "air",phase := .gas,density := 1.2},{name := "soil",phase := .solid,density := 1500},{name := "wood",phase := .solid,density := 600,good := "wood"},
    {name := "rock",phase := .solid,density := 2500,good := "stone",hard := 1}]
  {law := Law.make 20 12 8 stuffs,start := fun x y z => if z = 0 then "soil" else if x = 12 && z = 1 then "soil"
            else if 15 ≤ x && z < 4 then "rock" else if (x = 4 || x = 9) && y % 5 == 3 && z < 4 then tree else "air"}
#guard let game (tree goal : String) (n : Nat) := record (walk ++ cells (wilds tree) ++ craft works ++
              wear kit ++ store ++ build [("bench",{block "bench" {} ⟨0.9,0.9,0.9⟩ with stats := [("bench",1),("store",1)]})] ++
              miners works found [("bench","bench",0.45)]) {things := #[{person "a" ⟨6.5,6.5,2.2⟩ with facts := [("goal",goal)]}]} n
  let w := (game "wood" "2 stone" 1400).1
  have_ w "a" "stone" == 2 && have_ w "a" "pick" == 1 && have_ (game "air" "2 stone" 800).1 "a" "stone" == 0 && 0 < happened (game "wood" "1 gold" 300).2 "stuck" "gold"

/-! ## Ice, moving floors, lanes, and the other joints -/

private def ground (grip : Float) (belt : Vec := {}) : Thing := {block "ground" ⟨10,0,-0.5⟩ ⟨40,10,1⟩ with parts := #[{shape := .box ⟨40,10,1⟩,grip,belt}]}
-- A crate slides over ice up to the wall and stops soon on stone. A crate fills a hollow, and the next one slides over it.
#guard let game (grip : Float) := (at_ (run (Rule.of "push" fun w => if w.steps == 20 then #[.kick 1 ⟨4,0,0⟩] else #[]) {things := #[ground grip,block "c" ⟨0,0,0.25⟩ ⟨0.5,0.5,0.5⟩ 10,
            block "wall" ⟨12,0,1⟩ ⟨1,9,2⟩]} 240) "c").x
  near (game 0) 11.25 0.03 && game 1 < 3
#guard let box (x : Float) : Thing := {block s!"c{x}" ⟨x,0,0.5⟩ ⟨0.98,0.98,1⟩ 10 with upright := true}
  let w := run (Rule.of "push" fun w => if w.steps < 40 then #[] else if w.steps < 240
      then #[.kick 2 ⟨0.5 - ((w.thing? 2).map (·.velocity.x)).getD 0,0,0⟩] else #[.kick 3 ⟨1 - ((w.thing? 3).map (·.velocity.x)).getD 0,0,0⟩])
            {things := #[block "l" ⟨-5,0,-0.5⟩ ⟨10,4,1⟩,block "r" ⟨6.05,0,-0.5⟩ ⟨10,4,1⟩,box (-1),box (-3),block "bed" ⟨0,0,-1.5⟩ ⟨20,4,1⟩]} 480
  (w.thing? 2).any (fun t => near t.at_.z (-0.5) 0.03) && (w.thing? 3).any fun t => 1 < t.at_.x && near t.at_.z 0.5 0.05
-- A moving floor carries a crate and somebody who stands. Lanes side by side and a bridge over them do not mix.
#guard let w := run walk {things := #[ground 1 ⟨1,0,0⟩,block "c" ⟨0,0,0.25⟩ ⟨0.5,0.5,0.5⟩ 10,{person "a" ⟨0,2,1.1⟩ with parts := #[{shape := .capsule 0.3 1.4}]}]} 120; near (at_ w "c").x 3 0.2 &&
            near (at_ w "a").x 3 0.3
#guard let lane (n : String) (to : Nat) (g : String) : Thing := {name := n,goods := if g == "" then [] else [(g,3)],stats := [("belt",4)],ties := [(to,"flow",1)]}
  let w := run convey {things := #[lane "a" 2 "ore",lane "b" 3 "sand",lane "over" 4 "",lane "under" 5 "",{name := "x"},{name := "y"}]} 160
  have_ w "x" "ore" == 3 && have_ w "y" "sand" == 3 && have_ w "x" "sand" == 0 && have_ w "y" "ore" == 0
-- A ball joint swings but does not turn a corner away, a slide runs to its stop, and a spring brings a hinge back.
private def pair (j : Joint) (at_ v : Vec) : World := run (joints [j] ++ Rule.of "kick" fun w => if w.steps == 1 then #[.kick 1 v] else #[])
  {gravity := 0,things := #[block "base" {} ⟨0.5,0.5,0.5⟩,{block "arm" at_ ⟨0.5,0.3,0.3⟩ 5 with ties := [(0,j.name,1)]}]} 160
#guard let w := pair {name := "j",kind := .ball,at_ := some ⟨-1,0,0⟩} ⟨1,0,0⟩ ⟨0,1,1⟩; near (at_ w "arm").length 1 0.03 && 0.3 < (at_ w "arm" - ⟨1,0,0⟩).length
#guard let game (travel : Float) := at_ (pair {name := "j",kind := .slide ⟨1,0,0⟩,travel} ⟨1,0,0⟩ ⟨1,2,0⟩) "arm"; near (game 0.5).x 1.5 0.05 && near (game 0.5).y 0 0.02 && 3 < (game 0).x
#guard let game (spring : Float) := (at_ (pair {name := "j",kind := .hinge ⟨0,0,1⟩,at_ := some ⟨-1,0,0⟩,spring,damping := 8*spring/40} ⟨1,0,0⟩ ⟨0,1,0⟩) "arm").y.abs; game 40 < 0.05 && 0.3 < game 0

/-! ## The other cases of jobs and growth -/

private def forge : List Craft := [{name := "nail",takes := [("iron",1)],gives := [("nail",1)],at_ := "forge",seconds := 1,needs := some "smith",spends := [("coal",1)]},
  {name := "clean",takes := [("ash",1)],at_ := "oven",seconds := 1}]
private def smithy (facts : List (String × String)) (coal : Float) : World :=
  {things := #[{person "a" ⟨0,0,1.1⟩ [("iron",1)] with facts},{block "forge" ⟨1,0,0.5⟩ ⟨1,1,1⟩ with stats := [("forge",1)],meters := [("coal",⟨coal,9,0⟩)]},floor]}
#guard let game (facts : List (String × String)) (coal : Float) : Nat × Float :=
         let w := run (craft forge ++ script [(0.5,say 0 "make" (some 1) "nail")] ++ hold (say 0 "work" (some 1)) 0.6) (smithy facts coal) 120
         (have_ w "forge" "nail",(level w "forge" "coal").round)
  game [("smith","yes")] 5 == (1,4) && game [] 5 == (0,5) && game [("smith","yes")] 0 == (0,0)
-- A spoiled oven needs work before it is free. A station tells why it stands.
#guard let game (n : Float) := have_ (run (craft forge ++ script [(0.5,say 0 "make" (some 1) "clean")] ++ hold (say 0 "work" (some 1)) n) {things := #[person "a" ⟨0,0,1.1⟩,
            {block "oven" ⟨1,0,0.5⟩ ⟨1,1,1⟩ with
            stats := [("oven",1)],goods := [("ash",1)]},floor]} 120) "oven" "ash"; game 0.6 == 0 && game 99 == 1
#guard let game (corn : Nat) (stats : List (String × Float)) := haltsOf (run (craft mill ++ mains)
            {things := #[{block "mill" {} ⟨1,1,1⟩ with goods := [("corn",corn)],stats := [("mill",1),("auto",1)] ++ stats}]} 60)
  game 0 [] == [(0,"starved")] && game 9 [("most:flour",0)] == [(0,"full")] && game 9 [("draw",5)] == [(0,"dark")] && game 9 [] == []
-- A lazy helper needs longer.
#guard let game (slack : Float) := have_ (run (walk ++ trade ++ store ++ craft recipes ++ helpers recipes (slack := slack)) (kitchen 1) 400) "oven" "bread"; game 0 == 1 && game 0.97 == 0
-- Exact numbers of stations, harvests, profit and bills from the same data.
#guard stationsFor? recipes [("dough",2)] == some [("knead",2),("flour",4)] &&
            stationsFor? [{name := "saw",takes := [("log",1)],gives := [("plank",4)],seconds := 2}] [("plank",6)] == some [("saw",3),("log",3/2)] &&
  stationsFor? recipes [("gold",1)] == none && (bookOf recipes).unmade == ["flour","log"]
#guard crop.harvests 20 == [5,7] && crop.harvests 4 == [] && crop.profit (fun _ => 3) 5 20 == 7 && crop.profit (fun _ => 3) 5 20 1 == 19 &&
            ({crop with again := none} : Grower).profit (fun _ => 3) 5 20 == 4
#guard billOf (fun k => if k == "wheel" then [("iron",2)] else [("wood",3),("iron",1)])
            [{name := "",kind := "wheel"},{name := "",kind := "wheel"},{name := "",kind := "body"}] == [("iron",5),("wood",3)]

private def season (s : String) : Thing := {name := "clock",stats := [("day",100)],facts := [("season",s)],meters := [("hour",⟨12,24,0⟩)]}
private def grown (g : Grower) (things : Array Thing) (n : Nat := 200) : World × Array (Float × Event) := record (grow [g]) {things} n
-- An animal eats from its bag while there is some. Growth stops in the wrong season, or the plant dies of it.
#guard let game (corn : Nat) := (grown {name := "hen",seconds := 3,needs := [("fed",0.1,1)],eats := [("corn","fed",2)]}
            #[{sprout "h" 0 0 "hen" with goods := [("corn",corn)],meters := [("fed",⟨0,2,0⟩)]}]).1
  have_ (game 3) "h" "corn" == 0 && (((game 3).thing? 0).any ripe) && !(((game 1).thing? 0).any ripe)
#guard let game (s : String) (dies : Bool) := grown {name := "rye",seconds := 2,when_ := some ("season",["spring"]),dies} #[season s,sprout "p" 0 1 "rye"]
  happened (game "spring" true).2 "ripe" == 1 && happened (game "winter" false).2 "ripe" == 0 && (game "winter" false).1.all.size == 2 && happened (game "winter" true).2 "withered" == 1
-- The body changes with the growth. Two ripe ones are necessary for a young one.
#guard let w := (grown {name := "oak",seconds := 4,stages := [(0.5,#[{shape := .box ⟨1,1,3⟩}])]} #[sprout "p" 0 1 "oak"]).1; (w.thing? 0).any fun t => t.parts.any fun p => p.shape == .box ⟨1,1,3⟩
#guard let game (n : Nat) := (grown {name := "pig",seconds := 1,spreads := 1,pair := true,crowd := 3} (#[floor,sprout "p" 0 1 "pig"] ++ if n = 2
            then #[sprout "q" 1 1 "pig"] else #[]) 400).1.all.size; 3 < game 2 && game 1 == 2
-- Rain cares for a crop like a person with water.
#guard let game (kind : String) := (record (wets ++ grow [{name := "rye",seconds := 3,needs := [("wet",0.1,0)]}]) {things := #[floor,sprout "p" 0 0 "rye"],areas :=
            #[{name := "sky",kind,at_ := ⟨0,0,5⟩,size := ⟨9,9,10⟩}]} 300).2
  happened (game "rain") "ripe" == 1 && happened (game "mist") "ripe" == 0
-- A coat keeps warm in the cold.
#guard let game (coat : List (String × Float)) := level (run (around [{meter := "warmth",places := [("fire",5)],else_ := -1}])
            {things := #[{block "a" {} ⟨1,1,1⟩ with stats := coat,meters := [("warmth",⟨5,9,0⟩)]}]} 80) "a" "warmth"
  near (game []) 3 0.1 && near (game [("warmth:else",-0.2)]) 4.6 0.1
-- On a small planet a load is before the chest, and a thing that falls out lies on the side of the holder.
#guard let w := run (walk ++ carry ++ piles goods ++ script [(1,say 1 "take" (some 2)),(0.5,say 1 "drop" none "ore" {} 1)])
            {gravity := 0,wells := [{at_ := {},radius := 20}],things := #[ball "planet" {} 20 0,{person "a" ⟨21.1,0,0⟩ [("ore",1)] with frame := upright ⟨21.1,0,0⟩ 0 ⟨1,0,0⟩},
      {block "crate" ⟨20.25,1,0⟩ ⟨0.5,0.5,0.5⟩ 5 with frame := upright ⟨20.25,1,0⟩ 0 ⟨1,0,0⟩}]} 120
  (w.thing? 2).any (·.on.any (·.1 == 1)) && 20.5 < (at_ w "crate").x && 20 < (at_ w "pile").length && (at_ w "pile").length < 20.5

/-! ## Computer players for mines and kitchens -/

-- Behind a wall with one gap, and on a ledge: somebody walks around, and climbs on soil from the bag or the hill.
private def maze (ledge : Bool) (bag : List (String × Nat)) (goal : String := "1 wood") : World × Array (Float × Event) :=
  let stuffs : Array Stuff := #[{name := "air",phase := .gas,density := 1.2},{name := "soil",phase := .solid,density := 1500,good := "soil",firm := if ledge then 10 else 0},
    {name := "wood",phase := .solid,density := 600,good := "wood"}]
  let l : Land := {law := Law.make 16 10 12 stuffs,start := fun x y z => if y = 5 && (x,z) == (if ledge then (10,8) else (12,5)) then "wood" else if z < 4 then "soil"
    else if !ledge && x = 8 && y ≠ 1 then "soil" else if ledge && 10 ≤ x && z < 8 then "soil" else "air"}
  record (walk ++ cells l ++ miners [] [{good := "wood",stuff := "wood"}] [] {stairs := ["soil"]}) {things := #[{person "a" ⟨4.5,5.5,5.2⟩ bag with facts := [("goal",goal)]}]} 500
#guard have_ (maze false []).1 "a" "wood" == 1 && have_ (maze true []).1 "a" "wood" == 1 && have_ (maze true [("soil",9)]).1 "a" "wood" == 1 && have_ (maze false [] "1 gold").1 "a" "wood" == 0

private def camp (hour : Float) (more : Array Thing) (goods : List (String × Nat)) (meters : List (String × Meter)) (c : Miner) (n : Nat) : World × Array (Float × Event) :=
  let stuffs : Array Stuff := #[{name := "air",phase := .gas,density := 1.2},{name := "soil",phase := .solid,density := 1500,good := "soil"},
    {name := "bush",phase := .solid,density := 600,good := "berry"}]
  let l : Land := {law := Law.make 12 12 10 stuffs,start := fun x y z => if z < 5 then "soil" else if x = 9 && y = 9 && z = 5 then "bush" else "air"}
  let food : List Good := [{name := "berry",food := [("fed",5)]},{name := "lamp"}]
  let t := person "a" ⟨4.5,4.5,6.2⟩ goods
  record (walk ++ cells l food ++ eat food ++ light ++ strikes [{verb := "punch",amount := 20,reach := 1}] ++ mortal ++
    build [("lamp",{block "lamp" {} ⟨0.2,0.2,0.2⟩ with stats := [("glow",8)]})] ++
    miners [] [{good := "berry",stuff := "bush"},{good := "soil",stuff := "soil"}] [] {c with stairs := ["soil"],goods := food})
    {things := #[{t with side := "x",facts := [("goal","3 soil")],meters := t.meters ++ meters},{name := "clock",stats := [("day",100)],meters := [("hour",⟨hour,24,0⟩)]}] ++ more} n
-- At night it sits in a hole with a roof, and by day it works.
#guard let roof (hour : Float) : Bool := let w := (camp hour #[] [] [] {night := some (20,6)} 400).1; (w.ray (at_ w "a") ⟨0,0,1⟩ 9 (· == 0)).isSome
  roof 22 && !roof 12
-- It looks for food when it is hungry, strikes back if it has a blow, and puts a lamp down in the dark.
#guard let (w,l) := camp 12 #[] [] [("fed",⟨2,10,0⟩)] {} 500; happened l "eaten" == 1 && 6 < level w "a" "fed"
#guard let wolf : Thing := {block "wolf" ⟨7,7,5.4⟩ ⟨0.8,0.8,0.8⟩ 20 with side := "y",meters := [("health",⟨40,40,0⟩)]}
  let left (arms : Option (String × Float)) : Bool := ((camp 12 #[wolf] [] [] {arms} 300).1.find? "wolf").isSome
  !left (some ("punch",1.3)) && left none
#guard let (w,l) := camp 0 #[] [("lamp",1)] [("light",⟨0,1,0⟩)] {lamp := some ("lamp",0.1,0.3)} 300; happened l "built" "lamp" == 1 && 0.5 < level w "a" "light"

-- A kitchen with four steps for one dish. Nobody tells the stations what to make: the helpers read the order at the hatch.
private def pies : List Craft := [{name := "serve pie",takes := [("bread",1),("plate",1)],gives := [("pie",1)],at_ := "bench"},
  {name := "bake",takes := [("dough",1)],gives := [("bread",1)],at_ := "oven",seconds := 2,alone := true},
  {name := "knead",takes := [("flour",2)],gives := [("dough",1)],at_ := "bench",seconds := 1},{name := "wash",takes := [("dirt",1)],gives := [("plate",1)],at_ := "sink",seconds := 1}]
private def orders : Stream := {hatch := "hatch",dishes := [{good := "pie",price := 5,patience := 60,back := some ("dirt",1)}],every := 8,most := 2,total := 3}
private def diner (wall : Bool) (team : List String) : World :=
  let s (n : String) (x y : Float) (stats : List (String × Float)) (g : List (String × Nat)) : Thing := {block n ⟨x,y,0.5⟩ ⟨1,1,1⟩ with stats := ("store",1) :: stats,goods := g}
  {things := #[floor,s "sack" (-4) 4 [] [("flour",20)],s "bench" (-4) 0 [("bench",1)] [],s "oven" (-4) (-4) [("oven",1)] [],s "bench 2" 4 (-4) [("bench",1)] [],
    s "sink" 4 4 [("sink",1)] [("plate",1)],s "hatch" 4 0 [("most:pie",9)] []] ++ (if wall then #[block "wall" ⟨0,0,1⟩ ⟨0.3,60,2⟩,s "counter" 0 0 [("counter",1)] []] else #[]) ++
    (team.zipIdx.map fun (r,k) => {person s!"h{k}" ⟨if k % 2 == 0 then -2 else 2,1,1.1⟩ with stats := [("walk",4),("helper",1)],facts := if r == "" then [] else [("roles",r)]}).toArray}
private def dine (n : Nat) (w : World) : World × Array (Float × Event) := record (walk ++ trade ++ store ++ craft pies ++ wishes orders ++ helpers pies) w n
#guard (plansOf (diner false []) pies "" []).isEmpty
#guard let w := dine 30 (diner false []) |>.1; (plansOf w pies "" []).map (fun (r,n) => (r.name,n)) == [("serve pie",1),("bake",1),("knead",1)]
-- Two helpers share the work: in kitchens with other places for everything they finish much earlier than one.
private def shifted (seed : Nat) (team : List String) : World :=
  let w := diner false team
  let u (i k : Nat) : Float := ((Lab.scramble (UInt64.ofNat (1000*seed + 10*i + k))).toNat % 1000).real/500 - 1
  {w with seed,things := (w.things.toList.zipIdx.map fun ((t,i) : Thing × Nat) => if i = 0 then t else {t with frame := {t.frame with at_ := t.at_ + ⟨u i 1,u i 2,0⟩}}).toArray}
private def last (w : World) : Float := (dine 2100 w).2.foldl (fun m (t,e) => if e.kind == "served" then t else m) 0
#guard (List.range 5).all fun seed => 20 < last (shifted seed ["",""]) && last (shifted seed ["",""]) + 8 < last (shifted seed [""])
-- Behind a wall they pass the goods over the counter, and one alone cannot.
#guard happened (dine 1300 (diner true ["",""])).2 "served" == 3 && happened (dine 1300 (diner true [""])).2 "served" == 0
-- Each has a role. With the wrong roles nothing gets done.
#guard let served (a b : String) : Nat := happened (dine 1100 (diner true [a,b])).2 "served"
  served "knead, bake" "serve pie, wash, serve" == 3 && served "knead" "serve" == 0

/-! ## Numbers for a team and a line -/

private def caps : List Limit := limitsOf pies [("bench",2),("oven",1),("sink",1)] 2 60 ["pie"]
#guard caps.map (fun l => (l.name,l.cap,l.uses)) == [("hands",120000,[3000]),("bench",120000,[2000]),("oven",60000,[2000]),("sink",60000,[1000])]
-- No team serves more than 30 pies in a minute, and only a second oven changes this.
#guard mostWithin [(5,100)] caps == 150 && reliefOf [(5,100)] caps == [("hands",0),("bench",0),("oven",50),("sink",0)]
#guard mostWithin [(3,9),(2,9)] [{name := "x",cap := 7,uses := [2,1]}] == 14 && mostWithin [(3,9)] [{name := "x",cap := 7,uses := [9]}] == 0
#guard splits ["a","b","c"] 2 == [[["a","b"],["c"]],[["a","c"],["b"]],[["a"],["b","c"]]] && splits ["a"] 2 == []
#guard useless [4,7,8,8] (1/2) == [3,4] && fitStars [([10,20,30,40],50),([5],0)] == [30,10]
private def quick (w : World) (_seed : Nat) : Rat := (happened (dine 700 w).2 "made" : Nat)
#guard let (l,x) := bestSplit quick (diner true ["",""]) ["knead","bake","wash"] 2 1; x == 2 && l.any fun r => r.contains "knead" && r.contains "bake"
#guard (gainsOf (quick · 0) (diner false [""]) [("slow",quicker "walk" 0.2),("same",id)]).map (·.1) == ["same","slow"]
#guard rateOf #[(1,{kind := "made",amount := 3}),(4,{kind := "made"}),(5,{kind := "broke"})] 6 (·.kind == "made") 2 == 0.25

#guard workOff 10 [("a",4),("b",4),("c",4)] == (["a","b"],[("c",2)],0) && workOff 10 [("a",4)] == (["a"],[],6) && workOff 0 [("b",1)] == ([],[("b",1)],0)

-- A belt finds its way around a block. Without a way there is none.
#guard let end_ (n : String) (x : Float) (g : List (String × Nat)) : Thing := {block n ⟨x,0.5,0.5⟩ ⟨1,1,1⟩ with goods := g,stats := [("belt",4)]}
  let w (wall : Float) : World := {things := #[floor,end_ "a" (-3.5) [("ore",3)],end_ "b" 3.5 [],block "wall" ⟨0,0,1⟩ ⟨0.5,wall,2⟩]}
  let lay (wall : Float) := layBelt? (w wall) 1 2 {block "belt" {} ⟨1,1,0.2⟩ with stats := [("belt",4)]} ⟨0,0,0.1⟩ 1
  (lay 90).isNone && (lay 5).any fun v => v.things.size == 16 && have_ (run convey v 800) "b" "ore" == 3

-- What a player can ever have, what a pick costs, and a recipe that makes something from nothing.
private def mined : List Stuff := [{name := "tree",phase := .solid,density := 600,good := "wood"},{name := "rock",phase := .solid,density := 2500,good := "stone",hard := 1}]
#guard let gets (r : List Craft) := getsOf r mined [] fun l => if l.contains "pick" then 1 else 0
  (gets works).contains "stone" && !(gets (works.take 1)).contains "stone"
#guard costOf works [("pick",2)] (fun n => if n == "pick" then ["bench"] else []) == ([("wood",5)],[("pick",2),("bench",1)])
-- A saw and glue that make planks from nothing: the exact search of `Exchange.audit` finds the cycle.
#guard let endless (glue : Nat) : Bool := match Exchange.audit ((bookOf [{name := "saw",takes := [("log",1)],gives := [("plank",4)]},
      {name := "glue",takes := [("plank",glue)],gives := [("log",1)]}]).toList.map (·.exchange)) (fun g => if g == "log" then 1 else 0) 50 with | .growth .. => true | _ => false
  endless 3 && !endless 4
#guard payback? 30 5 2 == some 10 && payback? 30 2 2 == none
#guard (terrain.fair? (Law.make 32 32 20 soils) [("ore",20)] 1 (margin := 2)).isSome && (terrain.fair? (Law.make 32 32 20 soils) [("gold",1)] 1).isNone &&
  (country 1).shorts [("gold",1)] 1 ["gold"] == []

/-! ## Builders of machines -/

private def shop : Shop where
  cell := 0.5
  kinds := [{name := "box",thing := block "" {} ⟨0.48,0.48,0.48⟩ 20},{name := "beam",thing := block "" {} ⟨1.48,0.2,0.2⟩ 15,size := (3,1,1),cost := 2},
    {name := "wheel",thing := {ball "" {} 0.25 5 with meters := [("charge",⟨9,9,0⟩)]},joint := "axle",cost := 3,strong := 1},
    {name := "dead wheel",thing := ball "" {} 0.25 5,joint := "axle"},{name := "gem",thing := block "" {} ⟨0.4,0.4,0.4⟩ 1}]
-- A box must come five meters away. The room ends at four meters, so nobody can simply start there.
private def ride_ : Mission (Array Link) where
  shop
  core := "box"
  rules := fun _ => joints [{name := "weld",kind := .weld,strength := 4000},{name := "axle",kind := .hinge ⟨0,1,0⟩,motor := 30,top := 10,burns := "charge",eats := 0.001}]
  start := {things := #[floor]}
  at_ := ⟨0,0,0.02⟩
  opens := [("beam",2),("wheel",4),("dead wheel",4)]
  budget := 20
  room := (8,5,4)
  seconds := 6
  goal := fun w i => (w.thing? i).any fun (t : Thing) => 5 < t.at_.x.abs
  near := fun w i => ((w.thing? i).map fun (t : Thing) => t.at_.x.abs/5).getD 0
  first := {parts := [{kind := "box",at_ := (3,2,1)}]}
private def truck (wheel : String) : Draft :=
  {parts := [{kind := "box",at_ := (3,2,1)},{kind := "beam",at_ := (2,2,0)},{kind := wheel,at_ := (2,1,0)},{kind := wheel,at_ := (2,3,0)},
    {kind := wheel,at_ := (4,1,0)},{kind := wheel,at_ := (4,3,0)}]}
#guard ride_.issues == [] && ride_.faults (truck "wheel") == [] && ride_.wins (truck "wheel") && !ride_.wins (truck "dead wheel") && !ride_.wins ride_.first && shop.costOf (truck "wheel").parts == 15
-- Each fault of a draft, and a draft with faults does not start.
#guard let l : List Placed := [{kind := "box",at_ := (3,2,1)},{kind := "box",at_ := (3,2,1)},{kind := "gold",at_ := (0,0,0)},{kind := "gem",at_ := (7,0,0)},{kind := "beam",at_ := (7,0,0)}]
  ride_.faults {parts := l} == [.unknown "gold",.closed "gem",.core,.outside 4,.overlap 0 1,.overlap 3 4,.loose 1,.loose 2,.loose 3,.loose 4] && !ride_.wins {parts := l}
#guard ({ride_ with budget := 9} : Mission _).faults (truck "wheel") == [.tooDear 15] && ({ride_ with weight := some 50} : Mission _).faults (truck "wheel") == [.tooHeavy] &&
  ({ride_ with opens := [("beam",1),("wheel",3)]} : Mission _).faults (truck "wheel") == [.tooMany "wheel"]
#guard ride_.needs (truck "wheel") == ["beam"] && (ride_.lean (truck "wheel")).parts.length < 6 && (ride_.steady (truck "wheel")).2 && ride_.neighbors (truck "wheel") == (4,4)
#guard everywhere [ride_] [truck "wheel"] == [[true]] && worthless shop [(ride_,[truck "wheel"])] == ["wheel","dead wheel","gem"]
-- From the box alone, a builder finds a car that drives. Without wheels it finds none.
#guard 2 ≤ (ride_.many {starts := 40,reads := 30,resets := 10} 3).countP (·.won) && !(({ride_ with opens := [("beam",2)]} : Mission _).search {starts := 15} 1).won

-- A builder who reads the failure takes a stronger part where a joint broke, and puts a tank beside the part that ran dry.
#guard let b : Builder := {starts := 1,reads := 100,bold := 1}
  let after (r : Report) : Draft := (ride_.change b (truck "dead wheel") r (.ofSeed 1)).1
  let kinds (d : Draft) : Nat := d.parts.countP (·.kind == "wheel")
  let r : Report := {won := false,near := 0,seconds := 1,last := {}}
  kinds (after {r with broke := [(2,3)]}) == 1 && (after {r with broke := [(2,3)]}).parts.length == 6 &&
    kinds (after {r with dry := [(1,"charge")]}) == 1 && (after {r with dry := [(1,"charge")]}).parts.length == 7
-- The number of a plan: how hard to throw a box so that it comes to rest in a short field. A little more or less misses it.
private def throw_ : Mission Unit where
  shop
  core := "box"
  rules := fun l => .of "throw" fun w => if w.time < 0.1 then #[.push 1 ⟨20*(l.headD 0)/0.1,0,0⟩] else #[]
  start := {things := #[{floor with parts := floor.parts.map fun p => {p with grip := 0.5}}]}
  opens := []
  seconds := 4
  holds := 0.5
  goal := fun w i => (w.thing? i).any fun (t : Thing) => 2 < t.at_.x && t.at_.x < 3 && t.velocity.length < 0.05
  near := fun w i => ((w.thing? i).map fun (t : Thing) => 1 - (t.at_.x - 2.5).abs/4).getD 0
  ranges := [(0,10)]
  first := {parts := [{kind := "box",at_ := (0,0,0)}],numbers := [1]}
#guard throw_.issues == [] && !throw_.wins throw_.first && ({throw_ with first := {throw_.first with numbers := []}} : Mission _).issues.length == 1
#guard let t := throw_.search {starts := 60,tunes := 100,bold := 1} 2; t.won && throw_.touchy t.draft 0.2 == [0] && throw_.touchy t.draft 0.001 == []
-- A hint after the third start: the builder starts it as it is.
#guard let t := ride_.search {starts := 5,tunes := 0} 1 {parts := [{kind := "box",at_ := (3,2,1)}]} [(3,truck "wheel")]
  t.won && (t.starts < 4 || t.starts == 4 && t.draft == truck "wheel")

/-! ## Steps on a map: a search over the real rules -/

-- Somebody walks by steps of one meter on a high floor and a low one, and brings a key from the low one. Without stairs the way down is a dead end.
private def map_ (stairs : Bool) := ({
  rules := walk ++ store
  start := {things := #[{person "a" ⟨-1.5,0,2.1⟩ with stats := [("walk",4)]},block "high" ⟨-3,0,0⟩ ⟨6,1,2⟩,block "low" ⟨2.5,0,-0.5⟩ ⟨5,1,1⟩,
    {block "key" ⟨4.5,0,0.3⟩ ⟨0.2,0.2,0.2⟩ 1 with goods := [("key",1)],stats := [("store",1)]},block "end" ⟨5.5,0,2⟩ ⟨1,1,6⟩,block "end 2" ⟨-6.5,0,2⟩ ⟨1,1,6⟩] ++
    if stairs then (Array.range 6).map fun k => block s!"step {k}" ⟨0.2+0.4*k.real,0,0.42-0.07*k.real⟩ ⟨0.4,1,0.84-0.14*k.real⟩ else #[]}
  choices := #[.hold "west" 0.25 #[{who := 0,verb := "go",aim := ⟨-1,0,0⟩}],.hold "east" 0.25 #[{who := 0,verb := "go",aim := ⟨1,0,0⟩}],
    .once "take" 0.1 #[{who := 0,verb := "fetch",target := some 3,what := "key"}]]
  key w := s!"{(3*(at_ w "a").x).round} {(at_ w "a").z.round} {have_ w "a" "key"}"
  goal w := have_ w "a" "key" == 1 && (at_ w "a").x < -3 && 1.5 < (at_ w "a").z
  most := 120} : Check.Search _)
#guard let x := map_ false; let f := x.explore; (x.reach? f).isNone && !f.trapped.isEmpty
#guard let x := map_ true; let f := x.explore; (x.reach? f).isSome

/-! ## Measures, sunken bodies and puzzles of cells -/

private def cords : List Joint := [{name := "rope",kind := .rope},{name := "band",kind := .rope,spring := 2000,damping := 50}]
#guard let hang (axis : String) : World :=
    let (l,t) := rope 2 0 ⟨0,0,5⟩ ⟨0,0,3⟩ 4 0.5 1 axis
    {things := #[block "hook" ⟨0,0,5⟩ ⟨0.2,0.2,0.2⟩,{ball "load" ⟨0,0,3⟩ 0.1 10 with ties := [t]}] ++ l}
  let after (axis : String) : World × Array Link := (List.range 200).foldl (fun (w,s) _ => step (joints cords) w s) (hang axis,#[])
  let (w,s) := after "rope"
  -- The hook carries all that hangs on it, and an elastic band is a tenth longer.
  near (-(carriedBy s w 0).z) (weightOf w [1,2,3,4]) 1 && (stretchOf "rope" w).isEmpty && ((stretchOf "band" (after "band").1).all fun (_,_,x) => near x 0.1 0.02) &&
    piecesOf ["rope"] w == [[0,2,3,4,1]] && gainOf (joints cords) (hang "band") 3 < 0.1 && unsureOf (joints cords) (hang "rope") 1 2 < 0.01

-- A heavy block lifts the water of a tub by its volume, a light one floats on it, and the amount stays the same.
#guard let tub : Land :=
    let (air,rock) : Stuff × Stuff := ({name := "air",phase := .gas,density := 1.2},{name := "rock",phase := .solid,density := 2500})
    {law := Law.make 8 8 12 #[air,rock,{name := "water",phase := .liquid,density := 1000,area := "water",drag := 1}]
     cell := 0.5
     start := fun x y z => if x = 0 || x = 7 || y = 0 || y = 7 || z = 0 then "rock" else if z ≤ 4 then "water" else "air"}
  let after (mass : Float) : Float × Float × Nat :=
    let r := fluid ++ cells tub
    let w : World := {things := #[block "a" ⟨2,2,4⟩ ⟨1.4,1.4,1.4⟩ mass]}
    let (w,s) := (List.range 300).foldl (fun (w,s) _ => step r w s) (w,r.start w)
    (w.areas.foldl (fun m (a : Area) => max m (a.at_.z + a.size.z/2)) 0,(at_ w "a").z,s.2.cells.count 2)
  after 5000 |> fun (top,z,n) => near top 3 0.01 && z < 1.3 && n == 144 && (after 400 |> fun (top,z,n) => near top 2.5 0.01 && near z 3 0.05 && n == 144)

-- Dig one cell, so that the water falls into the lower room. The thick floor has no clay, so no solution exists.
private def tank (clay : Bool) : Land :=
  {law := Law.make 9 1 8 #[{name := "air",phase := .gas,density := 1.2},{name := "rock",phase := .solid,density := 2500},{name := "clay",phase := .solid,density := 1600},
      {name := "water",phase := .liquid,density := 1000}]
   start := fun x _ z => if x = 0 || x = 8 || z = 0 then "rock" else if z = 4 then (if x = 3 && clay then "clay" else "rock") else if z = 5 && x < 6 then "water" else "air"}
private def low (at_ : Nat → String) : Nat := (List.range 36).countP fun i => at_ i == "water"
private def level1 (clay : Bool) (n : Nat) : Riddle Board Act := (tank clay).riddle #[{name := "dig",from_ := ["clay"],into := "air"}] #[n] (fun at_ => 3 ≤ low at_) (fun at_ => low at_)
#guard (tank true).faults 40 == [] && ((tank true).settle (tank true).begin_).2
#guard let f := (level1 true 2).explore 2; f.wins == [[⟨0,39⟩]] && f.states == 2 && f.dead == 0 && !f.none && ((level1 false 2).explore 2).none && ((level1 true 0).explore 2).none
#guard let r := level1 true 2
  r.solves [⟨0,39⟩] && !r.solves [] && (r.follow [⟨0,38⟩]).isNone && r.beam 3 2 == some [⟨0,39⟩] && ((r.without (·.cell == 39)).explore 2).none && (r.tries {look := 4,slip := 20} 40 1).isSome &&
    r.issues 2 (fun b => b.tools == #[1]) == [] && r.issues 2 (fun b => b.tools == #[2]) == ["a solution with 1 moves goes around the idea"]

-- A wide rope catches the wind. Wishes come faster in a busy hour. A reaction waits for its step.
#guard let blown (wide : Float) : Float :=
    let (l,t) := rope 2 0 ⟨0,0,4⟩ ⟨0,0,2⟩ 4 0.5 1 "rope" 0.02 wide
    let wind : Area := {name := "wind",kind := "air",at_ := ⟨0,0,3⟩,size := ⟨9,9,9⟩,density := 1.2,flow := ⟨10,0,0⟩}
    let w : World := {things := #[block "hook" ⟨0,0,4⟩ ⟨0.1,0.1,0.1⟩,{ball "load" ⟨0,0,2⟩ 0.1 1 with ties := [t]}] ++ l,areas := #[wind]}
    (at_ (run (joints cords ++ billow) w 80) "load").x
  0.05 < blown 0.2 && near (blown 0) 0 0.01
#guard let came (hour : Float) : Nat := ((run (wishes {hatch := "hatch",dishes := [{good := "pie"}],every := 4,most := 99,total := 99,busy := [(0,1),(12,0.25)]})
    {things := #[{block "hatch" {} ⟨1,1,1⟩ with stats := [("store",1)]},{name := "clock",stats := [("day",100000)],meters := [("hour",⟨hour,24,0⟩)]}]} 800).things.filter (·.kind == "wish")).size
  came 1 < came 13
#guard let after (every n : Nat) : Nat :=
    let law := Law.make 2 2 2 #[{name := "air",phase := .gas,density := 1.2},{name := "wet",phase := .solid,density := 1000},{name := "dry",phase := .solid,density := 1000}]
      [{kind := "wet",into := "dry",every}]
    let l : Land := {law,start := fun _ _ _ => "wet"}
    (l.settle {l.begin_ with time := 1} n 99).1.cells.count 2
  after 1 1 == 8 && after 5 1 == 0 && after 5 5 == 8

/-! ## All together: the same lists side by side on a ship at sea, with three sides -/

private def ship : Thing where
  name := "ship"
  mass := 20000
  frame := {at_ := ⟨0,0,0.5⟩}
  parts := #[{shape := .box ⟨10,4,2⟩}]
  stats := [("seats",1),("engine",30000),("rudder",60000),("draft",1)]
/-- A thing that is fixed to the ship. -/
private def aboard (t : Thing) : Thing := {t with on := some (0,{t.frame with at_ := t.at_ - ship.at_})}
private def punch : Attack := {verb := "punch",amount := 10,reach := 1,knock := 2,stop := 0.05}
private def first := walk ++ fluid ++ strikes [punch] ++ ride ++ trade ++ mortal
private def own := carry ++ piles goods ++ store goods ++ wear goods ++ craft recipes goods ++ mains ++ convey goods ++ plates ++ switches ++ logic ++ doors ++ joints kinds ++ dig ++
            build [("plank",block "plank" {} ⟨0.5,1,0.1⟩)] ++
  support ++ billow ++ pipes ++ cells {basin with at_ := ⟨0,40,2⟩} goods ++ hazards [("fire",5,"fire")] ++ light ++ wets ++ blaze ++
            around [{meter := "breath",places := [("water",-1)],else_ := 5,harm := 10}] ++ eat goods ++ grow [crop] ++ helpers recipes goods ++
            places goods ++ haunts [{bats with light := (0,1),near := 1,far := 4,crowd := 1,from_ := 4}] ++ tame ++ sleeps 1 ++ rays ++
            wishes {hatch := "chest",dishes := [{good := "ore",price := 2}],total := 2,most := 1,every := 1}
#guard (first ++ own).doubles {} == []
private def voyage : World where
  things := #[ship,
            {person "a" ⟨-3,0,2.3⟩ with side := "x",stats := [("walk",4),("lures",1)]},{person "b" ⟨-1,0.5,2.3⟩ [("plank",1),("ore",3)] with side := "y"},{person "c" ⟨-1,-1,2.3⟩ with side := "z"},
            block "crate" ⟨-2,1.5,1.75⟩ ⟨0.5,0.5,0.5⟩ 10,
    aboard {block "chest" ⟨0.3,0.5,1.9⟩ ⟨0.8,0.8,0.8⟩ with goods := [("ore",8)],stats := [("store",1)]},
            aboard {wood "barrel" 3.5 with frame := {at_ := ⟨3.5,0,2⟩},facts := [("burning","yes")],meters := [("heat",⟨2,2,0⟩),("health",⟨50,50,0⟩)]},
    aboard {sprout "p" 2 1 with frame := {at_ := ⟨2,-1.5,1.8⟩}},{person "d" ⟨60,0,-3⟩ with mass := 900, meters := [("health",⟨100,100,0⟩),("breath",⟨2,10,0⟩)],stats := []},
            block "bed" ⟨0,0,-20⟩ ⟨400,400,1⟩]
  areas := #[{name := "sea",kind := "water",at_ := ⟨0,0,-20⟩,size := ⟨400,400,40⟩,density := 1000,drag := 0.3}]
-- A steers, b takes a crate, builds on the deck and fetches ore, c strikes b, a barrel burns out, a plant gets ripe and a diver loses breath. All of it moves with the ship.
private def deeds := script [(1,say 1 "board" (some 0)),(1,say 2 "take" (some 4)),(2,say 2 "build" none "plank" ⟨0.8,1,-1.05⟩),(3,say 2 "fetch" (some 5) "ore" {} 2),
            (6,say 3 "punch" none "" ⟨0,1,0⟩),(7,say 3 "sleep")] ++ hold (say 1 "go" none "" east)
#guard let (w,l) := record (first ++ own ++ deeds) voyage 400
  let on (n : String) (x : Float) : Bool := near ((at_ w n).x - (at_ w "ship").x) x 0.4
  5 < (at_ w "ship").x && on "b" (-1) && on "chest" 0.3 && on "p" 2 && happened l "taken" "crate" == 1 && happened l "built" == 1 && have_ w "b" "ore" == 5 && level w "b" "health" < 100 &&
    fact w "barrel" "burning" == "burnt" && happened l "ripe" == 1 && level w "d" "health" < 100 &&
    happened l "served" "ore" == 2 && have_ w "chest" "ore" == 4 && have_ w "chest" "coin" == 4 && fact w "c" "asleep" == "1000" && wild w == 1
-- The order of the rules changes nothing.
#guard (run (first ++ own ++ deeds) voyage 120).things == (run (deeds ++ own ++ first) voyage 120).things
