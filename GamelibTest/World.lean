import Gamelib.World

/-! Rules that do not know each other share one world. The rules for walking, water, blows, vehicles and trade are written once. This file only puts them side by side: people walk, fight, steer and
trade on a ship that floats, they fight in the water, and walls and stairs count for all of them. No rule mentions a ship, a stair or a third side. -/

open Gamelib Gamelib.World Gamelib.World.Rules
open Fight (Attack)
open Blockout (Vec)

private def person (name side : String) (at_ : Vec) (goods : List (String × Nat) := []) : Thing where
  name
  side
  goods
  kind := "person"
  mass := 70
  upright := true
  legs := 0.4
  parts := #[{shape := .capsule 0.3 1.4,grip := 0}]
  frame := {at_}
  stats := [("walk",5),("jump",5),("swim",2)]
  meters := [("health",⟨100,100,0⟩)]

private def block (name : String) (at_ size : Vec) (mass : Float := 0) : Thing := {name,mass,frame := {at_},parts := #[{shape := .box size}]}
private def floor : Thing := block "floor" ⟨0,0,-0.5⟩ ⟨50,50,1⟩

/-- A hull with a wall on its deck. -/
private def ship : Thing where
  name := "ship"
  mass := 20000
  frame := {at_ := ⟨0,0,0.5⟩}
  parts := #[{shape := .box ⟨10,4,2⟩},{shape := .box ⟨0.2,4,2⟩,frame := {at_ := ⟨2,0,2⟩}}]
  stats := [("seats",1),("engine",30000),("rudder",60000),("draft",1)]

private def sea (things : Array Thing) : World :=
  {things,areas := #[{name := "sea",kind := "water",at_ := ⟨0,0,-20⟩,size := ⟨400,400,40⟩,density := 1000,drag := 0.3}]}

private def punch : Attack := {verb := "punch",amount := 10,reach := 1,knock := 2,stop := 0.05}
private def shoot : Attack := {verb := "shoot",amount := 25,reach := 50,shot := true,windup := 0}

private def rules := walk ++ fluid ++ strikes [punch,shoot] ++ ride ++ trade ++ mortal
private def turned := mortal ++ trade ++ ride ++ strikes [punch,shoot] ++ fluid ++ walk

private def hold (who : Id) (o : Order) : Rule Unit := .of s!"hold {who} {o.verb}" fun _ => #[.order {o with who}]
private def script (l : List (Float × Order)) : Rule Unit := .of "script" fun w =>
  (l.filter fun (t,_) => w.time ≤ t && t < w.time + w.tick - 1e-9).toArray.map fun (_,o) => .order o
private def east : Order := {who := 0,verb := "go",aim := ⟨1,0,0⟩}

/-- Walk to the nearest enemy and strike. -/
private def brute : Rule Unit := .each "mind" (·.kind == "person") fun w i t =>
  let foe := (w.all.filter fun (j,_) => w.hostile i j).foldl (init := (none : Option Vec)) fun m (_,u) =>
    let d := u.at_ - t.at_; if m.all (d.length < ·.length) then some d else m
  match foe with
  | none => #[]
  | some d => if d.flat.length < 1.4 then #[.order {who := i,verb := "punch",aim := d}] else #[.order {who := i,verb := "go",aim := d.flat.unit}]

private def at_ (w : World) (name : String) : Vec := (((w.find? name).bind w.thing?).map (·.at_)).getD {}
private def health (w : World) (name : String) : Float := (((w.find? name).bind w.thing?).map (·.level "health")).getD 0

/-! ## Land -/

-- A person climbs stairs with steps of 20 centimeters. The same person stops at a wall.
#guard let steps := (Array.range 10).map fun i => block s!"step {i}" ⟨i.toFloat*0.4,0,(i.toFloat+1)*0.1⟩ ⟨0.4,3,(i.toFloat+1)*0.2⟩
  let w := run (rules ++ hold 0 east) {things := #[person "a" "" ⟨-3,0,1.1⟩,floor] ++ steps} 50
  2.5 < (at_ w "a").z
#guard let w := run (rules ++ hold 0 east) {things := #[person "a" "" ⟨-3,0,1.1⟩,floor,block "wall" ⟨0,0,1⟩ ⟨0.2,20,3⟩]} 200
  (at_ w "a").x < -0.3
-- Crates fall on the floor and on each other.
#guard let w := run rules {things := #[floor,block "low" ⟨0,0,2⟩ ⟨1,1,1⟩ 50,block "high" ⟨0,0,3.2⟩ ⟨1,1,1⟩ 50]} 200
  ((at_ w "low").z - 0.5).abs < 0.02 && ((at_ w "high").z - 1.5).abs < 0.03

/-! ## A ship is a place like any other -/

-- It floats, and somebody who stands on it moves along without an order. The one who steers needs no rule of their own.
private def crew := #[ship,person "a" "x" ⟨-3,0,2.7⟩,person "b" "x" ⟨-4,1,2.7⟩]
#guard let w := run rules (sea crew) 800; ((at_ w "ship").z - 0.5).abs < 0.05 && 2 < (at_ w "b").z
#guard let w := run (rules ++ hold 1 east ++ script [(1,{who := 1,verb := "board",target := some 0})]) (sea crew) 800
  20 < (at_ w "ship").x && ((at_ w "b").x - (at_ w "ship").x + 4).abs < 0.1 && 2 < (at_ w "b").z
-- Without water the same hull lies on the ground, and its engine does nothing.
#guard let w := run (rules ++ hold 1 east ++ script [(1,{who := 1,verb := "board",target := some 0})]) {things := crew ++ #[block "ground" ⟨0,0,-1.5⟩ ⟨90,90,2⟩]} 400
  (at_ w "ship").x.abs < 0.1

-- People of three sides fight on the deck and in the water. The wall on the deck stops a shot.
#guard let w := run (rules ++ brute) (sea #[ship,person "a" "x" ⟨-3,0,2.7⟩,person "b" "y" ⟨-4,1,2.7⟩,person "c" "z" ⟨-1,-1,2.7⟩]) 400
  w.all.size ≤ 2
#guard let w := run (rules ++ brute) (sea #[person "a" "x" ⟨-3,0,0⟩,person "b" "y" ⟨4,1,0⟩]) 400; w.all.isEmpty
#guard let play (x : Float) := run (rules ++ script [(1,{who := 1,verb := "shoot",aim := ⟨1,0,0⟩})]) (sea #[ship,person "a" "x" ⟨-3,0,2.7⟩,person "b" "y" ⟨x,0,2.7⟩]) 80
  health (play 0) "b" == 75 && health (play 4) "b" == 100

-- They trade there too. A deal that somebody cannot pay moves nothing.
private def deal (coins : Nat) : World :=
  run (rules ++ script [(1,{who := 1,verb := "offer",target := some 2,what := "3 rope for 12 coin"}),(2,{who := 2,verb := "accept",target := some 1})])
    (sea #[ship,person "a" "" ⟨-3,0,2.7⟩ [("rope",5)],person "b" "" ⟨-4,1,2.7⟩ [("coin",coins)]]) 160
private def goods (w : World) : List Nat := [("a","rope"),("a","coin"),("b","rope"),("b","coin")].map fun (n,g) => (((w.find? n).bind w.thing?).map (·.count g)).getD 0
#guard goods (deal 20) == [2,12,3,8] && goods (deal 11) == [5,0,0,11]

/-! ## Laws for every rule -/

-- People walk around a small planet and come back from the other side. The rule `walk` is the same.
private def planet : World := {gravity := 0,wells := [{at_ := {},radius := 10}],things := #[person "a" "" ⟨0,0,11.1⟩,{name := "planet",parts := #[{shape := .ball 10}]}]}
private def ahead : Rule Unit := .each "ahead" (0 < ·.legs) fun _ i t => #[.order {who := i,verb := "go",aim := t.frame.ex}]
private def far (w : World) : Float := (at_ w "a").length
#guard let w := run (walk ++ ahead) planet 250; (at_ w "a").z < 0 && (far w - 11.1).abs < 0.1
#guard let w := run walk planet 130; (at_ w "a").z > 11
-- Without the pull the same person does not stay on it.
#guard let w := run (walk ++ ahead) {planet with wells := []} 130; 12 < far w

-- A guard stops harm from the front, whoever deals it. It does not stop harm from behind or from all sides.
private def harmed (origin : Option Vec) (marks : List (String × Float)) : Float :=
  let guard_ : Rule Unit := .of "guard" fun _ => (marks.map fun (stat,plus) => Change.mark {who := 0,stat,plus}).toArray
  let rock : Rule Unit := .of "rock" fun w => if w.steps == 5 then #[.hit {target := 0,amount := 40,kind := "rock",origin}] else #[]
  health (run (guard_ ++ rock) {things := #[person "a" "" ⟨0,0,1.1⟩,floor]} 10) "a"
#guard [some ⟨5,0,1⟩,some ⟨-5,0,1⟩,none].map (harmed · [("guard",0.5)]) == [80,60,60]
#guard [some ⟨5,0,1⟩,some ⟨-5,0,1⟩,none].map (harmed · [("immune",1)]) == [100,100,60]
#guard harmed none [("immune:rock",1)] == 100 && harmed none [("immune:fire",1)] == 60

#guard harmed none [("take",9),("endure",1)] == 1 && harmed none [("take",9)] == 0
-- A part of a blow comes back to its source.
private def glass : World := {things := #[person "a" "x" ⟨0,0,1.1⟩,person "b" "y" ⟨1,0,1.1⟩,floor]}
private def shine : Rule Unit := .of "shine" fun _ => #[.mark {who := 1,stat := "reflect",plus := 0.5}]
private def boxes : Rule Unit := .of "boxes" fun w => if w.steps == 4 then #[.hit {source := some 0,target := 1,amount := 10,origin := some ⟨0,0,1⟩}] else #[]
#guard let w := run (shine ++ boxes) glass 10; (health w "a",health w "b") == (95,90)
#guard let w := run boxes glass 10; (health w "a",health w "b") == (100,90)

-- Two fast bodies one behind the other keep their distance. A fast body still does not pass through a wall or through a body that comes toward it.
private def fast (v : Float) (x : Float) (speed : Float) : World :=
  run walk {gravity := 0,things := #[{block "a" ⟨0,0,1⟩ ⟨1,1,1⟩ 50 with velocity := ⟨200,0,0⟩},{block "b" ⟨x,0,1⟩ ⟨1,1,1⟩ v with velocity := ⟨speed,0,0⟩}]} 40
#guard ((at_ (fast 50 2 200) "a").x - 200).abs < 0.5 && ((at_ (fast 50 2 200) "b").x - 202).abs < 0.5
#guard (at_ (fast 0 52 0) "a").x < 51.1 && (at_ (fast 50 52 (-200)) "a").x < (at_ (fast 50 52 (-200)) "b").x
-- Each bounce is lower than the one before, and the ball comes to rest.
private def hop (x : Float) : World := {things := #[{name := "ball",mass := 0.43,frame := {at_ := ⟨0,0,2⟩},velocity := ⟨x,0,0⟩,parts := #[{shape := .ball 0.11,bounce := 0.7}]},floor]}
#guard [0,1].all fun x => let w := run walk (hop x) 600; ((w.things.getD 0 default).velocity.z).abs < 0.01 && (at_ w "ball").z < 0.12
-- A ladder leads up from the ground without a jump.
private def rungs : World := {things := #[person "a" "x" ⟨0,0,1.1⟩,floor,{block "ladder" ⟨0.35,0,3⟩ ⟨0.2,1,6⟩ with stats := [("ladder",1)]}]}
#guard 2 < (at_ (run (walk ++ hold 0 {who := 0,verb := "climb",aim := ⟨0,0,1⟩} ++ hold 0 east) rungs 60) "a").z
-- A load makes its carrier heavier, and stops it when it runs into a wall. A payment that fails has no effect.
private def cart (load : Float) : World :=
  run (.of "push" fun w => if w.steps == 1 then #[.fix 2 1] else if w.steps < 40 then #[.push 1 ⟨600,0,0⟩] else #[])
    {things := #[floor,{block "cart" ⟨0,0,0.5⟩ ⟨1,1,1⟩ 50 with parts := #[{shape := .box ⟨1,1,1⟩,grip := 0}]},block "pole" ⟨1,0,1.2⟩ ⟨3,0.2,0.2⟩ load,block "wall" ⟨6,0,1.5⟩ ⟨0.2,9,3⟩]} 200
#guard (at_ (cart 10) "cart").x < 3.5 && 3 < (at_ (cart 10) "cart").x
#guard let paid (coins : Nat) := (run (.of "pay" fun w => if w.steps == 1 then #[.pay [⟨some 0,none,"coin",3⟩] #[.learn 0 "paid" "yes"]] else #[]) {things := #[{name := "a",goods := [("coin",coins)]}]} 5).things.map (·.facts)
  paid 3 == #[[("paid","yes")]] && paid 2 == #[[]]

/-! ## The order of the rules -/

-- The list of the rules can have any order. The result is the same to the last bit.
#guard let game := sea #[ship,person "a" "x" ⟨-3,0,2.7⟩,person "b" "y" ⟨-4,1,2.7⟩]
  (run (rules ++ brute) game 300).things == (run (brute ++ turned) game 300).things

example (a b : String × Array Change) (h : a.1 ≠ b.1) : Rule.gather [a,b] = Rule.gather [b,a] :=
  Rule.gather_perm (List.Perm.swap b a []) (by simpa using h)

-- Two rules with the same name would depend on the order. `doubles` finds them.
#guard (walk ++ fluid).doubles {} == [] && (walk ++ walk).doubles {} == ["walk"]
