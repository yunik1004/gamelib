import Gamelib.Core.Spawn
import Gamelib.Space.Blockout.Play

namespace GamelibTest.Blockout
open Gamelib Blockout
open Solid (box)

def near (a b : Float) (e : Float := 0.02) : Bool := (a-b).abs ≤ e
def same (a b : Vec) (e : Float := 0.02) : Bool := (a-b).length ≤ e
def X : Vec := ⟨1,0,0⟩
def Y : Vec := ⟨0,1,0⟩
def Z : Vec := ⟨0,0,1⟩

/-! ## Shapes and angles -/
def gap (s : Shape) (x y z : Float) := (s.gap ⟨x,y,z⟩).1
#guard near (gap (.box ⟨2,4,6⟩) 2 0 0) 1 && near (gap (.box ⟨2,4,6⟩) 0 0 0) (-1)
#guard near (gap (.box ⟨2,2,2⟩) 4 5 1) 5 && same ((Shape.box ⟨2,2,2⟩).gap ⟨4,5,1⟩).2 ⟨0.6,0.8,0⟩
#guard near (gap (.cylinder 1 2) 3 0 0) 2 && near (gap (.cylinder 1 2) 0 0 3) 2 && near (gap (.cylinder 1 2) 4 0 5) 5
#guard near (gap (.capsule 1 4) 0 0 3) 1 && near (gap (.capsule 1 4) 2 0 1) 1 && near (gap (.ball 2) 0 3 4) 3
-- The middle of a curved cell lies between its corners. Outside there is no ground.
def dune : Shape := .hills 2 #[#[0,1],#[1,2]]
#guard near (gap dune 1 1 1) 0 && gap dune 1 1 3 > 1 && gap dune (-1) 1 0 > 1e8
#guard same (Frame.spin Z 90 X) Y && same (Frame.spin Y 90 X) (-Z) && same (Frame.spin Z 30 X) ⟨0.866,0.5,0⟩
#guard same (((List.range 360).foldl (fun f _ => f.turn {} ⟨1,2,3⟩ 1) ({at_ := X} : Frame)).at_) X
#guard (Frame.turn {} {} ⟨1,2,3⟩ 47 |>.toLocal (Frame.turn {} {} ⟨1,2,3⟩ 47 |>.toWorld ⟨4,5,6⟩)) |> same ⟨4,5,6⟩

/-! ## Movement of the player -/
def ground := box "ground" ⟨0,0,-0.5⟩ ⟨40,40,1⟩
def world (s : List Solid) : Blockout := {solids := (ground :: s).toArray}
def after (g : Blockout) (p : Vec) (n : Nat) (i : Nat → Input := fun _ => {}) : World × Player :=
  let beats := g.beats n
  (List.range n).foldl (fun (w,q) k => g.step (beats.getD k default) w q (i k)) (g.begin_,{at_ := p})
def ahead (_ : Nat) : Input := {move := X}
#guard (after (world []) ⟨0,0,1⟩ 40).2.ground.isSome && same (after (world []) ⟨0,0,1⟩ 40).2.at_ {}
#guard near (after (world []) {} 80 ahead).2.at_.x 11.7 0.2
-- The highest point is the square of the jump speed over twice the gravity.
def heights := (List.range 40).map fun n => (after (world []) {} n fun k => {jump := k == 1}).2.at_.z
#guard near (heights.foldl max 0) (49/36) 0.1
#guard (after (world [box "wall" ⟨3,0,1⟩ ⟨1,9,2⟩]) {} 80 ahead).2.at_.x < 2.2
def hill (angle : Float) : Solid := {box "hill" ⟨8,0,0⟩ ⟨12,8,1⟩ with turns := [(Y,-angle)]}
#guard (after (world [hill 30]) {} 80 ahead).2.at_.z > 1.9 && (after (world [hill 60]) {} 80 ahead).2.at_.z < 1
-- A player who stands on a slope does not slide. Ice lets the player slide.
def rest (grip : Float) := (after (world [{hill 30 with grip}]) ⟨9,0,2⟩ 80).2.at_.x
#guard near (rest 1) 9 0.3 && rest 0.05 < 7
#guard (after (world [{box "pad" ⟨0,0,0.1⟩ ⟨2,2,0.2⟩ with launch := 12}]) ⟨0,0,1⟩ 30).2.at_.z > 2.5

/-! ## Turning and moving solids -/
def bar (rate : Float) : Solid :=
  {name := "bar", shape := .capsule 0.3 12, at_ := ⟨0,0,0.8⟩, turns := [(X,90)], drive := .spin Z rate}
#guard same ((bar 90).pose 1).ez X && same ((bar 90).pose 0.5).ez ⟨0.707,-0.707,0⟩
#guard (after (world [bar 90]) ⟨5,0,0⟩ 80).2.hits == 1 && (after (world [bar 90]) ⟨8,0,0⟩ 80).2.hits == 0
-- Near the pivot the same bar is too slow to knock the player down.
#guard (after (world [bar 90]) ⟨1.5,0,0⟩ 60).2.hits == 0
def drum : Blockout := {solids := #[{name := "drum", shape := .cylinder 3 10, at_ := ⟨0,0,-3⟩, turns := [(Y,90)], drive := .spin X 30}]}
#guard near (after drum {} 20).2.at_.y (-0.75) 0.1
def ferry : Solid := {box "ferry" ⟨0,0,1⟩ ⟨3,3,0.5⟩ with drive := .path #[{},⟨8,0,0⟩] 8}
#guard same (ferry.pose 2).at_ ⟨4,0,1⟩ && same (ferry.pose 4).at_ ⟨8,0,1⟩ && same (ferry.pose 6).at_ ⟨4,0,1⟩
#guard near (after (world [ferry]) ⟨0,0,1.3⟩ 80).2.at_.x 4 0.3
#guard same ((({bar 0 with drive := .swing Y 40 4 ⟨0,0,5⟩} : Solid).pose 1).at_) ⟨-3.214,0,1.97⟩ 0.05

/-! ## Items, doors, breaking solids, conveyors and warps -/
def item (name : String) (x : Float) (armor : Nat := 0) : Solid := {name,shape := .ball 0.3,at_ := ⟨x,0,0.5⟩,kind := .item armor}
def door (needs : List String) : Solid := {box "door" ⟨6,0,1⟩ ⟨0.5,20,2⟩ with needs}
def passes (s : List Solid) : Bool := (after (world s) {} 80 ahead).2.at_.x > 8
#guard passes [item "key" 3] && !passes [door ["key"],{item "key" 3 with at_ := ⟨3,5,0.5⟩}] && passes [door ["key"],item "key" 3]
#guard passes [door ["a","b"],item "a" 2,item "b" 4] && !passes [door ["a","b"],item "a" 2,item "b" 9]
#guard (world [door ["key"]]).issues == [.badNeed "door"] && (world [door ["door"]]).issues == [.badNeed "door"] && (world [door ["key"],item "key" 3]).issues == []
-- One removed door can open the next one.
#guard ((world [door ["key"],item "key" 3,{box "gate" ⟨9,0,1⟩ ⟨1,1,1⟩ with needs := ["door"]}]).without ["key"]).solids.size == 1
#guard (after (world [item "coin" 3]) {} 40 ahead).1.removed == [1] && (after (world [item "coin" 3]) {} 10 ahead).1.removed == []
-- Armor absorbs one touch. Then the player has a short time to leave.
def thorn (x : Float) : Solid := {box s!"thorn {x}" ⟨x,0,0.5⟩ ⟨0.3,1,1⟩ with hurts := true}
#guard (after (world [thorn 4]) {} 50 ahead).2.hits == 1 && (after (world [thorn 4,item "shield" 2 1]) {} 60 ahead).2.hits == 0
#guard (after (world [thorn 4,item "shield" 2 1]) {} 60 ahead).2.armor == 0 && (after (world [thorn 4,item "shield" 2 1]) {} 130 ahead).2.hits ≥ 1
def panel (breaks : Option Float) : Solid := {box "panel" ⟨4,0,1⟩ ⟨0.3,20,2⟩ with breaks}
#guard !passes [panel none] && passes [panel (some 0)] && passes [panel (some 0.5)] && !passes [panel (some 5)]
-- The plate carries the player for half a second.
def plate : Solid := {box "plate" ⟨0,0,3⟩ ⟨2,2,0.5⟩ with breaks := some 0.5}
#guard (after (world [plate]) ⟨0,0,3.25⟩ 15).2.at_.z > 3 && (after (world [plate]) ⟨0,0,3.25⟩ 60).2.at_.z < 0.1
def moved (belt : Vec) (i : Nat → Input := fun _ => {}) := (after (world [{box "belt" ⟨0,0,0.1⟩ ⟨30,4,0.2⟩ with belt}]) ⟨0,0,0.2⟩ 80 i).2.at_.x
#guard near (moved ⟨2,0,0⟩) 4 0.3 && near (moved {}) 0 && moved ⟨-4,0,0⟩ ahead < 5 && moved ⟨-4,0,0⟩ ahead > 3
def load : Solid := {box "load" ⟨0,0,0.8⟩ ⟨1,1,1⟩ with drive := .free 20 100}
#guard ((after (world [{box "belt" ⟨0,0,0.1⟩ ⟨30,4,0.2⟩ with belt := ⟨2,0,0⟩},load]) ⟨0,9,0⟩ 80).1.bodies[2]?.join.any (·.frame.at_.x > 2)) == some true
def pipe : Solid := {box "pipe" ⟨3,0,0.5⟩ ⟨1,1,1⟩ with kind := .warp ⟨-9,7,0⟩}
#guard same (after (world [pipe]) {} 24 ahead).2.at_ ⟨-9,7,0⟩ 1.5
def shop (takes : List String) : Trail := {level := world [{item "coin" 5 with at_ := ⟨5,4,0.5⟩}],start := {},marks := [⟨5,4,0⟩],near := 3,finish := ⟨⟨10,0,1⟩,⟨2,4,3⟩⟩,takes}
def bought (t : Trail) := (t.run?.script?.map fun s => (t.replay s).world.removed)
#guard bought (shop ["coin"]) == some [1] && bought (shop ["gem"]) == none

/-! ## Shells, flight and rides -/
def shell (toss : Option Float := some 12) : Solid := {name := "shell",shape := .ball 0.35,at_ := ⟨2,0,0.35⟩,drive := .free 5 1000,toss}
def bug (x : Float) : Solid := {name := "bug",shape := .ball 0.5,at_ := ⟨x,0,0.5⟩,hurts := true,launch := 9}
def tosses (stop : Nat) (k : Nat) : Input := {move := if k < stop then X else {},hold := k < stop}
def thrown (s : List Solid) (stop : Nat) := after (world s) {} 80 (tosses stop)
#guard (after (world [shell]) {} 20 (tosses 99)).2.held == some 1 && (thrown [shell] 20).2.held == none
#guard ((thrown [shell] 20).1.bodies[1]?.join.any (·.frame.at_.x > 8))
#guard (thrown [shell,bug 9] 20).1.removed == [2] && (thrown [shell,bug 9] 0).1.removed == [] && (thrown [shell none,bug 9] 20).1.removed == []
#guard (thrown [shell,{box "bricks" ⟨9,0,1⟩ ⟨0.5,6,2⟩ with breaks := some 0}] 20).1.removed == [2]
#guard (thrown [shell,{bug 9 with launch := 0}] 20).1.removed == []
#guard (world [{box "crate" {} ⟨1,1,1⟩ with toss := some 3}]).issues == [.badDrive "crate"]
def feather (flight : Float) : Solid := {item "feather" 2 with kind := .item 0 flight}
def flies (flight : Float) := (List.range 12).map fun n => (after (world [feather flight]) {} (10*n) fun k => {move := X,jump := 20 < k}).2.at_.z
#guard (flies 2).foldl max 0 > 5 && (flies 0).foldl max 0 < 1.6
#guard (after (world [feather 2]) {} 200 fun k => {move := X,jump := 20 < k}).2.flight == 0
def pony : Solid := {item "pony" 2 with kind := .ride 1.5 1.4}
#guard (after (world [pony]) {} 80 ahead).2.at_.x > (after (world []) {} 80 ahead).2.at_.x + 3
#guard (after (world [pony,thorn 4]) {} 40 ahead).2.hits == 0 && (after (world [pony,thorn 4]) {} 40 ahead).2.ride == none
def crumble : Trail := {level := world [shell,bug 9],start := {},marks := [⟨2,0,0⟩],finish := ⟨⟨16,0,1⟩,⟨4,8,3⟩⟩,takes := ["bug"]}
#guard (crumble.run? {carry := true}).script?.any (crumble.confirms ·)

/-! ## Bodies with weight -/
/-- A solid cylinder that rolls without sliding has two thirds of the free acceleration. -/
def slope (angle : Float) : Solid := {box "slope" {} ⟨60,10,1⟩ with turns := [(Y,angle)]}
def log (angle : Float) : Solid := {
  name := "log", shape := .cylinder 0.5 6, turns := [(X,90)], drive := .free 200 100
  at_ := ⟨-20,0,20*(Angle.radians angle).tan⟩ + (slope angle).start.dir Z}
def rolled (angle : Float) (steps : Nat) : Body :=
  let g : Blockout := {solids := #[slope angle,log angle]}
  (((g.beats steps).back?.bind fun b => (b.calm.bodies[1]?).join)).getD default
#guard [10,15,20].all fun a => let b := rolled a 80
  near (b.velocity.length / (2/3*18*(Angle.radians a).sin*2)) 1 0.05 && near (b.spin.length*0.5/b.velocity.length) 1 0.05
#guard (rolled 15 120).frame.at_.y.abs < 0.1
#guard let b := rolled 0 80; b.velocity.length < 0.1 && near b.frame.at_.z 1 0.03
def seesaw (limit spring : Float) : Solid := {box "seesaw" ⟨0,0,3⟩ ⟨10,3,0.4⟩ with drive := .hinge 300 Y limit spring}
def tilt (limit spring x : Float) (steps : Nat) : Float :=
  ((((after (world [seesaw limit spring]) ⟨x,0,3.2⟩ steps).1.bodies[1]?).join).map fun (b : Body) => b.tilt).getD 0
#guard 0 < tilt 25 0 3 10 && tilt 25 0 (-3) 10 < 0 && near (tilt 25 0 3 80) 25
-- The nearer player tilts it less far in the same time. A strong spring holds it.
#guard tilt 25 0 1 20 < tilt 25 0 3 20 && tilt 25 900 3 80 < 8
-- A running player pushes a light crate. The first hit moves a heavy one, but friction then stops it.
def crate (mass : Float) : Float :=
  let s : Solid := {box "crate" ⟨3,0,0.5⟩ ⟨1,1,1⟩ with drive := .free mass 100}
  ((((after (world [s]) {} 80 ahead).1.bodies[1]?).join).map fun (b : Body) => b.frame.at_.x).getD 0
#guard crate 600 < 3.05 && crate 300 < 3.5 && 5 < crate 100 && crate 100 < crate 30
-- A free body returns to its start.
def drop : Blockout := world [{name := "ball", shape := .ball 0.5, at_ := ⟨0,0,4⟩, drive := .free 10 2}]
def ballAt (n : Nat) : Float := (((drop.beats n).back?.bind fun b => (b.calm.bodies[1]?).join).map fun (b : Body) => b.frame.at_.z).getD 0
#guard near (ballAt 79) 0.5 0.05 && 3.8 < ballAt 82

/-- The shared beats and a full computation of all bodies agree after a touch. -/
def pair : Blockout := world [seesaw 25 0,{box "crate" ⟨3,9,0.5⟩ ⟨1,1,1⟩ with drive := .free 50 1}]
def slow (g : Blockout) (start : Vec) (n : Nat) (input : Nat → Input := fun _ => {}) : World × Player :=
  (List.range n).foldl (init := (g.begin_,{at_ := start})) fun (w,p) k =>
    let scene := g.scene (Scene.fixed g) w
    let (p,w) := g.stepPlayer scene w p (input k)
    (g.stepBodies scene w,p)
#guard let (w,p) := slow pair ⟨3,0,3.2⟩ 60; let (v,q) := after pair ⟨3,0,3.2⟩ 60; w.bodies == v.bodies && p == q
-- A ball starts to fall in the same step in which its support breaks.
def perch : Blockout := world [{box "br" ⟨3,0,1⟩ ⟨1,3,2⟩ with breaks := some 0.2},
  {name := "ball",shape := .ball 0.4,at_ := ⟨3,1,2.4⟩,drive := .free 5 1000}]
#guard [20,24,25,26,30].all fun n => (slow perch {} n ahead).1.bodies == (after perch {} n ahead).1.bodies
#guard (((after perch {} 30 ahead).1.bodies[2]?).join).any (·.frame.at_.z < 2.3)

/-! ## Removed solids and bodies -/
def bodyAt (w : World) (i : Nat) : Vec := (((w.bodies[i]?).join).map (·.frame.at_)).getD {}
def key : Solid := {item "key" 3 with at_ := ⟨3,0,0.5⟩}
def shelf : Solid := {box "shelf" ⟨10,5,3⟩ ⟨2,2,0.4⟩ with needs := ["key"]}
def stone : Solid := {name := "stone",shape := .ball 0.5,at_ := ⟨10,5,3.7⟩,drive := .free 10 1000}
-- A body that no player touched falls when its shelf disappears.
#guard let w := (after (world [key,shelf,stone]) {} 160 fun k => if k < 40 then ahead k else {}).1; near (bodyAt w 3).z 0.5 0.05
#guard let w := (after (world [key,shelf,stone]) {} 160).1; near (bodyAt w 3).z 3.7 0.05
/-- The way of a ball that meets a crate. The player breaks the crate before. -/
def rolls (s : List Solid) : Float :=
  let g := world (s ++ [{name := "b",shape := .ball 0.35,at_ := ⟨-2,1.5,0.35⟩,drive := .free 5 1000 0 ⟨3,0,0⟩}])
  (bodyAt (after g ⟨1.5,-1,0⟩ 200 fun k => if k < 20 then ahead k else {}).1 (s.length+1)).x
def brittle (drive : Drive) (breaks : Option Float := some 0) : Solid := {box "crate" ⟨3,0,0.5⟩ ⟨1,4,1⟩ with drive,breaks}
#guard near (rolls [brittle .still]) (rolls []) 0.01 && near (rolls [brittle (.free 500 1000)]) (rolls []) 0.01
#guard rolls [brittle .still none] < 3

/-! ## Carried solids -/
def pebble : Solid := {name := "pebble",shape := .ball 0.35,at_ := ⟨2,0,0.35⟩,drive := .free 5 1000,toss := some 12}
def carry (_ : Nat) : Input := {move := X,hold := true}
-- A run with a carried solid breaks nothing and hurts nobody. The throw does.
def bricks (x : Float) : Solid := {box "bricks" ⟨x,0,1.5⟩ ⟨0.5,6,3⟩ with breaks := some 100}
def beetle : Solid := {name := "beetle",shape := .ball 0.7,at_ := ⟨9,0,0.7⟩,hurts := true,launch := 9}
#guard [bricks 9,beetle].all fun s => let (w,p) := after (world [pebble,s]) {} 45 carry; w.removed == [] && p.held == some 1
#guard [bricks 9,beetle].all fun s => (after (world [pebble,s]) {} 90 fun k => if k < 35 then carry k else {}).1.removed == [2]
-- A throw breaks a wall at once, also after an earlier touch that breaks it much later.
#guard [true,false].all fun touch => (after (world [pebble,bricks 5]) ⟨3,0,0⟩ 260 fun k =>
  if k < 60 then (if touch then ahead k else {}) else if k < 130 then {move := -X,hold := true} else if k < 140 then carry k else {}).1.removed == [2]
-- Only one player holds a solid. After the throw another one can take it.
#guard
  let g := world [{pebble with at_ := ⟨0,0,0.35⟩}]
  let scene := g.scene (Scene.fixed g) g.begin_
  let (p,w) := g.stepPlayer scene g.begin_ {at_ := ⟨-0.8,0,0⟩} {hold := true}
  let (q,w) := g.stepPlayer scene w {at_ := ⟨0.8,0,0⟩} {hold := true}
  p.held == some 1 && q.held == none && w.held == [1] && (g.stepPlayer scene w p {}).2.held == []

-- A door opens when the solid that it needs disappears after its time.
def melts (gone : Option Float) : List Solid := [{box "ice" ⟨3,5,1⟩ ⟨1,1,1⟩ with gone},door ["ice"]]
#guard passes (melts (some 0.5)) && !passes (melts (some 60)) && !passes (melts none)

/-! ## Falls onto thin solids -/
def sheet (thick : Float) (s : List Solid := []) : Blockout := {solids := (box "plate" ⟨0,0,-thick/2⟩ ⟨80,80,thick⟩ :: s).toArray,floor := -50}
#guard [0.1,0.3,1].all fun thick => (List.range 25).all fun h => (after (sheet thick) ⟨0,0,4*h.toFloat⟩ 200).2.at_.z > -0.05
#guard [Shape.ball 0.35,.box ⟨0.6,0.6,0.6⟩].all fun shape => (List.range 12).all fun h =>
  (bodyAt (after (sheet 0.3 [{name := "b",shape,at_ := ⟨5,0,1+5*h.toFloat⟩,drive := .free 5 1000}]) {} 200).1 1).z > 0.2

/-! ## Searches and crowds -/
def island (width : Float) : Trail := {
  level := {solids := #[box "a" ⟨0,0,-0.5⟩ ⟨8,6,1⟩,box "b" ⟨8+width,0,-0.5⟩ ⟨8,6,1⟩]}
  start := ⟨-3,0,0⟩, finish := ⟨⟨8+width,0,1⟩,⟨4,6,2⟩⟩}
def ok (c : Trail) : Bool := (c.run?).script?.any (c.confirms ·)
#guard ok (island 0) && ok (island 3) && !ok (island 9)
#guard match (island 9).run? with | .stuck _ p => p.x > 3 | _ => false
#guard !(island 3).confirms [⟨{move := X},200⟩]
def team : List Bot := (List.range 6).map fun i => {start := ⟨-3,i.toFloat-2.5,0⟩,lane := i.toFloat-2.5}
#guard ((island 2).race team 20).finished.length == 6 && ((island 9).race team 5).finished == []
#guard reprStr ((island 2).race team 6 3) == reprStr ((island 2).race team 6 3)
#guard ((island 9).race team 5).falls.all fun p => p.x < 5

-- Boxes stop on a thin sheet from every angle, and do not pass a thin wall.
def brick (turn : Float) : Solid := {name := "b",shape := .box ⟨0.6,0.6,0.6⟩,at_ := ⟨5,0,1+turn/12⟩,turns := [(X,turn)],drive := .free 5 1000}
#guard [0.05,0.15].all fun thick => (List.range 12).all fun k => (bodyAt (after (sheet thick [brick (31*k.toFloat)]) {} 160).1 1).z > 0
#guard (bodyAt (after (sheet 1 [{brick 20 with at_ := ⟨-5,0,1⟩,drive := .free 5 1000 0 ⟨20,0,0⟩},box "wall" ⟨0,3,3⟩ ⟨0.05,14,8⟩]) ⟨-9,-9,0⟩ 60).1 1).x < 0
-- A fast wide slab stops too, and its center stays above the sheet while it turns.
def free (name : String) (at_ size : Vec) (v : Vec := {}) (m : Float := 20) : Solid := {box name at_ size with drive := .free m 1000 0 v}
def places (g : List Solid) (n : Nat) : List Vec :=
  (((({solids := g.toArray,floor := -90} : Blockout).beats n).back?.map fun b => b.calm.bodies.toList.filterMap id).getD []).map (·.frame.at_)
#guard [(10.9,187.0),(19.9,357)].all fun (z,a) =>
  (places [box "sheet" ⟨0,0,-0.025⟩ ⟨200,200,0.05⟩,{free "slab" ⟨5,0,z⟩ ⟨2,2,0.2⟩ with turns := [(⟨1,0,0⟩,a)]}] 170).all (0 < ·.z)
-- A plank rests on two ledges. A slab slides over tiles as over one floor.
#guard [0.05,0.1,0.3].all fun o => (places [box "a" ⟨-5,0,-0.5⟩ ⟨6+2*o,4,1⟩,box "b" ⟨5,0,-0.5⟩ ⟨6+2*o,4,1⟩,free "p" ⟨0,0,0.1⟩ ⟨4,1,0.2⟩] 80).all fun p =>
  near p.z 0.1
#guard [1,1.3,1.5,1.8].all fun x =>
  let tiles := (List.range 20).map fun k => box s!"t{k}" ⟨k.toFloat,0,-0.5⟩ ⟨1,6,1⟩
  let slab := {free "slab" ⟨x,0,0.1⟩ ⟨2,2,0.2⟩ ⟨5,0,0⟩ with grip := 0.3}
  (places (tiles ++ [slab]) 90).zip (places [box "floor" ⟨9.5,0,-0.5⟩ ⟨20,6,1⟩,slab] 90) |>.all fun (a,b) => same a b 0.1
-- A plank that falls across a thin fence does not jump to its side.
#guard (places [ground,box "fence" ⟨0,0,0.5⟩ ⟨0.1,4,1⟩,free "p" ⟨-0.3,0,1.3⟩ ⟨4,0.5,0.2⟩] 80).all fun p => near p.x (-0.3) 0.1
-- Free boxes stay on each other, also far over the side. A box with its center beyond the edge falls.
#guard [[0,1.4,0.8],[0,1.5,1],[0.2,1.5,1],[0.3,1.4,0.8]].all fun l => match l with
  | [x,z,s] => (places [ground,free "a" ⟨0,0,0.5⟩ ⟨1,1,1⟩,free "b" ⟨x,0,z⟩ ⟨s,s,s⟩] 200).getLast?.any fun p => same p ⟨x,0,z⟩ 0.02
  | _ => false
#guard (places ([ground] ++ [0.5,1.5,2.5,3.5].map fun z => free s!"b{z}" ⟨0,0,z⟩ ⟨1,1,1⟩) 200).getLast?.any (same · ⟨0,0,3.5⟩ 0.05)
#guard (places [ground,box "a" ⟨0,0,0.5⟩ ⟨1,1,1⟩,free "b" ⟨0.6,0,1.5⟩ ⟨1,1,1⟩] 160).all (·.z < 0.6)
-- Gravity starts a slide on ice from rest, also with a small tick. A slow platform, a fast lift and a turntable carry a box.
def carried (s : Solid) (at_ : Vec) (n : Nat) : Vec := (places [s,free "b" at_ ⟨1,1,1⟩] n).getLast?.getD {}
#guard near (carried {box "p" ⟨0,0,-0.5⟩ ⟨3,3,1⟩ with drive := .path #[{},⟨4,0,0⟩] 200} ⟨0,0,0.5⟩ 1000).x 1
#guard near (carried {box "p" ⟨0,0,-0.5⟩ ⟨6,6,1⟩ with drive := .path #[{},⟨0,0,12⟩] 2} ⟨0,0,0.5⟩ 32).z 10.1 0.4
#guard same (carried {name := "p",shape := .cylinder 3 1,at_ := ⟨0,0,-0.5⟩,drive := .spin Z 2} ⟨1,0,0.5⟩ 900) ⟨0.707,0.707,0.5⟩ 0.05
#guard (((({solids := #[{box "ice" ⟨0,0,-0.5⟩ ⟨80,40,1⟩ with turns := [(Y,3)],grip := 0},{free "b" ⟨0.026,0,0.5⟩ ⟨1,1,1⟩ with turns := [(Y,3)]}],tick := 0.01,floor := -90} :
  Blockout).beats 400).back?.bind fun b => (b.calm.bodies[1]?).join)).any fun b => 5 < b.frame.at_.x
-- A box that lands on a thin wall keeps no hidden speed. A sweeping bar throws a box forward and not along the bar.
#guard let g : Blockout := {solids := #[box "fence" ⟨0,0,1⟩ ⟨0.1,6,2⟩,ground,free "b" ⟨0.02,0,5.5⟩ ⟨1,1,1⟩]}
  (g.beats 200).back?.any fun b => ((b.calm.bodies[2]?).join).any fun b => b.velocity.length < 0.01 && near b.frame.at_.z 0.5
#guard let p := (places [ground,{box "bar" ⟨0,0,0.5⟩ ⟨8,0.3,0.4⟩ with drive := .spin Z 200},free "b" ⟨0,3.5,0.5⟩ ⟨1,1,1⟩] 60).getLast?.getD {}
  p.x < -3 && (p.y - 3.5).abs < 3
def energy (s : Shape) (b : Body) : Float :=
  let turn (e : Vec) (i : Float) := i*(b.spin.dot e)^2/2
  b.velocity.dot b.velocity/2 + 18*b.frame.at_.z + turn b.frame.ex s.inertia.x + turn b.frame.ey s.inertia.y + turn b.frame.ez s.inertia.z
-- A turning post falls as fast as the gravity allows and gains no energy in the air.
#guard let post := {free "b" ⟨0,0,6⟩ ⟨0.3,0.3,2⟩ ⟨12,1,0⟩ with turns := [(X,222),(Y,377.4)]}
  (({solids := #[ground,post]} : Blockout).beats 120).toList.filterMap (fun b => (b.calm.bodies[1]?).join) |>.all fun b => energy (.box ⟨0.3,0.3,2⟩) b < 72.6 + 18*6 && b.frame.at_.z > 0
-- A thin rod stops on a sheet. A flat drum holds a slab.
#guard (places [box "sheet" ⟨0,0,-0.05⟩ ⟨100,100,0.1⟩,{name := "rod",shape := .cylinder 0.1 2,at_ := ⟨0,0,4⟩,turns := [(X,70)],drive := .free 5 1000 0 ⟨1,0,-12⟩}] 100).all (0 < ·.z)
#guard near ((places [ground,{name := "drum",shape := .cylinder 0.5 0.6,at_ := ⟨0,0,0.3⟩},free "slab" ⟨0,0,2⟩ ⟨2,2,0.3⟩] 100).getLast?.getD {}).z 0.75
-- A box slides down a wall of boxes as down one wall.
#guard [15.3,15.55,15.8].all fun z =>
  near ((places ((List.range 20).map (fun k => box s!"w{k}" ⟨1,0,k.toFloat+0.5⟩ ⟨1,6,1⟩) ++ [free "b" ⟨0.004,0,z⟩ ⟨1,1,1⟩]) 36).getLast?.getD {}).x 0 0.05
-- The order of two free bodies does not change their friction.
#guard let base := {free "base" ⟨0,0,0.25⟩ ⟨12,3,0.5⟩ {} 5000 with grip := 0}
  let top := free "top" ⟨-4,0,0.75⟩ ⟨0.5,0.5,0.5⟩ ⟨5,0,0⟩ 5
  near ((places [ground,base,top] 60).getD 1 {}).x 3.5 0.1 && near ((places [ground,top,base] 60).getD 0 {}).x 3.5 0.1
-- A ball rolls over the seams of tiles as over one floor. It slides first and keeps 5/7 of its speed.
#guard [[box "floor" ⟨50,0,-0.5⟩ ⟨200,4,1⟩],(List.range 60).map fun k => box s!"t{k}" ⟨k.toFloat*2-10,0,-0.5⟩ ⟨2,4,1⟩].all fun l =>
  (({solids := (l ++ [({name := "ball",shape := .ball 0.35,at_ := ⟨0,0,0.35⟩,drive := .free 5 1000 0 ⟨12,0,0⟩} : Solid)]).toArray} : Blockout).beats
    160).back?.any fun b => ((b.calm.bodies[l.length]?).join).any fun b => near b.velocity.x (12*5/7) 0.06 && near b.frame.at_.z 0.35 0.006
-- A capsule that lands on one end comes to rest on a thin sheet.
#guard [0.05,0.1].all fun h => [70,80,85,87].all fun a =>
  (({solids := #[box "sheet" ⟨0,0,-h/2⟩ ⟨80,80,h⟩,{name := "log",shape := .capsule 0.4 2,at_ := ⟨0,0,4⟩,turns := [(X,a)],drive := .free 20 1000 0 {}}]} :
    Blockout).beats 300).back?.any fun b => ((b.calm.bodies[1]?).join).any fun b => b.velocity.length < 0.1 && near b.frame.at_.z 0.4 0.02
-- A small ball stays on a tile when the next tile rises beside it.
#guard (places [box "l" ⟨-1,0,-0.5⟩ ⟨2,4,1⟩,{box "r" ⟨1,0,-1.5⟩ ⟨2,4,3⟩ with drive := .path #[{},⟨0,0,1⟩] 1},
  {name := "ball",shape := .ball 0.05,at_ := ⟨0.02,0,0.05⟩,drive := .free 5 1000 0 {}}] 120).all (0 < ·.z)
-- A ball rolls over free tiles in the same way in both orders of the solids.
#guard let l := (List.range 8).map fun k => free s!"t{k}" ⟨k.toFloat*2-1,0,0.5⟩ ⟨2,4,1⟩ {} 500
  let ball : Solid := {name := "ball",shape := .ball 0.35,at_ := ⟨0,0,1.35⟩,drive := .free 5 1000 0 ⟨7,0,0⟩}
  same ((places ([ground] ++ l ++ [ball]) 60).getLast?.getD {}) ((places ([ground,ball] ++ l) 60).getD 0 {}) 0.02
-- Walls that close on three crates do not push a crate into the ground.
#guard [1,3,8].all fun v =>
  let wall (n : String) (x way : Float) := {box n ⟨x,0,1.5⟩ ⟨1,6,3⟩ with drive := .path #[{},⟨way,0,0⟩] (6.8/v)}
  let l := [ground,wall "left" (-4.5) 3.4,wall "right" 4.5 (-3.4),free "a" ⟨-1.6,0,1.1⟩ ⟨1,1,1⟩,free "b" ⟨0,0.2,1.1⟩ ⟨1,1,1⟩,free "c" ⟨1.6,0.4,1.1⟩ ⟨1,1,1⟩]
  (({solids := l.toArray} : Blockout).beats 160).all fun b => b.calm.bodies.all fun b => b.all (0.4 < ·.frame.at_.z)
-- A sheet of five centimeters that rises by one meter per step takes a crate, a ball and a player along.
def sheetUp (v : Float) : Solid := {box "sheet" ⟨0,0,-3.025⟩ ⟨6,6,0.05⟩ with drive := .path #[{},⟨0,0,200⟩] (400/v)}
#guard [10,24,40].all fun v => (places [sheetUp v,free "b" ⟨0,0,0.5⟩ ⟨1,1,1⟩] 40 ++ places [sheetUp v,{free "b" ⟨0,0,0.5⟩ {} with shape := .ball 0.3}] 40).all (v-3 < ·.z)
#guard [10,24,40].all fun v => near (after {solids := #[sheetUp v],floor := -90} {} 40).2.at_.z (v-3)
-- A crate that lands on a lift going down follows it with the same speed.
#guard [2,3.5,4,5].all fun v => (({solids := #[{box "lift" ⟨0,0,-0.5⟩ ⟨4,4,1⟩ with drive := .path #[{},⟨0,0,2*v⟩] 4},free "b" ⟨0,0,0.25⟩ ⟨0.5,0.5,0.5⟩],floor := -90} :
  Blockout).beats 156).back?.any fun b => ((b.calm.bodies[1]?).join).any fun x => near x.velocity.z (-v) 0.01 &&
    (b.scene[0]?).any fun lift => near (x.frame.at_.z - lift.next.at_.z) 0.75 0.01
-- A thin piston presses neither a crate, nor a stack, nor a player through the ground. This also holds for a floor with `gone`.
def piston (h way time : Float) : Solid := {box "piston" ⟨0,0,4⟩ ⟨3,3,h⟩ with drive := .path #[{},⟨0,0,-way⟩] time}
def lowest (l : List Solid) (n : Nat) : Float :=
  (({solids := l.toArray,floor := -90} : Blockout).beats n).foldl (fun m b => b.calm.bodies.foldl (fun m b => (b.map (·.frame.at_.z)).elim m (min m)) m) 99
#guard [1.5,2.5,3.1,4.2].all fun t =>
  0.1 < lowest [box "floor" ⟨0,0,-0.1⟩ ⟨20,20,0.2⟩,piston 0.1 3.85 t,free "c" ⟨0,0,0.2⟩ ⟨0.4,0.4,0.4⟩] 260 &&
  0.1 < lowest [ground,piston 0.1 3.7 t,free "c" ⟨0,0,0.25⟩ ⟨0.5,0.5,0.5⟩,free "d" ⟨0,0,0.75⟩ ⟨0.5,0.5,0.5⟩] 260 &&
  0.1 < lowest [{ground with gone := some 100},piston 0.4 3.7 t,free "c" ⟨0,0,0.25⟩ ⟨0.5,0.5,0.5⟩] 260
#guard [1.5,2.02,2.8].all fun t => [40,120,200].all fun n => near (after {solids := #[ground,piston 1 2.7 t],floor := -90} {} n).2.at_.z 0
-- A piston that nearly closes does not move the player, and a press does not lift the crate that it passes.
#guard [0.1,0.4,1].all fun h => [1.5,2.7,3.5].all fun t =>
  let g : Blockout := {solids := #[ground,piston h (3.9-h/2) t],floor := -90}
  ((g.beats 240).foldl (fun (ok,w,p) b => let (w,p) := g.step b w p ({} : Input); (ok && -0.01 < p.at_.z && p.at_.z < 0.15,w,p)) (true,g.begin_,({at_ := {}} : Player))).1
#guard [2,3.5,5].all fun t => [(1,0.4,3.7),(1,0.1,3.85),(0.5,0.1,3.85)].all fun ((size,h,way) : Float × Float × Float) =>
  (({solids := #[ground,piston h way t,free "c" ⟨0,0,size/2⟩ ⟨size,size,size⟩]} : Blockout).beats 300).all fun b => b.calm.bodies.all (·.all fun x => x.frame.at_.z < size/2 + 0.1)
-- A player stops where a ceiling comes down to the floor, below land and below a ramp.
#guard ([0.1,0.5,1].map fun s => ({name := "land",shape := .ground 1 20 20 fun x _ => s*(20-x),at_ := ⟨-5,-10,2⟩} : Solid)).all fun s =>
  near (after {solids := #[ground,s],floor := -90} ⟨-4.5,0.3,0⟩ 200 ahead).2.at_.z 0 0.05
#guard [6,11,20].all fun a =>
  near (after {solids := #[box "floor" ⟨0,0,-0.1⟩ ⟨60,60,0.2⟩,{box "ramp" ⟨0,0,1.2⟩ ⟨20,6,0.2⟩ with turns := [(Y,a)]}],floor := -90} ⟨-8,0,0⟩ 200 ahead).2.at_.z 0 0.05
-- A trench or a room that is a little too narrow holds the player up, and the player can walk on.
def trench (tilt gap : Float) : List Solid := let y := 0.5 + gap/2 + 2*(Angle.radians tilt).tan
  [{box "left" ⟨0,y,0⟩ ⟨20,1,4⟩ with turns := [(X,-tilt)]},{box "right" ⟨0,-y,0⟩ ⟨20,1,4⟩ with turns := [(X,tilt)]},box "base" ⟨0,0,-2.5⟩ ⟨40,40,1⟩]
#guard [(0.5,0.6),(2,0.6),(5,0.3)].all fun ((tilt,gap) : Float × Float) => 5 < (after {solids := (trench tilt gap).toArray,floor := -90} ⟨0,0,2.2⟩ 120 ahead).2.at_.x
#guard [0.4,0.65].all fun gap => 5 < (after {solids := #[ground,box "left" ⟨0,0.5+gap/2,1⟩ ⟨3,1,3⟩,box "right" ⟨0,-0.5-gap/2,1⟩ ⟨3,1,3⟩]} {} 80 ahead).2.at_.x
-- Walls that hold the player are no ground. A player between them can jump once and cannot climb by jumps.
def high (l : List Solid) (n every : Nat) (from_ : Nat := 0) : Float :=
  ((({solids := (ground :: l).toArray} : Blockout).beats n).foldl (init := (({solids := (ground :: l).toArray} : Blockout).begin_,({at_ := {}} : Player),0,(0 : Float))) fun (w,p,k,top) b =>
    let (w,p) := ({solids := (ground :: l).toArray} : Blockout).step b w p (if k < from_ then {move := X} else {move := ⟨0,if k/20 % 2 == 0 then 1 else -1,0⟩,jump := k % every == 0})
    (w,p,k+1,max top p.at_.z)).2.2.2
#guard [0.61,0.64,0.65].all fun gap => [1,7].all fun every => let top := high [box "left" ⟨0,0.5+gap/2,5⟩ ⟨6,1,10⟩,box "right" ⟨0,-0.5-gap/2,5⟩ ⟨6,1,10⟩] 300 every
  1.2 < top && top < 1.35
#guard [0.5,2].all fun turn => high [{box "left" ⟨0,0.9,3⟩ ⟨14,1,6⟩ with turns := [(Z,-turn)]},{box "right" ⟨0,-0.9,3⟩ ⟨14,1,6⟩ with turns := [(Z,turn)]}] 300 1 80 < 1.35
-- A player who walks into a narrow place gets out in each direction that leads back.
#guard [0.045,-0.045].all fun y => [⟨-1,0,0⟩,⟨-0.95,0.3,0⟩,⟨-0.7,-0.7,0⟩].all fun (back : Vec) =>
  let g : Blockout := {solids := #[box "base" ⟨0,0,-0.5⟩ ⟨200,200,1⟩,box "left" ⟨3,0.9,3⟩ ⟨14,1,6⟩,{box "right" ⟨3,-0.9,3⟩ ⟨14,1,6⟩ with turns := [(Z,3)]}]}
  let at_ (n : Nat) := (after g ⟨-3,y,0⟩ n fun k => {move := if k < 200 then ⟨1,-0.1,0⟩ else back}).2.at_.x
  0 < at_ 200 && at_ 500 < at_ 200 - 1
-- A moving solid keeps the speed of its belt, and a player slides down a steep solid that moves.
#guard (after {solids := #[{box "ferry" ⟨0,0,-0.2⟩ ⟨30,6,0.4⟩ with belt := ⟨4,0,0⟩,drive := .path #[{},⟨20,0,0⟩] 8}]} ⟨-10,0,0⟩ 60 ahead).2.velocity.x > 14.5
-- A post and a drum that turn fast stop the player.
#guard [(0.4,1216),(0.2,4000)].all fun ((size,rate) : Float × Float) => (List.range 6).all fun k => (List.range 60).all fun n =>
  let p := (after {solids := #[ground,{box "post" ⟨0,0,1.55⟩ ⟨size,size,3⟩ with drive := .spin Z rate}]} ⟨-1,0.03*k.toFloat-0.08,0⟩ n ahead).2.at_
  size/2 - 0.02 < max p.x.abs p.y.abs
#guard (after {solids := #[ground,{name := "drum",shape := .cylinder 0.2 4,at_ := ⟨0,0,0.22⟩,turns := [(X,90)],drive := .spin Y 3000}]} ⟨-2,0,0⟩ 60 ahead).2.at_.x.abs > 0.2
-- A low plate that turns stops a jump. A tilted lift that rises catches a crate.
#guard (List.range 12).all fun k => (after {solids := #[ground,{box "plate" ⟨0,0,1.75⟩ ⟨3,3,0.2⟩ with drive := .spin Z 30}]} {} (k+20) fun n => {jump := n == 20}).2.at_.z < 0.2
#guard [2,3.5].all fun v => [3,5.7,20].all fun tilt =>
  let lift := {box "lift" ⟨0,0,1⟩ ⟨3,3,0.5⟩ with turns := [(Y,tilt)],drive := .path #[{},⟨0,0,2*v⟩] 4}
  (({solids := #[lift,free "c" ⟨0.3,0.05,3.05⟩ ⟨1,0.6,0.6⟩],floor := -90} : Blockout).beats 30).all fun b => ((b.calm.bodies[1]?).join).any fun x => (b.scene[0]?).any fun s => 0 < (s.now.toLocal x.frame.at_).z
-- A crate between a door and a wall stops the door.
#guard let g : Blockout := {solids := #[ground,{box "door" ⟨0,0,1.05⟩ ⟨2,0.1,2⟩ with drive := .hinge 20 Z 90 0},free "c" ⟨0.4,0.56,0.5⟩ ⟨1,1,1⟩,box "wall" ⟨0,1.31,1.5⟩ ⟨6,0.5,3⟩]}
  (((g.beats 80).foldl (fun (w,p) b => g.step b w p {move := Y}) (g.begin_,({at_ := ⟨0.6,-0.6,0⟩} : Player))).1.bodies[1]?).join.any (·.tilt.abs < 20)
-- A box that falls into a hole of the land does not come up again. A point inside the land finds the nearest side.
def holed : Shape := .ground 1 40 40 fun x y => let d := max (x-20).abs (y-20).abs; if 3.5 ≤ d && d ≤ 6 then 0/0 else 0
def tumbling : Solid := {box "b" ⟨-0.976,-1.739,3.381⟩ ⟨4,3,1⟩ with
  turns := [(X,146.803596),(Y,320.966371)],drive := .free 60 1000 0 ⟨0.385658,-0.155665,-0.622751⟩}
#guard (places [{name := "land",shape := holed,at_ := ⟨-20,-20,0⟩},tumbling] 120).all (·.z < -20)
#guard same (holed.gap ⟨22.9,20,-0.5⟩).2 X && near (holed.gap ⟨22.9,20,-0.5⟩).1 (-0.1) && same (holed.gap ⟨20.5,20.5,-1.9⟩).2 (-Z) && same (holed.gap ⟨20.5,20.5,-0.5⟩).2 Z
-- Two free bodies that start inside each other do not climb.
#guard lowest [ground,free "plate" ⟨0,0,5⟩ ⟨1.5,1.5,0.1⟩ {} 60,{name := "log",shape := .cylinder 0.4 2,at_ := ⟨0.1,0.05,4.95⟩,drive := .free 5 1000 0 {}}] 200 < 0.1
-- A peak and a ridge hold the middle of a box.
#guard [fun x y : Float => if x == 10 && y == 10 then (1 : Float) else 0,fun x _ => if x == 10 then 1 else 0].all fun f =>
  (places [{name := "land",shape := Shape.ground 1 20 20 f,at_ := ⟨-10,-10,0⟩},free "b" ⟨0,0,1.6⟩ ⟨3,3,0.4⟩] 60).all fun p => near p.z 1.2 0.03
-- A stack at rest keeps its impulses, and the next step starts from them.
#guard let w := (({solids := #[ground,free "a" ⟨0,0,0.5⟩ ⟨1,1,1⟩,free "b" ⟨0,0,1.5⟩ ⟨1,1,1⟩]} : Blockout).beats 100).back?.map (·.calm)
  w.any fun w => near (w.pushes.foldl (fun n (_,_,_,jn,_) => n + jn) 0) (3*20*18*0.025) 0.3
-- A body that starts inside the ground comes out.
#guard [free "b" ⟨0,0,0.1⟩ ⟨1,1,1⟩,{free "b" ⟨0,0,0.1⟩ {} with shape := .ball 0.5}].all fun s => (places [ground,s] 80).all (near ·.z 0.5)

/-! ## Random drops
Two bodies fall on tiles, beams, a slope or a drum. None passes through the floor, and no step adds much energy. -/
def forms : Array Shape := #[.box ⟨0.8,0.8,0.8⟩,.box ⟨3,0.5,0.2⟩,.box ⟨0.3,0.3,2⟩,.box ⟨2,2,0.2⟩,.cylinder 0.1 2,.cylinder 0.6 0.5,.capsule 0.3 1.6,.ball 0.4]
def floors : Array (List Solid) := #[
  (List.range 100).map fun k => box s!"t{k}" ⟨(k%10).toFloat*2-9,(k/10).toFloat*2-9,-0.05⟩ ⟨2,2,0.1⟩,
  [ground,box "low" ⟨0,0,1⟩ ⟨0.2,10,0.2⟩,box "high" ⟨1.5,0,0.5⟩ ⟨0.5,10,1⟩],
  [{box "slope" ⟨0,0,-0.5⟩ ⟨90,60,1⟩ with turns := [(Y,20)]}],
  [ground,{name := "drum",shape := .cylinder 1 0.8,at_ := ⟨0,0,0.4⟩}]]
def lands (seed : Nat) : Bool := Id.run do
  let mut s : UInt64 := .ofNat (seed*7919+13)
  let mut v : Array Float := #[]
  for _ in [0:12] do
    s := draw s
    v := v.push (((s >>> 40).toNat % 1000).toFloat/1000)
  let r (i : Nat) := v.getD i 0
  let form (i : Nat) := forms.getD (r i*7.99).toUInt64.toNat default
  let body (i : Nat) (z : Float) : Solid := {
    name := s!"b{i}",shape := form i,at_ := ⟨r (i+1)*2-1,r (i+2)*2-1,z⟩
    turns := [(X,360*r (i+3)),(Y,360*r (i+4))],drive := .free 20 1000 0 ⟨r (i+5)*10-5,0,-r (i+2)*10⟩}
  let mut last : Float := 1e9
  for b in ({solids := (floors.getD (seed%4) [] ++ [body 0 4,body 6 7]).toArray,floor := -90} : Blockout).beats 200 do
    let l := b.calm.bodies.toList.filterMap id
    let now := (l.zip [form 0,form 6]).foldl (fun e (b,s) => e + energy s b) 0
    if !(now < last + 4) || (seed%4 != 2 && l.any fun b => b.frame.at_.z < 0 && max b.frame.at_.x.abs b.frame.at_.y.abs < 10) then return false
    last := now
  return true
#guard (((List.range 80).map fun seed => Gamelib.spawn fun _ => lands seed).map Task.get).all id

/-! ## Contact of two boxes -/
def meet (a b : Vec) (at_ : Vec) (turn : Float) := boxContact a ({at_} : Frame) b (({} : Frame).turn {} Z turn)
#guard (meet ⟨2,2,2⟩ ⟨2,2,2⟩ ⟨0.5,0,1.9⟩ 0).any fun (n,v,l) => same n Z && near v 0.1 && l.size == 4 && l.all fun (p,k) => near k 0.1 && near p.z 0.95
#guard (meet ⟨2,2,2⟩ ⟨2,2,2⟩ ⟨0,0,2.02⟩ 0).isNone && (meet ⟨2,2,2⟩ ⟨2,2,2⟩ ⟨2.3,0,0⟩ 45).any (same ·.1 X)
-- Two crossed beams on their edges touch in one point.
#guard (boxContact ⟨4,1,1⟩ (({at_ := ⟨0,0,1.38⟩} : Frame).turn ⟨0,0,1.38⟩ X 45) ⟨1,4,1⟩ (({} : Frame).turn {} Y 45)).any fun (n,v,l) =>
  same n Z && near v 0.034 && l.size == 1 && l.all fun (p,_) => same p ⟨0,0,0.69⟩ 0.03
#guard (places [{box "ice" ⟨0,0,-0.5⟩ ⟨80,40,1⟩ with turns := [(Y,1)],grip := 0},{free "b" ⟨0,0,0.55⟩ ⟨1,1,1⟩ with turns := [(Y,1)]}] 160).all (1 < ·.x)
-- The seams of a floor do not stop a small fast ball.
def slide (tiles : Nat) : Float :=
  let floor : List Solid := (List.range tiles).map fun k => ({box s!"tile {k}" ⟨(k.toFloat+0.5)*40/tiles.toFloat,0,-0.5⟩ ⟨40/tiles.toFloat,4,1⟩ with grip := 0} : Solid)
  let marble : Solid := {name := "b",shape := .ball 0.1,at_ := ⟨1.5,0,0.1⟩,drive := .free 5 1000 0 ⟨12,0,0⟩}
  let g : Blockout := {solids := (floor ++ [marble]).toArray}
  (bodyAt (((g.beats 60).back?.map (·.calm)).getD g.begin_) tiles).x
#guard near (slide 1) 19.5 0.1 && near (slide 40) (slide 1) 0.1 && near (slide 80) (slide 1) 0.1
-- A ball rolls through the old place of a crate or a pebble that a player has moved.
def crossing (s : Solid) (hold : Bool) (n : Nat := 260) : Float :=
  let g : Blockout := {solids := #[box "field" ⟨0,0,-0.5⟩ ⟨80,80,1⟩,{name := "b",shape := .ball 0.35,at_ := ⟨3,-14,0.35⟩,drive := .free 5 1000 0 ⟨0,4,0⟩},s]}
  (bodyAt (after g ⟨1,0,0⟩ n fun k => {ahead k with hold}).1 1).y
def far_ : Solid := box "stone" ⟨30,30,0.5⟩ ⟨1,1,1⟩
#guard near (crossing {box "crate" ⟨3,0,0.5⟩ ⟨1,1,1⟩ with drive := .free 20 1000} false) (crossing far_ false) 0.1
#guard near (crossing {pebble with at_ := ⟨3,0,0.35⟩} true) (crossing far_ true) 0.1
#guard crossing (box "crate" ⟨3,0,0.5⟩ ⟨1,1,1⟩) false < 0

-- A race needs the solids in `takes`. An item that one player takes counts for all.
def stall (y : Float) : Trail :=
  {level := world [{key with at_ := ⟨5,y,0.5⟩}],start := {},finish := ⟨⟨10,0,1⟩,⟨2,9,3⟩⟩,takes := ["key"]}
#guard ((stall 15).race [{start := {}}] 6).finished.isEmpty && ((stall 0).race [{start := {}}] 6).finished.length == 1
#guard ((stall 0).race [{start := {}},{start := ⟨-2,4,0⟩,lane := 4}] 8).finished.length == 2
-- A bot leaves its lane to take the item at a mark.
#guard [0,2,4].all fun lane => (({stall 0 with marks := [⟨5,0,0⟩]} : Trail).race [{start := {},lane}] 10).finished.length == 1
-- An item that disappears is lost, also if a door needs it. An unknown name is never taken.
-- An item that disappears with its need is lost too, but the player can take it before.
def thawing (y : Float) (gone : Float) : Trail :=
  let g := (stall 3).level
  {stall 3 with level := {g with solids := #[ground,{box "ice" ⟨0,-9,1⟩ ⟨1,1,2⟩ with gone := some gone},{key with at_ := ⟨5,y,0.5⟩,needs := ["ice"]}]}}
#guard ((thawing 9 0.5).race [{start := {}}] 6).finished.isEmpty && ((thawing 0 4).race [{start := {}}] 6).finished.length == 1
def melting (gone : Option Float) : Trail :=
  let g := (stall 3).level
  {stall 3 with level := {g with solids := #[ground,{key with at_ := ⟨5,9,0.5⟩,gone},{box "gate" ⟨0,-9,1⟩ ⟨1,1,2⟩ with needs := ["key"]}]}}
#guard !ok (melting (some 0.5)) && ((melting (some 0.5)).race [{start := {}}] 6).finished.isEmpty
#guard ((after (melting (some 0.5)).level {} 40).1.removed.length,(after (melting (some 0.5)).level {} 40).1.expired) == (2,[1])
#guard !ok {stall 0 with takes := ["kye"]} && (({stall 0 with takes := ["kye"]} : Trail).race [{start := {}}] 6).finished.isEmpty

-- A checkpoint must lie outside the reach of the bar.
#guard (world [bar 90]).keeps ⟨8,0,0⟩ 4 && !(world [bar 90]).keeps ⟨5,0,0⟩ 4 && !(world []).keeps ⟨30,0,0⟩ 4

/-! ## Invalid levels -/
#guard (world [bar 90,seesaw 25 0,log 15]).issues == []
#guard ({solids := #[box "a" {} ⟨1,0,1⟩,{box "a" {} X with shape := .cylinder 2 1,drive := .free 1 1},
  {box "c" {} Z with shape := .ball 1,drive := .path #[] 1}], runner := {radius := 1}} : Blockout).issues ==
  [.badShape "a",.badDrive "a",.badDrive "c",.sameName "a",.badRunner]
-- A body without a jump is valid, and the jump input leaves it on the ground. A jump below zero or without an end is a fault.
def grounded (jump : Float) : Blockout := {solids := #[box "a" ⟨0,0,-0.5⟩ ⟨20,20,1⟩], runner := {jump}}
#guard (grounded 0).issues == [] && [-1,1/0,0/0].all fun j => (grounded j).issues == [.badRunner]
def top (jump : Float) : Float := (((grounded jump).beats 30).foldl (fun (m,w,q) b => let (w,q) := (grounded jump).step b w q {jump := true}; (max m q.at_.z,w,q)) ((0 : Float),(grounded jump).begin_,({at_ := {}} : Player))).1
#guard top 0 < 0.05 && 1 < top 7
#guard [1/0,0/0].all fun (x : Float) => (world [box "a" ⟨x,0,0⟩ X]).issues == [.badShape "a"] &&
  [{box "a" {} X with launch := x},{box "a" {} X with belt := ⟨x,0,0⟩},{box "a" {} X with drive := .spin Z x},
    {box "a" {} X with drive := .path #[{},⟨x,0,0⟩] 1}].all fun s => (world [s]).issues.contains (.badDrive "a")
-- A division by zero in a size or a tick does not stop the engine.
#guard parts (1/0) 7 == 7 && parts (0/0) == 0 && parts (-1) == 0 && parts 2.1 == 3
#guard [{box "a" ⟨1,0,0.5⟩ X with shape := .capsule 0 2,drive := .free 20 5},{box "a" ⟨1,0,0⟩ X with shape := .hills 0 #[#[0,1],#[1,0]]}].all fun s =>
  (after {solids := #[ground,s]} {} 10 ahead).1.steps == 10 && (after {solids := #[ground],runner := {radius := 0}} {} 10 ahead).1.steps == 10
#guard (world [box "deep" ⟨0,0,0.2⟩ ⟨1,1,1⟩]).overlaps == [("deep","ground")]
end GamelibTest.Blockout
