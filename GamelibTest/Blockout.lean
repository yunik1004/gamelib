import Gamelib.Space.Blockout.Play

namespace GamelibTest.Blockout
open Gamelib Blockout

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
def box (name : String) (at_ size : Vec) : Solid := {name, shape := .box size, at_}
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
  at_ := ⟨-20,0,20*(radians angle).tan⟩ + (slope angle).start.dir Z}
def rolled (angle : Float) (steps : Nat) : Body :=
  let g : Blockout := {solids := #[slope angle,log angle]}
  (((g.beats steps).back?.bind fun b => (b.calm.bodies[1]?).join)).getD default
#guard [10,15,20].all fun a => let b := rolled a 80
  near (b.velocity.length / (2/3*18*(radians a).sin*2)) 1 0.05 && near (b.spin.length*0.5/b.velocity.length) 1 0.05
#guard (rolled 15 120).frame.at_.y.abs < 0.1
#guard let b := rolled 0 80; b.velocity.length < 0.1 && near b.frame.at_.z 1 0.03
def seesaw (limit spring : Float) : Solid := {box "seesaw" ⟨0,0,3⟩ ⟨10,3,0.4⟩ with drive := .hinge 300 Y limit spring}
def tilt (limit spring x : Float) (steps : Nat) : Float :=
  ((((after (world [seesaw limit spring]) ⟨x,0,3.2⟩ steps).1.bodies[1]?).join).map fun (b : Body) => b.tilt).getD 0
#guard 0 < tilt 25 0 3 10 && tilt 25 0 (-3) 10 < 0 && near (tilt 25 0 3 80) 25
-- The nearer player tilts it less far in the same time. A strong spring holds it.
#guard tilt 25 0 1 20 < tilt 25 0 3 20 && tilt 25 900 3 80 < 8
-- A running player pushes a light crate. Friction holds the heavy one.
def crate (mass : Float) : Float :=
  let s : Solid := {box "crate" ⟨3,0,0.5⟩ ⟨1,1,1⟩ with drive := .free mass 100}
  ((((after (world [s]) {} 80 ahead).1.bodies[1]?).join).map fun (b : Body) => b.frame.at_.x).getD 0
#guard crate 300 < 3.05 && 5 < crate 100 && crate 100 < crate 30
-- A free body returns to its start.
def drop : Blockout := world [{name := "ball", shape := .ball 0.5, at_ := ⟨0,0,4⟩, drive := .free 10 2}]
def ballAt (n : Nat) : Float := (((drop.beats n).back?.bind fun b => (b.calm.bodies[1]?).join).map fun (b : Body) => b.frame.at_.z).getD 0
#guard near (ballAt 79) 0.5 0.05 && 3.8 < ballAt 82

/-- The shared beats and a full computation of all bodies agree after a touch. -/
def pair : Blockout := world [seesaw 25 0,{box "crate" ⟨3,9,0.5⟩ ⟨1,1,1⟩ with drive := .free 50 1}]
def slow (n : Nat) : World × Player := (List.range n).foldl (init := (pair.begin_,{at_ := ⟨3,0,3.2⟩})) fun (w,p) _ =>
  let scene := pair.scene (Scene.fixed pair) w
  let (p,w) := pair.stepPlayer scene w p {}
  (pair.stepBodies scene w,p)
#guard let (w,p) := slow 60; let (v,q) := after pair ⟨3,0,3.2⟩ 60; w.bodies == v.bodies && p == q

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

-- A checkpoint must lie outside the reach of the bar.
#guard (world [bar 90]).keeps ⟨8,0,0⟩ 4 && !(world [bar 90]).keeps ⟨5,0,0⟩ 4 && !(world []).keeps ⟨30,0,0⟩ 4

/-! ## Invalid levels -/
#guard (world [bar 90,seesaw 25 0,log 15]).issues == []
#guard ({solids := #[box "a" {} ⟨1,0,1⟩,{box "a" {} X with shape := .cylinder 2 1,drive := .free 1 1},
  {box "c" {} Z with shape := .ball 1,drive := .path #[] 1}], runner := {radius := 1}} : Blockout).issues ==
  [.badShape "a",.badDrive "a",.badDrive "c",.sameName "a",.badRunner]
#guard (world [box "deep" ⟨0,0,0.2⟩ ⟨1,1,1⟩]).overlaps == [("deep","ground")]
end GamelibTest.Blockout
