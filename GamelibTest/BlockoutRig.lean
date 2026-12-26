import Gamelib.Space.Blockout.Rig.Explore
import Gamelib.Space.Blockout.Rig.Power

namespace GamelibTest.BlockoutRig
open Gamelib Blockout Rig

def floor : Solid := .box "floor" ⟨0,0,-0.5⟩ ⟨40,40,1⟩
def loose (s : Solid) (mass : Float) : Solid := {s with drive := .free mass 1e9}
def level (solids : List Solid) : Blockout := {solids := (floor :: solids).toArray, gravity := 10, tick := 0.02}
def rig (solids : List Solid) (joints : List Joint := []) (start : Vec := ⟨-5,0,0⟩) : Rig := {level := level solids, joints, start}
/-- The states after each tick with the same input. -/
def film (r : Rig) (ticks : Nat) (e : Effort := {}) : Array State := Id.run do
  let g := r.ground
  let mut s := r.begin_
  let mut out := #[s]
  for _ in [0:ticks] do
    s := r.step g s e
    out := out.push s
  return out
def last (r : Rig) (ticks : Nat) (e : Effort := {}) : State := (film r ticks e).back!
def finite (s : State) : Bool := s.bodies.all fun b => [b.frame.at_,b.velocity,b.spin].all fun v => (v.x+v.y+v.z).isFinite
def near (a b : Float) (by_ : Float := 0.03) : Bool := (a-b).abs ≤ by_
/-- No tick adds more energy than rounding, and no joint gives way by more than `most`. -/
def calm (r : Rig) (ticks : Nat) (most : Float) : Bool :=
  let g := r.ground
  let l := film r ticks
  l.all (fun s => finite s && r.drift g s ≤ most) &&
    (List.range ticks).all fun i => r.energy g l[i+1]! ≤ r.energy g l[i]! + 3

/-! ## Rest, stacks and the body -/

#guard (rig []).issues == []
-- The body stands without moving, walks with its speed and jumps half a meter.
#guard let s := last (rig []) 200; near (s.part 1).z 0.93 && near (s.part 1).x (-5) 0.001 && s.stands
#guard let s := last (rig []) 200 {move := ⟨1,0,0⟩}; near ((s.bodies[1]!).velocity.x) 3
#guard near ((film (rig []) 60 {jump := true}).foldl (fun m s => max m (s.part 1).z) 0) 1.44 0.05
-- Ice under the foot gives no push.
#guard (last {rig [] with level := {level [] with solids := #[{floor with grip := 0}]}} 100 {move := ⟨1,0,0⟩}).part 1 |>.x |> (near · (-5) 0.01)
def stack : Rig := rig ((List.range 5).map fun i => loose (.box s!"crate {i}" ⟨2,0,0.3+0.6*i.toFloat⟩ ⟨0.6,0.6,0.6⟩) 60)
#guard let s := last stack 500; (List.range 5).all fun i => near (s.part (i+1)).z (0.3+0.6*i.toFloat) && near (s.part (i+1)).x 2
#guard calm stack 300 0.01
-- A fall from ten meters does not pass a thin floor.
#guard let r := {rig [] with level := {level [] with solids := #[.box "sheet" ⟨0,0,-0.05⟩ ⟨40,40,0.1⟩]}, start := ⟨0,0,10⟩}
  0.4 < ((last r 200).part 1).z

/-! ## Joints: energy, drift and limits -/

def bob : Solid := loose (.box "bob" ⟨3,0,4⟩ ⟨0.4,0.4,0.4⟩) 50
def rod : Rig := rig [bob] [{a := "bob", link := .ball ⟨1,0,4⟩}]
def rope : Rig := rig [bob] [{a := "bob", link := .rope ⟨3,0,4⟩ ⟨1,0,4⟩ 2}]
#guard calm rod 600 0.03 && calm rope 600 0.03
-- After twelve seconds the pendulum still reaches most of its height, and it never passes its start.
#guard let l := (film rope 600).toList.drop 400
  let top := l.foldl (fun m s => max m (s.part 1).z) 0
  3.2 < top && top < 4.05
-- A slack rope does nothing: the bob falls first.
#guard let r := rig [bob] [{a := "bob", link := .rope ⟨3,0,4⟩ ⟨3,0,6⟩ 3}]; near ((last r 400).part 1).z 3 0.05
def links : Rig := rig ((List.range 4).map (fun i => loose (.box s!"link {i}" ⟨1.5+i.toFloat,0,6⟩ ⟨1,0.1,0.1⟩) 5) ++ [loose (.box "weight" ⟨5.5,0,6⟩ ⟨1,1,1⟩) 200])
  ({a := "link 0", link := .ball ⟨1,0,6⟩} :: {a := "link 3", b := some "weight", link := .ball ⟨5,0,6⟩} ::
    (List.range 3).map fun i => {a := s!"link {i}", b := some s!"link {i+1}", link := .ball ⟨2+i.toFloat,0,6⟩})
-- A weight forty times as heavy as a link stretches the chain by less than ten centimeters. The chain never gets more energy than at the start.
#guard let g := links.ground
  let l := film links 600
  l.all fun s => finite s && links.drift g s < 0.1 && links.energy g s ≤ links.energy g l[0]! + 1
def door (low high friction : Float) : Rig :=
  rig [loose (.box "door" ⟨2,0.75,1.1⟩ ⟨0.1,1.5,1.9⟩) 40] [{a := "door", link := .hinge ⟨2,0,1.1⟩ ⟨0,0,1⟩ low high friction}] ⟨0,1.2,0⟩
def turned (s : State) : Float := ((s.bodies[1]!).frame.ey.x).abs
def widest (r : Rig) (ticks : Nat) : Float := (film r ticks {move := ⟨1,0,0⟩}).foldl (fun m s => max m (turned s)) 0
-- The body pushes the door open up to its stop. Strong friction keeps it almost shut, but a steady push still moves it slowly.
#guard near (widest (door (-60) 60 0) 200) (Angle.radians 60).sin 0.03
#guard widest (door 0 0 0) 200 < 0.03 && widest (door (-60) 60 2000) 100 < 0.15
#guard calm (door (-60) 60 0) 200 0.01
def lift : Rig := rig [loose (.box "a" ⟨2,0,2⟩ ⟨0.5,0.5,0.5⟩) 60,loose (.box "b" ⟨4,0,2⟩ ⟨0.5,0.5,0.5⟩) 50]
  [{a := "a", b := some "b", link := .pulley ⟨2,0,2.25⟩ ⟨2,0,5⟩ ⟨4,0,5⟩ ⟨4,0,2.25⟩ 5.5}]
-- The heavier side goes down to the floor and lifts the lighter one by the same way.
#guard let s := last lift 500; near (s.part 1).z 0.25 && near (s.part 2).z 3.75
#guard calm lift 500 0.02
def shelf (low : Float) (friction : Float := 0) : Rig :=
  rig [loose (.box "shelf" ⟨2,0,3⟩ ⟨1,1,0.2⟩) 30,loose (.box "off center" ⟨2.35,0,3.3⟩ ⟨0.3,0.3,0.4⟩) 40] [{a := "shelf", link := .slide ⟨2,0,3⟩ ⟨0,0,1⟩ low 0 friction}]
-- A shelf on a rail goes down to its stop and does not turn under a load on one side. Friction above the weight holds it.
#guard let s := last (shelf (-1)) 300; near (s.part 1).z 2 && 0.999 < (s.bodies[1]!).frame.ez.z && near (s.part 2).z 2.3
#guard near ((last (shelf (-1) 900) 300).part 1).z 3
#guard calm (shelf (-1)) 300 0.03

/-! ## Hands -/

def ledge (h : Float) (jump : Bool := true) : Run := let (r,acts) := ({} : Room).ledge h jump; r.play r.ground acts
#guard (ledge 1.4 false).done && (ledge 2.2).done && !(ledge 2.2 false).done && !(ledge 2.7).done
-- The recorded input gives the same end.
#guard let r := (({} : Room).ledge 2).1; let x := ledge 2; r.replay r.ground x.script == x.state
/-- Hang on a bar with one or two hands and pull. -/
def bar (hands : Nat) (grip : Float := 1) (hold : Float := 1600) : Rig × State :=
  let r := {rig [{Solid.box "bar" ⟨0,0,1.9⟩ ⟨0.1,2,0.1⟩ with grip}] [] ⟨-0.1,0,0⟩ with puppet := {hold}}
  let up : Hand := {aim := some ⟨0.1,0,1⟩, grip := true}
  let down : Hand := {aim := some ⟨0,0,-1⟩, grip := true}
  let g := r.ground
  let s := (List.range 60).foldl (fun s _ => r.step g s {left := if hands = 2 then up else {}, right := up, face := some ⟨1,0,0⟩}) r.begin_
  (r,(List.range 100).foldl (fun s _ => r.step g s {left := if hands = 2 then down else {}, right := down, face := some ⟨1,0,0⟩}) s)
-- Two hands lift the body. One hand does not, because its force is smaller than the weight.
#guard ({} : Puppet).pull < 10*({} : Puppet).mass && 10*({} : Puppet).mass < 2*({} : Puppet).pull
#guard let (r,s) := bar 2; s.left.isSome && s.right.isSome && 0.4 < (r.feet s).z
#guard let (r,s) := bar 1; s.left.isNone && s.right.isSome && (r.feet s).z < 0.1
-- Hands do not hold a slippery bar, and a weak hold slips.
#guard let (_,s) := bar 2 0.2; s.left.isNone && s.right.isNone
#guard let (r,s) := bar 2 1 150; s.left.isNone && (r.feet s).z < 0.1
-- A hand without an aim holds nothing.
#guard ((last (rig [.box "wall" ⟨-4,0,1⟩ ⟨1,4,2⟩]) 100 {move := ⟨1,0,0⟩, left := {grip := true}, right := {aim := some ⟨1,0,0⟩, grip := true}}).left).isNone
#guard ((last (rig [.box "wall" ⟨-4,0,1⟩ ⟨1,4,2⟩]) 100 {move := ⟨1,0,0⟩, left := {grip := true}, right := {aim := some ⟨1,0,0⟩, grip := true}}).right).isSome

/-! ## Strength -/

def works (t : Rig × List Act) : Bool := (t.1.play t.1.ground t.2).done
def room : Room := {}
#guard works (room.crate 100) && !works (room.crate 200)
#guard works (room.load 40) && !works (room.load 90) && works (room.load 10 1) && !works (room.load 60 1)
#guard works (room.tower 100 0.7 2) && !works (room.tower 400 0.7 2)
#guard works (room.gap 2) && !works (room.gap 2.6) && works (room.gap 3 true) && !works (room.gap 3.6 true)
#guard most [1,1.5,2,3,3.5] room.ledge == some 2
-- An empty list and a first failure give no answer.
#guard most [] room.ledge == none && most [3,1] room.ledge == none
-- Large faults make the climb fail more often.
#guard (let (r,acts) := room.ledge 2.2; r.tally acts {} 4 == 4 && r.tally acts {aim := 0.4, stray := 60, late := 1} 40 < 30)

/-! ## Moving solids, plates and pens -/

def ferry : Rig := rig [{Solid.box "ferry" ⟨0,0,0.1⟩ ⟨2,2,0.2⟩ with drive := .path #[{},⟨4,0,0⟩] 8}] [] ⟨0,0,0.2⟩
#guard let s := last ferry 150; near (s.part 2).x (s.part 1).x 0.1 && 2 < (s.part 1).x
/-- A hand holds a lift that rises, so the body goes up with it. -/
def hoist : Rig := rig [{Solid.box "hoist" ⟨-0.5,0,1.7⟩ ⟨0.2,1,0.2⟩ with drive := .path #[{},⟨0,0,3⟩] 10}] [] ⟨-1,0,0⟩
#guard let s := last hoist 200 {right := {aim := some ⟨0.7,0,0.7⟩, grip := true}, face := some ⟨1,0,0⟩}; s.right.isSome && 0.8 < (hoist.feet s).z
def hatch (needs : Float) (weight : Float) : Rig :=
  {rig [.box "plate" ⟨2,0,0.05⟩ ⟨1,1,0.1⟩,{Solid.box "hatch" ⟨5,0,1⟩ ⟨0.2,2,2⟩ with pressed := ["plate"]},loose (.box "weight" ⟨2,0,0.41⟩ ⟨0.6,0.6,0.6⟩) weight] with plates := [("plate",needs)]}
#guard (hatch 300 40).issues == [] && (last (hatch 300 40) 50).open_ == [2] && (last (hatch 300 20) 50).open_ == []
-- An open door does not close into the body.
#guard let r := {hatch 300 40 with start := ⟨5,0,0⟩}
  let s := last r 50
  let light := {s with bodies := s.bodies.modify 3 fun b => {b with frame := {b.frame with at_ := ⟨9,9,1⟩}}}
  let g := r.ground
  ((List.range 50).foldl (fun s _ => r.step g s {}) light).open_ == [2]
def pit : Rig := {rig [] with level := {solids := #[.box "floor" ⟨-5,0,-0.5⟩ ⟨10,4,1⟩,{loose (.box "stone" ⟨-0.2,0,0.3⟩ ⟨0.6,0.6,0.6⟩) 20 with pen := some ⟨⟨-3,0,0⟩,⟨12,8,4⟩⟩}], gravity := 10, tick := 0.02, floor := -9}, start := ⟨-2,0,0⟩}
#guard let s := last pit 150 {move := ⟨1,0,0⟩}; s.returned.length == 1 && near (s.part 1).x (-0.2) 0.05

/-! ## Search -/

def climbed (h : Float) (s : State) : Bool := s.stands && h - 0.05 < (s.bodies[2]!).frame.at_.z - 0.93
def look (h : Float) (p : Probe) : Option (Array Effort) :=
  let r := (room.ledge h).1
  (r.explore p (climbed h) (some ⟨2,0,h+1⟩)).way? r (climbed h)
#guard (look 1.8 {rounds := 40}).isSome
-- One hand and a jump still reach 1.8 meters with some seeds, and this search finds no way to 2.2 meters. It can miss one.
#guard (look 1.8 {rounds := 60, hands := 1}).isSome && (look 2.2 {rounds := 60}).isSome && (look 2.2 {rounds := 60, hands := 1}).isNone
#guard (look 1.8 {rounds := 40, climb := false}).isNone && (look 3 {rounds := 40}).isNone
-- The same arguments give the same way.
#guard look 1.8 {rounds := 40} == look 1.8 {rounds := 40}
/-- Four walls around a small floor. Nobody climbs four meters of slippery wall, and everybody leaves a box with low walls. -/
def shaft (high grip : Float) : Rig := rig ([(-1.2,0,1,3.4),(1.2,0,1,3.4),(0,-1.2,1.4,1),(0,1.2,1.4,1)].map fun ((x,y,a,b) : Float × Float × Float × Float) =>
  {Solid.box s!"wall {x} {y}" ⟨x,y,high/2⟩ ⟨a,b,high⟩ with grip}) [] ⟨-5,0,0⟩
def inside (high grip : Float) (seed : Nat) : Traps := let r := shaft high grip
  r.traps {rounds := 10, seed} r.begin_ ⟨⟨0,0,high/2+0.6⟩,⟨1.4,1.4,high+1.2⟩⟩ (cell := 0.7) (tries := 3)
#guard [0,1,2].all fun k => !(inside 4 0 k).stuck.isEmpty
#guard [0,1,2].all fun k => let a := inside 0.4 1 k; !a.tested.isEmpty && a.stuck.isEmpty
-- A zone in which no body fits gives no tested place, so an empty list of stuck places means nothing there.
#guard let r := rig [.box "rock" ⟨2,0,1⟩ ⟨2,2,2⟩]; (r.traps {} r.begin_ ⟨⟨2,0,1⟩,⟨1,1,1⟩⟩).tested.isEmpty

/-- A room with a ball of 0.3 meters and one hole in the wall. -/
def cage (hole : Float) (pen : Option Zone := none) (door : Bool := false) : Rig := rig ([
  .box "north" ⟨0,2.5,1.5⟩ ⟨6,1,3⟩,.box "south" ⟨0,-2.5,1.5⟩ ⟨6,1,3⟩,.box "west" ⟨-2.5,0,1.5⟩ ⟨1,4,3⟩,.box "roof" ⟨0,0,3.5⟩ ⟨6,6,1⟩,.box "plate" ⟨0,0,0.02⟩ ⟨0.5,0.5,0.04⟩,
  .box "east low" ⟨2.5,-1-hole/4,1.5⟩ ⟨1,2-hole/2,3⟩,.box "east high" ⟨2.5,1+hole/4,1.5⟩ ⟨1,2-hole/2,3⟩,
  {loose {name := "ball", shape := .ball 0.3, at_ := ⟨0.03,0,0.35⟩} 20 with pen}] ++ if door then [{Solid.box "door" ⟨2.5,0,1.5⟩ ⟨1,hole,3⟩ with pressed := ["plate"]}] else [])
def home : List Zone := [⟨⟨0,0,1.5⟩,⟨5,5,4⟩⟩]
#guard (cage 0).leak "ball" home == .closed && (cage 0.3).leak "ball" home == .closed
#guard ((cage 0.7).leak "ball" home) matches .open_ _
-- A door that a plate moves does not keep the ball. A pen does.
#guard ((cage 0.7 none true).leak "ball" home) matches .open_ _
#guard (cage 0.7 (some ⟨⟨0,0,1.5⟩,⟨4.4,4.4,3⟩⟩)).leak "ball" home == .closed
-- A pen as large as the zones leaves no room for the distance of two grid places.
#guard ((cage 0.7 (some ⟨⟨0,0,1.5⟩,⟨5,5,4⟩⟩)).leak "ball" home) matches .open_ _
#guard (cage 0).leak "roof" home == .undecided && (cage 0).leak "nothing" home == .undecided && (cage 0).leak "ball" home (most := 10) == .undecided
#guard ((rig [loose {name := "ball", shape := .ball 0.3, at_ := ⟨0,0,0.35⟩} 20]).leak "ball" [⟨{},⟨90,90,3⟩⟩] (some 1) (cell := 0.25) (most := 1000)) == .undecided
def lost (pen : Option Zone) : List (String × Vec) :=
  let r := {pit with level := {pit.level with solids := pit.level.solids.modify 1 fun s => {s with pen}}}
  (r.explore {rounds := 12, watch := ["stone"]} (fun _ => false) (some ⟨0,0,1⟩)).lost r [("stone",[⟨⟨-5,0,0⟩,⟨10.6,8,4⟩⟩])]
#guard (lost none).map (·.1) == ["stone"] && lost (some ⟨⟨-5,0,0⟩,⟨10.4,8,2⟩⟩) == []

/-! ## Clumsy players -/

#guard let (r,acts) := room.ledge 2; r.persist r.ground acts {} 0 matches some (_,0)
#guard let (r,acts) := room.ledge 2.8; r.persist r.ground acts {} 0 3 == none && r.trouble acts {} 2 == [("hold the edge",2)]

/-! ## Wrong input -/

#guard (rig [bob] [{a := "bob", link := .rope ⟨3,0,4⟩ ⟨1,0,4⟩ 1.9}]).issues == [.strained 0]
#guard (rig [bob] [{a := "bob", link := .hinge ⟨3,0,4⟩ ⟨0,1,0⟩ 5 10}]).issues == [.strained 0]
#guard (rig [bob] [{a := "bob", link := .hinge ⟨3,0,4⟩ {} (-5) 10}]).issues == [.badJoint 0]
#guard (rig [bob] [{a := "bob", b := some "bob", link := .ball {}},{a := "bob", b := some "nobody", link := .ball {}},{a := "floor", link := .ball {}}]).issues ==
  [.badJoint 0,.badJoint 1,.badJoint 2]
#guard (rig [{bob with kind := .item}]).issues == [.unsupported "bob"]
#guard {rig [] with puppet := {reach := 0}}.issues == [.badPuppet] && {rig [] with parts := 0}.issues == [.badParts] && {rig [] with parts := 2}.issues == [.badParts]
#guard {rig [] with plates := [("floor",5)]}.issues == [.badPlate "floor"]
#guard {rig [] with level := {level [] with pools := [⟨{},⟨1,1,1⟩⟩]}}.issues == [.water] && {rig [] with level := {level [] with rise := 1}}.issues == [.water]
#guard {rig [] with start := ⟨0/0,0,0⟩}.issues == [.badStart]

end GamelibTest.BlockoutRig
