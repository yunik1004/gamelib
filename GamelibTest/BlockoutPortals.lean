import Gamelib.Space.Blockout.Limits

/-! Portals that keep the speed, doors with plates and slow fading in the air. -/
namespace GamelibTest.BlockoutPortals
open Gamelib Blockout
open Solid (box portal)

private def ground : Solid := box "ground" ⟨0,0,-0.5⟩ ⟨60,20,1⟩
private def level (s : List Solid) (runner : Runner := {}) : Blockout := {solids := (ground :: s).toArray, runner, floor := -30}
private def near (a b : Float) (e : Float := 0.05) : Bool := (a-b).abs < e
/-- All states of a player who gives one input. -/
private def states (g : Blockout) (p : Player) (steps : Nat) (input : Nat → Input := fun _ => {}) : Array (World × Player) := Id.run do
  let mut w := g.begin_
  let mut p := p
  let mut out := #[]
  for beat in g.beats steps, i in List.range steps do
    (w,p) := g.step beat w p (input i)
    out := out.push (w,p)
  return out
private def last (g : Blockout) (p : Player) (steps : Nat) (input : Nat → Input := fun _ => {}) : World × Player :=
  (states g p steps input).back?.getD default
private def origin : Player := {at_ := {}}
private def right : Nat → Input := fun _ => {move := ⟨1,0,0⟩}

/-! ## Portals -/

-- The third axis of a portal points out of the opening, whatever the direction is.
#guard [(⟨1,0,0⟩ : Vec),⟨-1,0,0⟩,⟨0,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩,⟨0,0,-1⟩,⟨1,2,0.5⟩].all fun n =>
  ((portal "a" "b" {} n).start.ez - n.unit).length < 1e-6
-- The second axis of a portal in a wall points up.
#guard [(⟨1,0,0⟩ : Vec),⟨0,-1,0⟩].all fun n => ((portal "a" "b" {} n).start.ey - Vec.up).length < 1e-6

/-- A wall with a portal on the right, and an exit with a direction. -/
private def pair (at_ out : Vec) (exit : String := "out") : List Solid :=
  [box "wall" ⟨5.5,0,2⟩ ⟨1,6,4⟩,portal "in" exit ⟨4.95,0,1⟩ ⟨-1,0,0⟩,portal "out" "in" at_ out]
-- A walk into the wall goes on in the direction of the exit at the same speed.
#guard (states (level (pair ⟨-20,5,1⟩ ⟨0,1,0⟩)) origin 60 right).any fun (_,p) => near p.at_.x (-20) 0.5 && 5.5 < p.at_.y && p.at_.z < 0.1 && p.ground.isSome
#guard (states (level (pair ⟨-20,5,1⟩ ⟨0,1,0⟩)) origin 60 right).any fun (_,p) => near p.velocity.y 6 0.3 && p.at_.y < 6.5 && 5 < p.at_.y
-- An exit on the same side of the level that points back returns the player with the opposite speed.
#guard (states (level (pair ⟨4.95,3,1⟩ ⟨-1,0,0⟩)) origin 60 right).any fun (_,p) => p.velocity.x < -5.5 && near p.at_.y 3 0.1
-- Without the exit the player stays at the wall. A walk past the edge of the opening meets the wall too.
#guard near (last (level [box "wall" ⟨5.5,0,2⟩ ⟨1,6,4⟩]) origin 60 right).2.at_.x 4.65
#guard near (last (level (pair ⟨-20,5,1⟩ ⟨0,1,0⟩)) {at_ := ⟨0,0.8,0⟩} 60 right).2.at_.x 4.65
-- A player who comes from behind passes the opening.
#guard 8 < (last (level [portal "in" "out" ⟨4,0,1⟩ ⟨1,0,0⟩,portal "out" "in" ⟨-20,5,1⟩ ⟨0,1,0⟩]) origin 60 right).2.at_.x

/-- A shaft: a portal in the floor of a pit and one in a wall. -/
private def fling (height : Float) (runner : Runner := {drag := some 0}) : Array (World × Player) :=
  states {(level [portal "in" "out" ⟨0,0,0.05⟩ ⟨0,0,1⟩,portal "out" "in" ⟨-20,5,9⟩ ⟨1,0,0⟩] runner) with gravity := 18} {at_ := ⟨0,0,height⟩} 200
-- The fall turns into speed along the ground: v² = 2·g·h. The exit keeps this size.
#guard [4,8,12].all fun h => (fling h).any fun (_,p) => near p.velocity.x (2*18*h).sqrt 0.6 && near p.at_.y 5 0.01
-- A deeper fall gives a longer flight. Without drag the length follows the speed and the time of the fall from the exit.
private def landing (h : Float) (runner : Runner := {drag := some 0}) : Float :=
  (((fling h runner).find? fun (_,p) => 4 < p.at_.y && p.ground.isSome).map (·.2.at_.x + 20)).getD 0
#guard landing 4 < landing 8 && landing 8 < landing 12
#guard near (landing 8) ((2*18*8 : Float).sqrt * (2*8.2/18 : Float).sqrt) 1.2
-- The normal player of the engine loses the extra speed in the air.
#guard landing 12 {} + 4 < landing 12

/-- Two portals in the floor and the ceiling give an endless fall that gets faster. -/
private def endless : Array (World × Player) :=
  states (level [box "ceiling" ⟨0,0,6.5⟩ ⟨6,6,1⟩,portal "low" "high" ⟨0,0,0.05⟩ ⟨0,0,1⟩,portal "high" "low" ⟨0,0,5.95⟩ ⟨0,0,-1⟩]) {at_ := ⟨0,0,3⟩} 160
#guard endless.all fun (_,p) => -0.2 < p.at_.z && p.at_.z < 6
#guard (endless.back?.any fun (_,p) => p.velocity.z < -40)

/-- A crate falls into a portal and leaves the wall. -/
private def crate (at_ : Vec) (toss : Option Float := none) : Solid :=
  {box "crate" at_ ⟨0.6,0.6,0.6⟩ with drive := .free 20 1000, toss}
private def body (g : Blockout) (steps : Nat) : Body := (((g.beats steps).back?.bind fun b => (g.index? "crate").bind fun i => (b.calm.bodies[i]?).join)).getD {frame := {}}
private def chute : Blockout := level [crate ⟨0,0,6⟩,portal "in" "out" ⟨0,0,0.05⟩ ⟨0,0,1⟩,portal "out" "in" ⟨-20,5,4⟩ ⟨1,0,0⟩]
#guard let b := body chute 45; near b.velocity.x (2*18*5.6 : Float).sqrt 1 && near b.frame.at_.y 5 0.05
-- The crate keeps its size: its axes stay at right angles.
#guard let f := (body chute 45).frame; near (f.ex.dot f.ey) 0 1e-6 && near (f.ex.cross f.ey |>.dot f.ez) 1 1e-6

/-! ## Doors with plates -/

private def door : Solid := {box "door" ⟨8,0,1.5⟩ ⟨0.4,20,3⟩ with pressed := ["plate"]}
private def plate : Solid := box "plate" ⟨3,0,0.05⟩ ⟨1.2,1.2,0.1⟩
private def isOpen (g : Blockout) (w : World) : Bool := (g.index? "door").any w.open_.contains
private def gated (more : List Solid := []) : Blockout := level ([door,plate] ++ more)
-- The door is away while the player stands on the plate, and it comes back when the player has left.
#guard isOpen (gated) (last (gated) {at_ := ⟨3,0,0.1⟩} 20).1
#guard let r := last (gated) {at_ := ⟨3,0,0.1⟩} 80 right; !isOpen (gated) r.1 && near r.2.at_.x 7.45
-- A crate on the plate keeps the door open, and the player walks through.
private def weight : Blockout := gated [crate ⟨3,0,0.5⟩]
#guard 12 < (last weight {at_ := ⟨0,3,0⟩} 100 right).2.at_.x
-- A crate next to the plate does not press it.
#guard near (last (gated [crate ⟨3,3,0.5⟩]) {at_ := ⟨0,5,0⟩} 100 right).2.at_.x 7.45
-- Two plates need two weights.
private def both (more : List Solid) : Blockout := level ([{door with pressed := ["plate","other"]},plate,box "other" ⟨3,4,0.05⟩ ⟨1.2,1.2,0.1⟩] ++ more)
#guard !isOpen (both []) (last (both []) {at_ := ⟨3,4,0.1⟩} 20).1
#guard let g := both [crate ⟨3,0,0.5⟩]; isOpen g (last g {at_ := ⟨3,4,0.1⟩} 20).1
-- A door does not shut on a player. This plate reaches the door, so the player leaves it inside the doorway.
private def tight : Blockout := level [door,box "plate" ⟨7.2,0,0.05⟩ ⟨1.2,1.2,0.1⟩]
private def stay : Array (World × Player) := states tight {at_ := ⟨7,0,0.1⟩} 200 fun i => if i < 8 then {move := ⟨1,0,0⟩} else {}
#guard (stay.back?.any fun (w,p) => 7.85 < p.at_.x && p.at_.x < 8.5 && isOpen tight w)
-- A crate that leans on a door falls when the door opens.
private def shelf : Blockout := level [{box "door" ⟨12,0,2⟩ ⟨2,2,0.3⟩ with pressed := ["plate"]},plate,crate ⟨12,0,2.45⟩]
#guard let r := last shelf {at_ := ⟨3,0,0.1⟩} 60; (shelf.index? "crate").any fun i => (r.1.bodies[i]?).join.any fun b => b.frame.at_.z < 0.4
#guard let r := last shelf origin 60; (shelf.index? "crate").any fun i => (r.1.bodies[i]?).join.any fun b => 2.3 < b.frame.at_.z

/-! ## Drag -/

/-- The speed of a player who was launched along the ground, after one second in the air. -/
private def flown (runner : Runner) (move : Vec) : Vec := (last {(level [] runner) with gravity := 1} {at_ := ⟨-20,0,9⟩,velocity := ⟨14,0,0⟩} 40 fun _ => {move}).2.velocity
#guard near (flown {} {}).x 6 0.1 && near (flown {drag := some 0} {}).x 14 && near (flown {drag := some 2} {}).x 12 0.1
-- An input ahead does not brake, an input against the speed does, and an input to the side turns the speed.
#guard near (flown {drag := some 0} ⟨1,0,0⟩).x 14 0.1 && (flown {drag := some 0} ⟨-1,0,0⟩).x < 0
#guard let v := flown {drag := some 0} ⟨0,1,0⟩; 5 < v.y && near v.flat.length 14 0.3

/-! ## Marks at the floor -/

-- A search reaches the finish through a portal in the floor only if the mark counts at the floor and not from the tower.
private def drop (high : Option Float) : Trail := {
  level := {solids := #[box "tower" ⟨0,0,5⟩ ⟨4,6,10⟩,box "yard" ⟨5,0,-0.5⟩ ⟨6,6,1⟩,box "wall" ⟨9,0,2⟩ ⟨2,12,14⟩,box "far" ⟨26,0,-0.5⟩ ⟨8,6,1⟩,
      portal "in" "out" ⟨4,0,0.05⟩ ⟨0,0,1⟩ 3 3,portal "out" "in" ⟨10.05,0,6⟩ ⟨1,0,0⟩], runner := {drag := some 1}}
  start := ⟨-1,0,10⟩, marks := [⟨4,0,0⟩], near := 1, high, finish := ⟨⟨26,0,1⟩,⟨8,6,2⟩⟩}
private def found (t : Trail) : Bool := (t.run? {angles := [0,-35,35,180]}).script?.any (t.confirms ·)
#guard found (drop (some 1)) && !found (drop none)

/-! ## Rejected levels -/

#guard (level [portal "in" "no" {} ⟨1,0,0⟩]).issues == [.badPortal "in"] && (level [portal "in" "ground" {} ⟨1,0,0⟩]).issues == [.badPortal "in"]
#guard (level [{portal "in" "in" {} ⟨1,0,0⟩ with drive := .spin ⟨0,0,1⟩ 10}]).issues == [.badPortal "in"]
#guard (level (pair ⟨-20,5,1⟩ ⟨0,1,0⟩)).issues == [] && weight.issues == []
#guard (level [door]).issues == [.badNeed "door"] && (level [] {drag := some (-1)}).issues == [.badRunner]
#guard (level [{crate {} with pressed := ["ground"]}]).issues == [.badDrive "crate"]

-- The limits refuse portals and a player whose speed never fades. A door with a plate is never a wall, unless it is shut.
private def way (g : Blockout) : Trail := {level := g, start := {}, finish := ⟨⟨12,0,1⟩,⟨2,2,2⟩⟩}
private def region : Region := {low := ⟨-12,0,-3⟩, high := ⟨20,0,9⟩}
private def refused (g : Blockout) : Option Unbounded := match (way g).limits region with | .error e => some e | .ok _ => none
#guard refused (level (pair ⟨-9,0,1⟩ ⟨1,0,0⟩)) == some (.solid "in") && refused (level [] {drag := some 0}) == some .runner
private def tall : Blockout := level [{door with shape := .box ⟨2,20,30⟩},plate,box "end" ⟨-9,0,1.5⟩ ⟨2,20,30⟩]
#guard ((way tall).bars region matches .open_ _) && ((way tall).shut ["door"]).bars region == .proved
end GamelibTest.BlockoutPortals
