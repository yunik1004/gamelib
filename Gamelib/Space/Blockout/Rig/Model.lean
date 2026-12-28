import Gamelib.Core.Decimal
import Gamelib.Space.Blockout.Basic

/-! Add joints, ropes and a soft player body with two hands to a level of solid shapes.

`Blockout.step` moves one upright capsule. This module has its own solver. It uses the same solids, shapes and box contacts, but it
divides each tick into short steps and treats contacts, joints and muscles as rows of one system (a soft step solver). A joint is thus
as stiff as a contact, and a muscle has a greatest force. The two solvers give different numbers, so do not mix their results.

The body has a torso, one foot and two hands. The foot stands for both legs. A leg or an arm is a muscle between the torso and
the foot or the hand, with a greatest length. Elbows and knees do not touch anything. The balance is a limited torque from outside, as in
most games with such a body. A game engine has other physics. Compare the numbers there and test the feel with people. -/

namespace Gamelib.Blockout

/-- A connection in world coordinates at the start of the level.
* `ball` keeps one point of both solids together.
* `hinge` also keeps the axis. The solid `a` turns from `low` to `high` degrees relative to its start and to `b`. `friction` resists the turn
  with up to this torque, in newton meters. The friction of `slide` is a force in newtons.
* `slide` lets the solid `a` move only along the axis, from `low` to `high` meters relative to its start, without a turn. Use it for a lift or a gate.
* `rope` limits the distance of two points: `from_` on `a` and `to` on `b`.
* `pulley` runs from a point of `a` over two fixed points to a point of `b`. The two free parts together are at most `length` long. -/
inductive Link where
  | ball (at_ : Vec)
  | hinge (at_ axis : Vec) (low high : Float) (friction : Float := 0)
  | slide (at_ axis : Vec) (low high : Float) (friction : Float := 0)
  | rope (from_ to : Vec) (length : Float)
  | pulley (from_ over over' to : Vec) (length : Float)
  deriving Repr, BEq, Inhabited

/-- A link between the solid `a` and the solid `b`, or between `a` and the world. Linked solids still touch each other unless `through` is set. -/
structure Joint where
  a : String
  b : Option String := none
  link : Link
  through : Bool := true
  deriving Repr, BEq, Inhabited

/-- The size, the mass and the strength of the body. Lengths are meters, masses kilograms, forces newtons and torques newton meters. -/
structure Puppet where
  /-- The torso is a capsule. -/
  radius : Float := 0.2
  height : Float := 0.9
  torso : Float := 44
  /-- The foot is a ball under the hip. -/
  sole : Float := 0.17
  foot : Float := 10
  leg : Float := 0.55
  /-- Greatest force of the legs. -/
  legs : Float := 1600
  /-- Each hand is a ball. -/
  palm : Float := 0.08
  hand : Float := 3
  /-- The shoulders and the hips relative to the center of the torso. The body looks along its first axis, so its left side is the positive second axis. -/
  shoulder : Vec := ⟨0,0.2,0.25⟩
  hip : Float := -0.25
  /-- Greatest length of an arm from the shoulder to the center of the hand. -/
  reach : Float := 0.7
  /-- Greatest force of one arm that gets shorter or pushes. A body whose weight is above this force cannot lift itself with one hand. -/
  pull : Float := 500
  /-- Greatest force of one arm that gets longer under a load. The arm then gives way slowly. -/
  lock : Float := 750
  /-- Greatest force of one long arm to its side, for example to hold a load in front of the body. A bent arm is stronger, because the torque is the same. -/
  side : Float := 220
  /-- One hand loses its hold above this force. -/
  hold : Float := 1600
  /-- Greatest torque of the grips against a turn of a carried solid. -/
  wrist : Float := 30
  /-- Greatest torque that keeps the torso upright, on the ground and in the air. -/
  balance : Float := 500
  poise : Float := 40
  speed : Float := 3
  /-- Upward speed of a jump without a load. -/
  jump : Float := 3.2
  /-- Force of the player in the air, for example to swing. It comes from outside, as in most engines. -/
  air : Float := 90
  /-- Friction of the foot on the ground, and of the torso and of a foot at a wall. Hands and other solids use 0.6. The `grip` of the touched solid multiplies it. -/
  tread : Float := 1
  skin : Float := 0.15
  deriving Repr, BEq, Inhabited

def Puppet.mass (p : Puppet) : Float := p.torso + p.foot + 2*p.hand
/-- The height of the center of the torso above the ground when the body stands. -/
def Puppet.stand (p : Puppet) : Float := p.sole + p.leg - p.hip

/-- What one hand does. `aim` is the wanted place of the hand relative to its shoulder, in lengths of the arm and in world directions. Without it the
hand hangs down, holds nothing and touches nothing. With `grip` the hand takes the next solid that it touches and keeps it. -/
structure Hand where
  aim : Option Vec := none
  grip : Bool := false
  deriving Repr, BEq, Inhabited

/-- What the player does in one tick. `move` is a direction with a length up to one. `jump` jumps from the ground and lifts the foot in the
air. `face` turns the body. Without it the body turns to its movement. -/
structure Effort where
  move : Vec := {}
  jump : Bool := false
  left : Hand := {}
  right : Hand := {}
  face : Option Vec := none
  deriving Repr, BEq, Inhabited

/-- A level with joints and a body that starts at `start`, which is the lowest point of the foot. A plate in `plates` needs this force from above, in
newtons, before it counts for `Solid.pressed`. Without an entry any touch from above counts. Each tick has `parts` short steps. -/
structure Rig where
  level : Blockout
  start : Vec := {}
  joints : List Joint := []
  puppet : Puppet := {}
  plates : List (String × Float) := []
  parts : Nat := 5
  deriving Repr, BEq, Inhabited

deriving instance Inhabited for Scene

namespace Rig

/-- A hand that holds a solid, with the point in the axes of the solid. -/
structure Grasp where
  solid : Nat
  at_ : Vec
  /-- Seconds of overload. -/
  strain : Float := 0
  deriving Repr, BEq, Inhabited

/-- All moving data. The entries after the solids are the torso, the foot, the left hand and the right hand. -/
structure State where
  steps : Nat := 0
  bodies : Array Body
  left : Option Grasp := none
  right : Option Grasp := none
  /-- The foot or the torso rests on ground that is not steep. -/
  grounded : Bool := false
  /-- The foot rests on such ground. -/
  stands : Bool := false
  facing : Vec := ⟨1,0,0⟩
  /-- Ticks until the next jump. -/
  rest : Nat := 0
  /-- Doors with `Solid.pressed` that are away. -/
  open_ : List Nat := []
  /-- Solids that left their `pen` or their time and returned to the start, with the tick. -/
  returned : List (Nat × Nat) := []
  /-- The impulses of the last short step, by contact and joint. -/
  memory : Array (Nat × Float × Vec) := #[]
  deriving Repr, BEq, Inhabited

inductive Issue where
  | level (issue : Blockout.Issue)
  | badPuppet
  | badStart
  | badParts
  /-- The joint names no solid, twice the same solid or no solid that reacts to forces. -/
  | badJoint (position : Nat)
  /-- A rope or a pulley is longer at the start than its length, or a hinge does not start inside its limits. -/
  | strained (position : Nat)
  /-- The solver does not support this part of the solid: an item, a launch, a throw, a breaking solid or land. -/
  | unsupported (name : String)
  | badPlate (name : String)
  /-- The level has pools or a floor that rises. The body does not swim. -/
  | water
  deriving Repr, BEq

/-- Everything about the level that does not change. Compute it once with `Rig.ground`. -/
structure Ground where
  scenes : Array Scene
  /-- Inverse masses and inverse inertia in the axes of each body. -/
  ease : Array (Float × Vec)
  /-- The axis of a `Drive.hinge` in the world. -/
  axles : Array (Option (Vec × Float × Float))
  /-- Solids that react, and solids that follow their own movement. -/
  free : Array Nat
  guided : Array Nat
  /-- Pairs of solids that do not touch. -/
  apart : List (Nat × Nat)
  doors : List (Nat × List Nat)
  joints : Array (Nat × Nat × Joint)
  deriving Inhabited

variable (r : Rig)

def issues : List Issue :=
  let g := r.level
  let p := r.puppet
  let pos (x : Float) := 0 < x && x.isFinite
  let real (v : Vec) := (v.x+v.y+v.z).isFinite
  let solid (n : String) := g.solids.find? (·.name == n)
  (g.issues.map .level) ++
  (if [p.radius,p.torso,p.sole,p.foot,p.leg,p.legs,p.palm,p.hand,p.reach,p.pull,p.lock,p.side,p.hold,p.speed].all pos && 2*p.radius ≤ p.height &&
      p.height.isFinite && p.pull ≤ p.lock && real p.shoulder && [p.hip,p.wrist,p.balance,p.poise,p.jump,p.air,p.tread,p.skin].all (·.isFinite) &&
      [p.wrist,p.balance,p.poise,p.jump,p.air,p.tread,p.skin].all (0 ≤ ·) then [] else [.badPuppet]) ++
  (if real r.start then [] else [.badStart]) ++
  (if g.pools.isEmpty && g.rise == 0 then [] else [.water]) ++
  (if 0 < r.parts && g.tick/r.parts.real ≤ 0.0051 then [] else [.badParts]) ++
  (r.joints.zipIdx.filterMap fun (j,i) =>
    let a := solid j.a
    let b := j.b.map solid
    if a.isNone || b == some none || j.b == some j.a || !((a.toList ++ (b.bind id).toList).any (·.reacts)) then some (.badJoint i) else
    let number := match j.link with
      | .ball p => real p
      | .hinge p a l h f => real p && real a && 1e-6 < a.length && l.isFinite && h.isFinite && f.isFinite && 0 ≤ f && -180 < l && h < 180 && l ≤ h
      | .slide p a l h f => real p && real a && 1e-6 < a.length && l.isFinite && h.isFinite && f.isFinite && 0 ≤ f && l ≤ h
      | .rope p q l => real p && real q && pos l
      | .pulley p o o' q l => real p && real o && real o' && real q && pos l && j.b.isSome
    if !number then some (.badJoint i) else match j.link with
      | .ball _ => none
      | .hinge _ _ l h _ | .slide _ _ l h _ => if l ≤ 0 && 0 ≤ h then none else some (.strained i)
      | .rope p q l => if (p-q).length ≤ l + 1e-6 then none else some (.strained i)
      | .pulley p o o' q l => if (p-o).length + (q-o').length ≤ l + 1e-6 then none else some (.strained i)) ++
  (g.solids.toList.filterMap fun s =>
    if s.kind != .block || s.launch != 0 || s.hurts || s.breaks.isSome || s.toss.isSome || s.gone.isSome || !s.needs.isEmpty ||
      (s.shape matches .hills ..) then some (.unsupported s.name) else none) ++
  r.plates.filterMap fun (n,f) => if (solid n).isSome && 0 ≤ f && f.isFinite && g.solids.any (·.pressed.contains n) then none else some (.badPlate n)

/-- The places of the four parts of the body. -/
def torso : Nat := r.level.solids.size
def foot : Nat := r.torso + 1
def leftHand : Nat := r.torso + 2
def rightHand : Nat := r.torso + 3

def ground : Ground :=
  let g := r.level
  let p := r.puppet
  let index (n : String) := (g.index? n).getD 0
  let none_ := g.solids.size + 4
  let inertia (m : Float) (s : Shape) : Float × Vec := let i := s.inertia; (1/m,⟨1/(m*i.x),1/(m*i.y),1/(m*i.z)⟩)
  let part (name : String) (shape : Shape) : Scene := ⟨{name, shape, at_ := {}},{},{},shape.reach,none_,true⟩
  { scenes := Scene.fixed g ++ #[part "torso" (.capsule p.radius p.height),part "foot" (.ball p.sole),part "left hand" (.ball p.palm),part "right hand" (.ball p.palm)]
    ease := (g.solids.map fun s => match s.drive with
      | .free m .. => inertia m s.shape
      | .hinge m axis .. => (0,⟨1/s.resistance m axis.unit,0,0⟩)
      | _ => (0,{})) ++ #[inertia p.torso (.capsule p.radius p.height),(1/p.foot,{}),(1/p.hand,{}),(1/p.hand,{}),(0,{})]
    axles := g.solids.map fun s => match s.drive with | .hinge _ a l k => some (a.unit,l,k) | _ => none
    free := (g.solids.zipIdx.filterMap fun (s,i) => if s.reacts then some i else none)
    guided := g.solids.zipIdx.filterMap fun (s,i) => if s.drive matches .still || s.reacts then none else some i
    apart := r.joints.filterMap fun j => if !j.through then none else j.b.map fun b => (index j.a,index b)
    doors := g.solids.zipIdx.toList.filterMap fun (s,i) => if s.pressed.isEmpty then none else some (i,s.pressed.map index)
    joints := r.joints.toArray.map fun j => (index j.a,(j.b.map index).getD none_,j) }

/-- The body stands at `start`. The last entry of `bodies` is the world. -/
def begin_ : State :=
  let p := r.puppet
  let c := r.start + ⟨0,0,p.stand⟩
  let part (at_ : Vec) : Body := {frame := {at_}}
  let hand (y : Float) := part (c + ⟨0,-y*p.shoulder.y,p.shoulder.z - 0.6*p.reach⟩)
  {bodies := (r.level.solids.map fun s => {frame := s.pose 0,velocity := match s.drive with | .free _ _ _ v => v | _ => {}}) ++
    #[part c,part (r.start + ⟨0,0,p.sole⟩),hand (-1),hand 1,part {}]}

def State.part (s : State) (i : Nat) : Vec := (s.bodies.getD i default).frame.at_
/-- The lowest point of the foot. -/
def feet (s : State) : Vec := s.part r.foot - ⟨0,0,r.puppet.sole⟩
def time (s : State) : Float := s.steps.real*r.level.tick
/-- The place of a solid now. -/
def place (s : State) (name : String) : Vec := ((r.level.index? name).map s.part).getD {}
/-- The place of a shoulder: -1 for the left one, 1 for the right one and 0 for the middle. -/
def shoulder (s : State) (side : Float) : Vec :=
  let b := s.bodies.getD r.torso default
  let k := r.puppet.shoulder
  b.frame.toWorld ⟨k.x,-side*k.y,k.z⟩

end Rig
end Gamelib.Blockout
