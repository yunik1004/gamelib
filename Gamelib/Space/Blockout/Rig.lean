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

def reacts (s : Solid) : Bool := s.drive matches .hinge .. || s.drive matches .free ..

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
  (if 0 < r.parts && g.tick/r.parts.toFloat ≤ 0.0051 then [] else [.badParts]) ++
  (r.joints.zipIdx.filterMap fun (j,i) =>
    let a := solid j.a
    let b := j.b.map solid
    if a.isNone || b == some none || j.b == some j.a || !((a.toList ++ (b.bind id).toList).any reacts) then some (.badJoint i) else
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
      | .hinge m axis .. =>
        let i := s.shape.inertia
        let k := s.start.toLocal (s.at_ + axis.unit)
        (0,⟨1/(m*(i.x*k.x*k.x + i.y*k.y*k.y + i.z*k.z*k.z)),0,0⟩)
      | _ => (0,{})) ++ #[inertia p.torso (.capsule p.radius p.height),(1/p.foot,{}),(1/p.hand,{}),(1/p.hand,{}),(0,{})]
    axles := g.solids.map fun s => match s.drive with | .hinge _ a l k => some (a.unit,l,k) | _ => none
    free := (g.solids.zipIdx.filterMap fun (s,i) => if reacts s then some i else none)
    guided := g.solids.zipIdx.filterMap fun (s,i) => if s.drive matches .still || reacts s then none else some i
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
def time (s : State) : Float := s.steps.toFloat*r.level.tick
/-- The place of a solid now. -/
def place (s : State) (name : String) : Vec := ((r.level.index? name).map s.part).getD {}
/-- The place of a shoulder: -1 for the left one, 1 for the right one and 0 for the middle. -/
def shoulder (s : State) (side : Float) : Vec :=
  let b := s.bodies.getD r.torso default
  let k := r.puppet.shoulder
  b.frame.toWorld ⟨k.x,-side*k.y,k.z⟩

/-! ## Rows of the solver -/

/-- One row acts on two bodies along `l` and around `ta` and `tb`. The pairs hold the change of speed for one unit of impulse. -/
private structure Row where
  key : Nat
  a : Nat
  b : Nat
  la : Vec
  ta : Vec
  lb : Vec
  tb : Vec
  /-- The answer of the bodies to one unit of impulse. -/
  ma : Float
  ia : Vec
  mb : Float
  ib : Vec
  mass : Float
  /-- The wanted speed along the row, and the share of mass and impulse of a soft row. -/
  bias : Float
  firm : Float
  give : Float
  low : Float
  high : Float
  /-- A joint loses its bias in the second pass. A muscle keeps it. -/
  spring : Bool
  /-- With a positive number this row and the two rows before it have at most this impulse together. -/
  ball : Float := 0
  deriving Inhabited

private structure Touch where
  key : Nat
  a : Nat
  b : Nat
  /-- The contact point in the axes of both bodies, the direction to `a`, the gap and the friction. -/
  pa : Vec
  pb : Vec
  n : Vec
  gap : Float
  rub : Float
  /-- The wanted speed of `a` along the surface. -/
  belt : Vec
  deriving Inhabited

@[inline] private def spun (e : Float × Vec) (f : Frame) (axle : Option (Vec × Float × Float)) (v : Vec) : Vec :=
  match axle with
  | some (a,_) => a.scale (a.dot v * e.2.x)
  | none => if e.2.x == 0 then {} else
    f.ex.scale (v.dot f.ex*e.2.x) + f.ey.scale (v.dot f.ey*e.2.y) + f.ez.scale (v.dot f.ez*e.2.z)

/-- The stiffness of a soft row: the share of the error per second, of the mass and of the impulse. -/
private def soft (hertz damping h : Float) : Float × Float × Float :=
  let w := 6.283185307179586*hertz
  let a := 2*damping + h*w
  let b := h*w*a
  (w/a,b/(1+b),1/(1+b))

private structure Speeds where
  data : FloatArray

@[inline] private def Speeds.linear (s : Speeds) (i : Nat) : Vec := ⟨s.data.get! (6*i),s.data.get! (6*i+1),s.data.get! (6*i+2)⟩
@[inline] private def Speeds.turn (s : Speeds) (i : Nat) : Vec := ⟨s.data.get! (6*i+3),s.data.get! (6*i+4),s.data.get! (6*i+5)⟩
@[inline] private def Speeds.set (s : Speeds) (i : Nat) (v w : Vec) : Speeds :=
  ⟨((((((s.data.set! (6*i) v.x).set! (6*i+1) v.y).set! (6*i+2) v.z).set! (6*i+3) w.x).set! (6*i+4) w.y).set! (6*i+5) w.z)⟩
@[inline] private def Speeds.add (s : Speeds) (i : Nat) (v : Vec) (k : Float) (w : Vec) (q : Float) : Speeds :=
  let d := s.data
  let d := d.set! (6*i) (d.get! (6*i) + v.x*k)
  let d := d.set! (6*i+1) (d.get! (6*i+1) + v.y*k)
  let d := d.set! (6*i+2) (d.get! (6*i+2) + v.z*k)
  let d := d.set! (6*i+3) (d.get! (6*i+3) + w.x*q)
  let d := d.set! (6*i+4) (d.get! (6*i+4) + w.y*q)
  ⟨d.set! (6*i+5) (d.get! (6*i+5) + w.z*q)⟩

private def Speeds.push (s : Speeds) (r : Row) (j : Float) : Speeds :=
  let s := if r.ma == 0 && r.ia.x == 0 && r.ia.y == 0 && r.ia.z == 0 then s else s.add r.a r.la (r.ma*j) r.ia j
  if r.mb == 0 && r.ib.x == 0 && r.ib.y == 0 && r.ib.z == 0 then s else s.add r.b r.lb (r.mb*j) r.ib j

private def Speeds.along (s : Speeds) (r : Row) : Float :=
  (s.linear r.a).dot r.la + (s.turn r.a).dot r.ta + (s.linear r.b).dot r.lb + (s.turn r.b).dot r.tb

/-- One pass over a row. The answer holds the new speeds and the new total impulse. -/
private def Speeds.solve (s : Speeds) (r : Row) (total : Float) (relax : Bool) : Speeds × Float :=
  let v := s.along r
  let calm := relax && !r.spring
  let j := if calm then -r.mass*v else -r.mass*r.firm*(v + r.bias) - r.give*total
  let next := max r.low (min r.high (total + j))
  (s.push r (next-total),next)

/-- Contacts of the balls of a part of the body with the solids. A gap up to `margin` counts, so a fast body does not pass a thin solid. -/
private def balls (scenes : Array (Scene × Nat)) (f : Frame) (balls : List (Vec × Float)) (margin : Float) :
    Array (Nat × Nat × Vec × Vec × Float) := Id.run do
  let mut out := #[]
  for ((q,rad),k) in balls.zipIdx do
    let p := f.toWorld q
    let found := scenes.filterMap fun (c,i) => (c.touch c.now p (rad+margin)).map fun (depth,n) => (i,k,p - n.scale rad,n,margin-depth)
    -- The hidden edge between two level tiles is no obstacle: it does not lie above the surface of a closer contact.
    out := out ++ found.filter fun (i,_,at_,n,gap) =>
      let edge := at_ - n.scale gap
      !found.any fun (j,_,at',n',gap') => j != i && n.dot n' < 0.9999 && gap' ≤ gap + 0.001 && 0.3 < n.dot n' && ((edge - (at' - n'.scale gap')).dot n').abs < 0.003
  return out

/-- Advance the level and the body by one tick. The result depends only on its arguments. -/
def step (g : Ground) (s : State) (e : Effort) : State := Id.run do
  let p := r.puppet
  let level := r.level
  let dt := level.tick
  let h := dt/r.parts.toFloat
  let t := r.time s
  let torso := r.torso
  let foot := r.foot
  let world := torso + 4
  let hands := #[(r.leftHand,(-1 : Float),e.left,s.left),(r.rightHand,1,e.right,s.right)]
  let mut bodies := s.bodies
  -- Solids with their own movement get the speed that leads to their next place.
  for i in g.guided do
    let solid := level.solids[i]!
    let a := solid.pose t
    let b := solid.pose (t+dt)
    let w := (a.ex.cross b.ex + a.ey.cross b.ey + a.ez.cross b.ez).scale (0.5/dt)
    bodies := bodies.set! i {frame := a,velocity := (b.at_-a.at_).scale (1/dt),spin := w}
  let bodyAt (l : Array Body) (i : Nat) : Body := l.getD i default
  let parts := #[torso,foot,r.leftHand,r.rightHand]
  let live := g.free ++ parts
  let away (i : Nat) := s.open_.contains i
  -- Find the contacts once per tick.
  let mut touches : Array Touch := #[]
  let scenes := g.scenes.mapIdx fun i c => {c with now := (bodyAt bodies i).frame,next := (bodyAt bodies i).frame,index := i}
  let close (c : Scene) (margin : Float) (o : Scene) : Bool :=
    let d := c.now.at_ - o.now.at_
    let far := c.reach + o.reach + margin
    d.dot d ≤ far*far && !away o.index
  let touch (a b : Nat) (k : Nat) (at_ n : Vec) (gap rub : Float) (belt : Vec) : Touch :=
    ⟨((a*512+b)*256+k)*4+3,a,b,(bodyAt bodies a).frame.toLocal at_,(bodyAt bodies b).frame.toLocal at_,n,gap,rub,belt⟩
  let grip (i : Nat) : Float := (level.solids[i]?.map (·.grip)).getD 1
  let belt (i : Nat) : Vec := (level.solids[i]?.map (·.belt)).getD {}
  for i in g.free do
    let c := scenes[i]!
    if away i then continue
    for o in scenes[:torso] do
      if o.index != i && !(o.index < i && reacts o.solid) && close c 0.02 o && !g.apart.any (fun (a,b) => a == i && b == o.index || a == o.index && b == i) &&
          !(level.solids[i]!.drive matches .hinge .. && !(o.solid.drive matches .free ..)) then
        let mut k := 0
        for (at_,n,depth) in c.meet c.now o o.now ((bodyAt bodies i).velocity - (bodyAt bodies o.index).velocity) do
          touches := touches.push (touch i o.index k at_ n (-depth) (0.6*min (grip i) (grip o.index)) (belt o.index))
          k := k+1
  let near := scenes[:torso].toArray.map fun c => (c,c.index)
  let mut grounded := false
  let mut stands := false
  let mut under := world
  let wish := let m := e.move.flat; (if 1 < m.length then m.unit else m).scale p.speed
  let mut held : Array (Option Grasp) := #[s.left,s.right]
  for i in parts do
    -- A hand without a task touches nothing, so a limp arm does not hook under an edge.
    if i == r.leftHand && e.left.aim.isNone || i == r.rightHand && e.right.aim.isNone then continue
    let c := scenes[i]!
    let quick := (bodyAt bodies i).velocity.length*dt
    let margin := 0.02 + quick
    let mine := (if i == r.leftHand then s.left else if i == r.rightHand then s.right else none).map (·.solid)
    let l := near.filter fun (o,j) => close c margin o && mine != some j
    for (j,k,at_,n,gap) in balls l c.now c.solid.shape.probes margin do
      let walk := (i == foot || i == torso) && 0.6 < n.z
      if walk && gap < 0.03 then
        grounded := true
        if i == foot then
          stands := true
          under := j
      let rub := if walk then p.tread*grip j*(if i == foot then 1 else 0.6) else if i == torso || i == foot then p.skin*grip j else 0.6*grip j
      -- A body that lies on its torso crawls at half speed.
      let along := if walk then (wish - n.scale (wish.dot n)).scale (if i == foot then 1 else 0.5) else {}
      touches := touches.push (touch i j k at_ n gap rub (belt j + along))
      -- A hand that touches a solid with enough grip takes it.
      if i == r.leftHand || i == r.rightHand then
        let side := if i == r.leftHand then 0 else 1
        let hand := if side = 0 then e.left else e.right
        if hand.grip && held[side]!.isNone && gap < 0.03 && 0.3 ≤ grip j then
          held := held.set! side (some {solid := j,at_ := (bodyAt bodies j).frame.toLocal c.now.at_})
  for (side,hand) in [(0,e.left),(1,e.right)] do
    if !hand.grip || hand.aim.isNone || held[side]!.any (fun k => away k.solid) then held := held.set! side none
  touches := touches.filter fun c => !((c.a == r.leftHand && held[0]!.any (·.solid == c.b)) || (c.a == r.rightHand && held[1]!.any (·.solid == c.b)))
  -- Turn to the movement or to the wanted side.
  let facing := match e.face with
    | some f => if 1e-6 < f.flat.length then f.flat.unit else s.facing
    | none => if 0.1 < wish.length then wish.unit else s.facing
  -- A jump gives one impulse and pushes the ground back.
  let mut rest := s.rest - 1
  if e.jump && stands && s.rest = 0 && 0 < p.jump then
    let up := max 0 (p.jump - max 0 ((bodyAt bodies torso).velocity.z - (bodyAt bodies under).velocity.z))
    for i in parts do
      let b := bodyAt bodies i
      bodies := bodies.set! i {b with velocity := b.velocity + ⟨0,0,up⟩}
    let (m,_) := g.ease.getD under (0,{})
    if 0 < m || (g.axles.getD under none).isSome then
      let b := bodyAt bodies under
      let j : Vec := ⟨0,0,-up*p.mass⟩
      bodies := bodies.set! under {b with velocity := b.velocity + j.scale m,spin := b.spin + spun (g.ease[under]!) b.frame (g.axles.getD under none) ((r.feet s - b.frame.at_).cross j)}
    rest := (0.4/dt).ceil.toUInt64.toNat
  -- Short steps.
  let mut speeds : Speeds := ⟨bodies.foldl (fun a b => (((((a.push b.velocity.x).push b.velocity.y).push b.velocity.z).push b.spin.x).push b.spin.y).push b.spin.z) (FloatArray.emptyWithCapacity (6*bodies.size))⟩
  let saved (key : Nat) : Float × Vec := match s.memory.find? (·.1 == key) with | some (_,x) => x | none => (0,{})
  let mut totals : Array (Float × Vec) := touches.map fun c => saved c.key
  let mut rowTotals : Array Float := #[]
  let mut keys : Array Nat := #[]
  let stiff := soft 50 3 h
  let press := soft (min 30 (0.25/h)) 10 h
  let hanging := !grounded && held.any (·.isSome)
  let lift := e.jump && !grounded && rest = 0
  for part in [0:r.parts] do
    -- Weight, the force in the air and springs of hinges.
    for i in live do
      if 0 < (g.ease[i]!).1 && !away i then
        let v := speeds.linear i
        speeds := speeds.set i (v - ⟨0,0,level.gravity*h⟩) ((speeds.turn i).scale (1-0.1*h))
      else if let some (a,_,k) := g.axles.getD i none then
        speeds := speeds.set i {} ((speeds.turn i).scale (1-0.3*h) - a.scale (k*(bodyAt bodies i).tilt*h*(g.ease[i]!).2.x))
    if !grounded && 0 < wish.length then
      let v := speeds.linear torso
      if v.dot wish.unit < p.speed || hanging then
        speeds := speeds.set torso (v + wish.scale (p.air*h/(p.torso*p.speed))) (speeds.turn torso)
    let frame (i : Nat) : Frame := (bodyAt bodies i).frame
    let turnOf (i : Nat) (v : Vec) : Vec := if torso < i then {} else spun (g.ease[i]!) (frame i) (g.axles.getD i none) v
    let finish (key a b : Nat) (la ta lb tb : Vec) (error : Float) (k : Float × Float × Float) (low high : Float) (spring : Bool := false) (slack : Bool := false) : Row :=
      let ma := (g.ease[a]!).1
      let mb := (g.ease[b]!).1
      let ia := turnOf a ta
      let ib := turnOf b tb
      let sum := ma*la.dot la + ia.dot ta + mb*lb.dot lb + ib.dot tb
      let mass := if sum < 1e-9 then 0 else 1/sum
      let (rate,firm,give) := k
      -- A loose rope may use up its rest in this step.
      if slack && error < 0 then ⟨key,a,b,la,ta,lb,tb,ma,ia,mb,ib,mass,error/h,1,0,low,high,true,0⟩
      else ⟨key,a,b,la,ta,lb,tb,ma,ia,mb,ib,mass,max (-6) (min 6 (rate*error)),firm,give,low,high,spring,0⟩
    /- A row that holds two points along `n`. The error is the distance of the point of `a` ahead of the point of `b`. -/
    let point (key a b : Nat) (pa pb n : Vec) (error : Float) (k : Float × Float × Float) (low high : Float) (spring : Bool := false) (slack : Bool := false) : Row :=
      finish key a b n ((pa - (frame a).at_).cross n) (-n) (-((pb - (frame b).at_).cross n)) error k low high spring slack
    let angle (key a b : Nat) (n : Vec) (error : Float) (k : Float × Float × Float) (low high : Float) (spring : Bool := false) (slack : Bool := false) : Row :=
      finish key a b {} n {} (-n) error k low high spring slack
    let many : Float := 1e30
    let axes : List (Vec × Nat) := [(⟨1,0,0⟩,0),(⟨0,1,0⟩,1),(⟨0,0,1⟩,2)]
    let mut rows : Array Row := #[]
    -- Muscles.
    let body := frame torso
    let up := body.ez
    -- A body that lies crawls until its foot has ground. Then it gets up.
    let steady := if stands then p.balance else p.poise
    let calm := soft (if stands then 4 else 1.5) 1 h
    let tilt := up.cross Vec.up
    let yaw := (body.ex.flat.unit.cross facing).z
    let yaw := if body.ex.dot facing < 0 then (if yaw < 0 then -1 else 1) else yaw
    rows := (rows.push (angle 0 torso world ⟨1,0,0⟩ (-tilt.x) calm (-steady*h) (steady*h) true)).push (angle 1 torso world ⟨0,1,0⟩ (-tilt.y) calm (-steady*h) (steady*h) true)
    rows := rows.push (angle 2 torso world ⟨0,0,1⟩ (-yaw) (soft 2 1 h) (-60*h) (60*h) true)
    let hip := body.toWorld ⟨0,0,p.hip⟩
    let sole := (frame foot).at_
    let legTo := if lift then hip + body.ex.scale (0.5*p.leg) + up.scale (0.15*p.leg) else hip - up.scale p.leg
    let legForce := if grounded then p.legs else 0.3*p.legs
    for (n,k) in [(up,0),(body.ex,1),(body.ey,2)] do
      let most := (if k = 0 then legForce else 0.4*legForce)*h
      rows := rows.push (point (3+k) foot torso sole hip n ((sole-legTo).dot n) (soft 7 1 h) (-most) most true)
    let leg := sole - hip
    rows := rows.push (point 6 foot torso sole hip leg.unit (leg.length - 1.1*p.leg) stiff (-many) 0 false true)
    let mut carried : Option Nat := none
    for (i,side,hand,_) in hands do
      let key := if side < 0 then 10 else 20
      let root := body.toWorld ⟨p.shoulder.x,-side*p.shoulder.y,p.shoulder.z⟩
      let palm := (frame i).at_
      let arm := palm - root
      let long := arm.length
      let n := if long < 0.05 then body.ex else arm.unit
      let aim := match hand.aim with
        | some a => if 1 < a.length then a.unit else a
        | none => up.scale (-0.6)
      let error := palm - (root + aim.scale p.reach)
      let u := let c := n.cross (if n.z.abs < 0.9 then Vec.up else ⟨1,0,0⟩); c.unit
      let w := n.cross u
      let (pull,side') := if hand.aim.isSome then (p.pull,min p.pull (p.side*p.reach/max long 0.05)) else (40,40)
      -- An arm that gets longer under a load is stronger than an arm that gets shorter.
      let away := (speeds.linear i - speeds.linear torso - (speeds.turn torso).cross (root - body.at_)).dot n
      let brake := if hand.aim.isSome then max pull (min p.lock (pull*(1 + away/0.2))) else pull
      let k := soft 6 1 h
      rows := rows.push (point key i torso palm root n (error.dot n) k (-brake*h) (pull*h) true)
      rows := rows.push (point (key+1) i torso palm root u (error.dot u) k (-side'*h) (side'*h) true)
      rows := rows.push {point (key+2) i torso palm root w (error.dot w) k (-side'*h) (side'*h) true with ball := brake*h}
      rows := rows.push (point (key+3) i torso palm root n (long - p.reach) stiff (-many) 0 false true)
      if let some k := held[if side < 0 then 0 else 1]! then
        let at_ := (frame k.solid).toWorld k.at_
        for (n,m) in axes do
          rows := rows.push {point (key+4+m) i k.solid palm at_ n ((palm-at_).dot n) stiff (-p.hold*h) (p.hold*h) with ball := if m = 2 then p.hold*h else 0}
        if grounded && 0 < (g.ease[k.solid]!).1 && carried != some k.solid then
          carried := some k.solid
          for (n,m) in axes do
            rows := rows.push (angle (key+7+m) torso k.solid n 0 (0,1,0) (-p.wrist*h) (p.wrist*h))
    -- Joints.
    let mut number := 0
    for (a,b,j) in g.joints do
      let key := 100 + 8*number
      number := number+1
      let start (i : Nat) (q : Vec) : Vec := match level.solids[i]? with | some s => s.start.toLocal q | none => q
      let now (i : Nat) (q : Vec) : Vec := (frame i).toWorld (start i q)
      match j.link with
      | .ball q =>
        let (x,y) := (now a q,now b q)
        for (n,m) in axes do rows := rows.push (point (key+m) a b x y n ((x-y).dot n) stiff (-many) many)
      | .hinge q axis low high friction =>
        let (x,y) := (now a q,now b q)
        for (n,m) in axes do rows := rows.push (point (key+m) a b x y n ((x-y).dot n) stiff (-many) many)
        let along (i : Nat) (v : Vec) : Vec := (frame i).dir (match level.solids[i]? with | some s => let f := s.start; ⟨v.dot f.ex,v.dot f.ey,v.dot f.ez⟩ | none => v)
        let axis := axis.unit
        let across := (axis.cross (if axis.z.abs < 0.9 then Vec.up else ⟨1,0,0⟩)).unit
        let (na,nb) := (along a axis,along b axis)
        let (ca,cb) := (along a across,along b across)
        let error := nb.cross na
        rows := rows.push (angle (key+3) a b cb (error.dot cb) stiff (-many) many)
        rows := rows.push (angle (key+4) a b (nb.cross cb) (error.dot (nb.cross cb)) stiff (-many) many)
        let turned := ((cb.cross ca).dot nb).atan2 (ca.dot cb)
        if 0 < friction then rows := rows.push (angle (key+5) a b nb 0 (0,1,0) (-friction*h) (friction*h))
        -- Only the nearer stop acts.
        if turned - radians low < radians high - turned then
          rows := rows.push (angle (key+6) a b (-nb) (radians low - turned) stiff (-many) 0 false true)
        else rows := rows.push (angle (key+7) a b nb (turned - radians high) stiff (-many) 0 false true)
      | .slide q axis low high friction =>
        let (x,y) := (now a q,now b q)
        let along (i : Nat) (v : Vec) : Vec := (frame i).dir (match level.solids[i]? with | some s => let f := s.start; ⟨v.dot f.ex,v.dot f.ey,v.dot f.ez⟩ | none => v)
        let axis := axis.unit
        let across := (axis.cross (if axis.z.abs < 0.9 then Vec.up else ⟨1,0,0⟩)).unit
        let (n,u) := (along b axis,along b across)
        let w := n.cross u
        rows := rows.push (point key a b x y u ((x-y).dot u) stiff (-many) many)
        rows := rows.push (point (key+1) a b x y w ((x-y).dot w) stiff (-many) many)
        let error := [axis,across,axis.cross across].foldl (init := ({} : Vec)) fun e v => e + ((along b v).cross (along a v)).scale 0.5
        for (n,m) in axes do rows := rows.push (angle (key+2+m) a b n (error.dot n) stiff (-many) many)
        let way := (x-y).dot n
        if 0 < friction then rows := rows.push (point (key+5) a b x y n 0 (0,1,0) (-friction*h) (friction*h))
        if way - low < high - way then rows := rows.push (point (key+6) a b x y (-n) (low-way) stiff (-many) 0 false true)
        else rows := rows.push (point (key+7) a b x y n (way-high) stiff (-many) 0 false true)
      | .rope q q' length =>
        let (x,y) := (now a q,now b q')
        rows := rows.push (point key a b x y (x-y).unit ((x-y).length - length) stiff (-many) 0 false true)
      | .pulley q o o' q' length =>
        let (x,y) := (now a q,now b q')
        let (n,m) := ((x-o).unit,(y-o').unit)
        rows := rows.push (finish key a b n ((x - (frame a).at_).cross n) m ((y - (frame b).at_).cross m) ((x-o).length + (y-o').length - length) stiff (-many) 0 false true)
    -- The stops of a solid with `Drive.hinge`.
    for i in g.free do
      if let some (a,limit,_) := g.axles.getD i none then
        let tilt := radians (bodyAt bodies i).tilt
        let limit := radians limit
        rows := rows.push (if tilt < 0 then angle (50000+i) i world (-a) (-limit - tilt) stiff (-many) 0 false true
          else angle (50000+i) i world a (tilt - limit) stiff (-many) 0 false true)
    -- Start from the impulses of the last step.
    if part = 0 || keys.size != rows.size then
      let old := keys.zip rowTotals
      rowTotals := rows.map fun x => if part = 0 then (saved x.key).1 else ((old.find? (·.1 == x.key)).map (·.2)).getD 0
    else if (keys.zip rows).any fun (k,x) => k != x.key then
      let old := keys.zip rowTotals
      rowTotals := rows.map fun x => ((old.find? (·.1 == x.key)).map (·.2)).getD 0
    keys := rows.map (·.key)
    rowTotals := rowTotals.zipWith (bs := rows) fun j x => max x.low (min x.high j)
    let mut index := 0
    for x in rows do
      speeds := speeds.push x (rowTotals[index]!)
      index := index+1
    -- The contacts at the places of this short step.
    let spots := touches.map fun c =>
      let (fa,fb) := (frame c.a,frame c.b)
      let (x,y) := (fa.toWorld c.pa,fb.toWorld c.pb)
      let gap := c.gap + (x-y).dot c.n
      let (ra,rb) := (x - fa.at_,y - fb.at_)
      let ta := ra.cross c.n
      let tb := rb.cross c.n
      let (ia,ib) := (turnOf c.a ta,turnOf c.b tb)
      let (ma,mb) := ((g.ease[c.a]!).1,(g.ease[c.b]!).1)
      let sum := ma + mb + ia.dot ta + ib.dot tb
      let mass := if sum < 1e-9 then 0 else 1/sum
      let row : Row := if 0 < gap then ⟨c.key,c.a,c.b,c.n,ta,-c.n,-tb,ma,ia,mb,-ib,mass,gap/h,1,0,0,many,false,0⟩
        else ⟨c.key,c.a,c.b,c.n,ta,-c.n,-tb,ma,ia,mb,-ib,mass,max (-3) (press.1*min 0 (gap+0.004)),press.2.1,press.2.2,0,many,false,0⟩
      (row,ra,rb,gap)
    let kick (speeds : Speeds) (c : Touch) (ra rb j : Vec) : Speeds :=
      let speeds := if torso < c.a then speeds.add c.a j (g.ease[c.a]!).1 {} 0 else speeds.add c.a j (g.ease[c.a]!).1 (turnOf c.a (ra.cross j)) 1
      if (g.ease[c.b]!).1 == 0 && (g.axles.getD c.b none).isNone then speeds else speeds.add c.b j (-(g.ease[c.b]!).1) (turnOf c.b (rb.cross j)) (-1)
    for i in [0:touches.size] do
      let (row,ra,rb,_) := spots[i]!
      let (jn,side) := totals[i]!
      speeds := speeds.push row jn
      speeds := kick speeds (touches[i]!) ra rb side
    for pass in [0:3] do
      let relax := pass = 2
      if relax then
        -- Move between the passes. The last pass takes away the speed that only repaired errors.
        for i in live ++ g.guided do
          let b := bodyAt bodies i
          let v := speeds.linear i
          let w := speeds.turn i
          let angle := w.length*h*180/3.141592653589793
          let f := {b.frame with at_ := b.frame.at_ + v.scale h}
          bodies := bodies.set! i (match g.axles.getD i none with
            | some (a,_) =>
              let tilt := b.tilt + w.dot a*h*180/3.141592653589793
              {b with tilt,frame := (level.solids[i]!).start.turn (level.solids[i]!).at_ a tilt}
            | none => {b with frame := if angle < 1e-7 || torso < i then f else f.turn f.at_ w angle})
      let mut row := 0
      for x in rows do
        let (next,total) := speeds.solve x (rowTotals[row]!) relax
        speeds := next
        rowTotals := rowTotals.set! row total
        if 0 < x.ball then
          let (a,b) := (rowTotals[row-2]!,rowTotals[row-1]!)
          let size := (a*a + b*b + total*total).sqrt
          if x.ball < size then
            let k := x.ball/size
            speeds := ((speeds.push rows[row-2]! (a*(k-1))).push rows[row-1]! (b*(k-1))).push x (total*(k-1))
            rowTotals := ((rowTotals.set! (row-2) (a*k)).set! (row-1) (b*k)).set! row (total*k)
        row := row+1
      for i in [0:touches.size] do
        let c := touches[i]!
        let (line,ra,rb,gap) := spots[i]!
        let (jn,side) := totals[i]!
        -- A gap stays a gap in the last pass, so a resting contact does not lift.
        let (next,jn') := speeds.solve {line with spring := 0 < gap} jn relax
        speeds := next
        let slip := speeds.linear c.a + (speeds.turn c.a).cross ra - speeds.linear c.b - (speeds.turn c.b).cross rb - c.belt
        let slip := slip - c.n.scale (slip.dot c.n)
        let size := slip.length
        let want := if size < 1e-9 then side else
          let u := slip.scale (1/size)
          let sum := (g.ease[c.a]!).1 + (g.ease[c.b]!).1 + (turnOf c.a (ra.cross u)).dot (ra.cross u) + (turnOf c.b (rb.cross u)).dot (rb.cross u)
          if sum < 1e-9 then side else side - slip.scale (1/sum)
        let most := c.rub*jn'
        let side' := if want.length ≤ most then want else want.unit.scale most
        speeds := kick speeds c ra rb (side'-side)
        totals := totals.set! i (jn',side')
  -- Take the speeds, limit them and let solids outside of their pen return.
  let mut returned := s.returned
  for i in live do
    let b := bodyAt bodies i
    let v := speeds.linear i
    let w := speeds.turn i
    let cap (v : Vec) (most : Float) := if most < v.length then v.unit.scale most else v
    let most := ((level.solids[i]?).bind (·.cap)).getD 25
    bodies := bodies.set! i {b with velocity := cap v most,spin := cap w 25,frame := if torso < i then {at_ := b.frame.at_} else if (g.axles.getD i none).isSome then b.frame else b.frame.tidy}
    if let some solid := level.solids[i]? then
      if let .free _ every phase v := solid.drive then
        let round (t : Float) := ((t+phase)/every).floor
        if solid.pen.any (!·.holds b.frame.at_) || round t != round (t+dt) then
          bodies := bodies.set! i {frame := solid.start,velocity := v}
          returned := (i,s.steps+1) :: returned
          held := held.map fun k => if k.any (·.solid == i) then none else k
  for i in g.guided do
    bodies := bodies.set! i {bodyAt bodies i with frame := (level.solids[i]!).pose (t+dt)}
  -- A hand that carries too much for a tenth of a second slips.
  let force (key : Nat) : Float := Id.run do
    let mut sum := 0
    for i in [0:keys.size] do
      if key ≤ keys[i]! && keys[i]! < key+3 then sum := sum + (rowTotals[i]!/h)*(rowTotals[i]!/h)
    return sum.sqrt
  held := held.mapIdx fun i k => k.bind fun k =>
    let strain := if 0.97*p.hold ≤ force (if i = 0 then 14 else 24) then k.strain + dt else 0
    if 0.1 ≤ strain then none else some {k with strain}
  -- Plates and doors.
  let mut open_ := s.open_
  for (d,plates) in g.doors do
    let ready := plates.all fun q =>
      let weight := (touches.zip totals).foldl (init := (0 : Float)) fun m (c,(jn,_)) =>
        if c.b == q && 0.7 < c.n.z then m + jn*c.n.z/h else if c.a == q && c.n.z < -0.7 then m - jn*c.n.z/h else m
      0 < weight && ((r.plates.find? fun (n,_) => some n == (level.solids[q]?).map (·.name)).map (·.2)).getD 0 ≤ weight
    if ready then
      if !open_.contains d then open_ := d :: open_
    else if open_.contains d then
      -- The door does not close into the body or a free solid.
      let shut := (level.solids[d]!).pose (t+dt)
      let door := {g.scenes[d]! with now := shut,next := shut}
      let blocked := live.any fun i => i != d &&
        let f := (bodyAt bodies i).frame
        if i < torso then !((g.scenes[i]!).meet f door shut {}).isEmpty
        else (g.scenes[i]!).solid.shape.probes.any fun (q,k) => (door.touch shut (f.toWorld q) k).isSome
      if !blocked then open_ := open_.filter (· != d)
  let memory := (keys.zip rowTotals).map (fun (k,j) => (k,j,(Vec.mk 0 0 0))) ++ (touches.zip totals).map fun (c,(jn,side)) => (c.key,jn,side)
  return {steps := s.steps+1,bodies,left := held[0]!,right := held[1]!,grounded,stands,facing,rest,open_,returned,memory}

/-- The kinetic and potential energy of all bodies with a mass, in joules. The height zero has no potential energy. A solid with
`Drive.hinge` counts only its turn. -/
def energy (g : Ground) (s : State) : Float :=
  (g.free ++ #[r.torso,r.foot,r.leftHand,r.rightHand]).foldl (init := 0) fun sum i =>
    let b := s.bodies.getD i default
    let (m,k) := g.ease.getD i (0,{})
    let turn (w e : Float) := if e == 0 then 0 else w*w/e
    sum + (if m == 0 then 0 else (b.velocity.dot b.velocity/2 + r.level.gravity*b.frame.at_.z)/m) +
      (if (g.axles.getD i none).isSome then turn b.spin.length k.x else
        turn (b.spin.dot b.frame.ex) k.x + turn (b.spin.dot b.frame.ey) k.y + turn (b.spin.dot b.frame.ez) k.z)/2

/-- The greatest error of the joints in meters: the distance of two points that belong together, or the part of a rope beyond its length. The
turn of a hinge out of its axis counts as the way of a point one meter from the axis. -/
def drift (g : Ground) (s : State) : Float :=
  g.joints.foldl (init := 0) fun most (a,b,j) =>
    let frame (i : Nat) := (s.bodies.getD i default).frame
    let start (i : Nat) : Frame := (r.level.solids[i]?.map (·.start)).getD {}
    let now (i : Nat) (q : Vec) := (frame i).toWorld ((start i).toLocal q)
    let along (i : Nat) (v : Vec) := now i ((start i).at_ + v) - now i (start i).at_
    max most (match j.link with
      | .ball q => (now a q - now b q).length
      | .hinge q axis .. => max (now a q - now b q).length ((along a axis.unit).cross (along b axis.unit)).length
      | .slide q axis low high _ =>
        let d := now a q - now b q
        let n := along b axis.unit
        max (max (d - n.scale (d.dot n)).length ((along a axis.unit).cross n).length) (max (low - d.dot n) (d.dot n - high))
      | .rope q q' l => (now a q - now b q').length - l
      | .pulley q o o' q' l => (now a q - o).length + (now b q' - o').length - l)

end Rig
end Gamelib.Blockout
