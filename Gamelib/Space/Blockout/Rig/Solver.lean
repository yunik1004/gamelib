import Gamelib.Core.Decimal
import Gamelib.Space.Blockout.Rig.Model

/-! The rows of the solver of `Rig`: one row for each direction in which a contact, a joint or a muscle acts, with its stiffness and its greatest impulse. -/

namespace Gamelib.Blockout.Rig

open Angle (radians)

/-- One row acts on two bodies along `l` and around `ta` and `tb`. The pairs hold the change of speed for one unit of impulse. -/
structure Row where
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

structure Touch where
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

@[inline] def spun (e : Float × Vec) (f : Frame) (axle : Option (Vec × Float × Float)) (v : Vec) : Vec :=
  match axle with
  | some (a,_) => a.scale (a.dot v * e.2.x)
  | none => if e.2.x == 0 then {} else
    f.ex.scale (v.dot f.ex*e.2.x) + f.ey.scale (v.dot f.ey*e.2.y) + f.ez.scale (v.dot f.ez*e.2.z)

/-- The stiffness of a soft row: the share of the error per second, of the mass and of the impulse. -/
def soft (hertz damping h : Float) : Float × Float × Float :=
  let w := 6.283185307179586*hertz
  let a := 2*damping + h*w
  let b := h*w*a
  (w/a,b/(1+b),1/(1+b))

structure Speeds where
  data : FloatArray

@[inline] def Speeds.linear (s : Speeds) (i : Nat) : Vec := ⟨s.data.get! (6*i),s.data.get! (6*i+1),s.data.get! (6*i+2)⟩
@[inline] def Speeds.turn (s : Speeds) (i : Nat) : Vec := ⟨s.data.get! (6*i+3),s.data.get! (6*i+4),s.data.get! (6*i+5)⟩
@[inline] def Speeds.set (s : Speeds) (i : Nat) (v w : Vec) : Speeds :=
  ⟨((((((s.data.set! (6*i) v.x).set! (6*i+1) v.y).set! (6*i+2) v.z).set! (6*i+3) w.x).set! (6*i+4) w.y).set! (6*i+5) w.z)⟩
@[inline] def Speeds.add (s : Speeds) (i : Nat) (v : Vec) (k : Float) (w : Vec) (q : Float) : Speeds :=
  let d := s.data
  let d := d.set! (6*i) (d.get! (6*i) + v.x*k)
  let d := d.set! (6*i+1) (d.get! (6*i+1) + v.y*k)
  let d := d.set! (6*i+2) (d.get! (6*i+2) + v.z*k)
  let d := d.set! (6*i+3) (d.get! (6*i+3) + w.x*q)
  let d := d.set! (6*i+4) (d.get! (6*i+4) + w.y*q)
  ⟨d.set! (6*i+5) (d.get! (6*i+5) + w.z*q)⟩

def Speeds.push (s : Speeds) (r : Row) (j : Float) : Speeds :=
  let s := if r.ma == 0 && r.ia.x == 0 && r.ia.y == 0 && r.ia.z == 0 then s else s.add r.a r.la (r.ma*j) r.ia j
  if r.mb == 0 && r.ib.x == 0 && r.ib.y == 0 && r.ib.z == 0 then s else s.add r.b r.lb (r.mb*j) r.ib j

def Speeds.along (s : Speeds) (r : Row) : Float :=
  (s.linear r.a).dot r.la + (s.turn r.a).dot r.ta + (s.linear r.b).dot r.lb + (s.turn r.b).dot r.tb

/-- One pass over a row. The answer holds the new speeds and the new total impulse. -/
def Speeds.solve (s : Speeds) (r : Row) (total : Float) (relax : Bool) : Speeds × Float :=
  let v := s.along r
  let calm := relax && !r.spring
  let j := if calm then -r.mass*v else -r.mass*r.firm*(v + r.bias) - r.give*total
  let next := max r.low (min r.high (total + j))
  (s.push r (next-total),next)

/-- Contacts of the balls of a part of the body with the solids. A gap up to `margin` counts, so a fast body does not pass a thin solid. -/
def balls (scenes : Array (Scene × Nat)) (f : Frame) (balls : List (Vec × Float)) (margin : Float) :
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

/-- The bodies at the beginning of a short step of `h` seconds. All rows read them. `ease` and `axles` come from the `Ground`. They stand here themselves,
because tasks share one ground, and each read through it would make them wait for each other. -/
structure Moment where
  ease : Array (Float × Vec)
  axles : Array (Option (Vec × Float × Float))
  bodies : Array Body
  h : Float

namespace Moment
variable (m : Moment)

def body (i : Nat) : Body := m.bodies.getD i default
def frame (i : Nat) : Frame := (m.body i).frame

/-- The change of the turn of a body for an impulse around `v`. The foot, the hands and the world do not turn. -/
def turn (i : Nat) (v : Vec) : Vec :=
  if m.axles.size < i then {} else spun (m.ease[i]!) (m.frame i) (m.axles.getD i none) v

/-- The stiffness of joints and stops. -/
def stiff : Float × Float × Float := soft 50 3 m.h

/-- A row from its directions. `error` is the way that the row must still go back. With `slack` a loose rope may use up its rest in this step. -/
def row (key a b : Nat) (la ta lb tb : Vec) (error : Float) (k : Float × Float × Float) (low high : Float) (spring : Bool := false) (slack : Bool := false) : Row :=
  let ma := (m.ease[a]!).1
  let mb := (m.ease[b]!).1
  let ia := m.turn a ta
  let ib := m.turn b tb
  let sum := ma*la.dot la + ia.dot ta + mb*lb.dot lb + ib.dot tb
  let mass := if sum < 1e-9 then 0 else 1/sum
  let (rate,firm,give) := k
  if slack && error < 0 then ⟨key,a,b,la,ta,lb,tb,ma,ia,mb,ib,mass,error/m.h,1,0,low,high,true,0⟩
  else ⟨key,a,b,la,ta,lb,tb,ma,ia,mb,ib,mass,max (-6) (min 6 (rate*error)),firm,give,low,high,spring,0⟩

/-- A row that holds two points together along `n`. The error is the distance of the point of `a` ahead of the point of `b`. -/
def point (key a b : Nat) (pa pb n : Vec) (error : Float) (k : Float × Float × Float) (low high : Float) (spring : Bool := false) (slack : Bool := false) : Row :=
  m.row key a b n ((pa - (m.frame a).at_).cross n) (-n) (-((pb - (m.frame b).at_).cross n)) error k low high spring slack

/-- A row that holds the turn of two bodies around `n`. -/
def angle (key a b : Nat) (n : Vec) (error : Float) (k : Float × Float × Float) (low high : Float) (spring : Bool := false) (slack : Bool := false) : Row :=
  m.row key a b {} n {} (-n) error k low high spring slack
end Moment

/-- A limit of a force that nothing reaches. -/
def many : Float := 1e30
def axes : List (Vec × Nat) := [(⟨1,0,0⟩,0),(⟨0,1,0⟩,1),(⟨0,0,1⟩,2)]

/-- What the muscles need to know about the body and its input during one tick. -/
structure Posture where
  facing : Vec
  grounded : Bool
  stands : Bool
  /-- The foot goes up, because the player wants to pull it over an edge. -/
  lift : Bool
  /-- The two hands with their number, their side and what they do. -/
  hands : Array (Nat × Float × Hand)
  held : Array (Option Grasp)

/-- The rows of the muscles: the balance, the leg, the arms and the grips. -/
def muscleRows (r : Rig) (m : Moment) (speeds : Speeds) (x : Posture) : Array Row := Id.run do
  let p := r.puppet
  let h := m.h
  let stiff := m.stiff
  let torso := r.torso
  let foot := r.foot
  let world := torso + 4
  let {facing,grounded,stands,lift,hands,held} := x
  let mut rows : Array Row := #[]
  let body := m.frame torso
  let up := body.ez
  -- A body that lies crawls until its foot has ground. Then it gets up.
  let steady := if stands then p.balance else p.poise
  let calm := soft (if stands then 4 else 1.5) 1 h
  let tilt := up.cross Vec.up
  let yaw := (body.ex.flat.unit.cross facing).z
  let yaw := if body.ex.dot facing < 0 then (if yaw < 0 then -1 else 1) else yaw
  rows := (rows.push (m.angle 0 torso world ⟨1,0,0⟩ (-tilt.x) calm (-steady*h) (steady*h) true)).push (m.angle 1 torso world ⟨0,1,0⟩ (-tilt.y) calm (-steady*h) (steady*h) true)
  rows := rows.push (m.angle 2 torso world ⟨0,0,1⟩ (-yaw) (soft 2 1 h) (-60*h) (60*h) true)
  let hip := body.toWorld ⟨0,0,p.hip⟩
  let sole := (m.frame foot).at_
  let legTo := if lift then hip + body.ex.scale (0.5*p.leg) + up.scale (0.15*p.leg) else hip - up.scale p.leg
  let legForce := if grounded then p.legs else 0.3*p.legs
  for (n,k) in [(up,0),(body.ex,1),(body.ey,2)] do
    let most := (if k = 0 then legForce else 0.4*legForce)*h
    rows := rows.push (m.point (3+k) foot torso sole hip n ((sole-legTo).dot n) (soft 7 1 h) (-most) most true)
  let leg := sole - hip
  rows := rows.push (m.point 6 foot torso sole hip leg.unit (leg.length - 1.1*p.leg) stiff (-many) 0 false true)
  let mut carried : Option Nat := none
  for (i,side,hand) in hands do
    let key := if side < 0 then 10 else 20
    let root := body.toWorld ⟨p.shoulder.x,-side*p.shoulder.y,p.shoulder.z⟩
    let palm := (m.frame i).at_
    let arm := palm - root
    let long := arm.length
    let n := if long < 0.05 then body.ex else arm.unit
    let aim := match hand.aim with
      | some a => if 1 < a.length then a.unit else a
      | none => up.scale (-0.6)
    let error := palm - (root + aim.scale p.reach)
    let u := n.across
    let w := n.cross u
    let (pull,side') := if hand.aim.isSome then (p.pull,min p.pull (p.side*p.reach/max long 0.05)) else (40,40)
    -- An arm that gets longer under a load is stronger than an arm that gets shorter.
    let away := (speeds.linear i - speeds.linear torso - (speeds.turn torso).cross (root - body.at_)).dot n
    let brake := if hand.aim.isSome then max pull (min p.lock (pull*(1 + away/0.2))) else pull
    let k := soft 6 1 h
    rows := rows.push (m.point key i torso palm root n (error.dot n) k (-brake*h) (pull*h) true)
    rows := rows.push (m.point (key+1) i torso palm root u (error.dot u) k (-side'*h) (side'*h) true)
    rows := rows.push {m.point (key+2) i torso palm root w (error.dot w) k (-side'*h) (side'*h) true with ball := brake*h}
    rows := rows.push (m.point (key+3) i torso palm root n (long - p.reach) stiff (-many) 0 false true)
    if let some k := held[if side < 0 then 0 else 1]! then
      let at_ := (m.frame k.solid).toWorld k.at_
      for (n,j) in axes do
        rows := rows.push {m.point (key+4+j) i k.solid palm at_ n ((palm-at_).dot n) stiff (-p.hold*h) (p.hold*h) with ball := if j = 2 then p.hold*h else 0}
      if grounded && 0 < (m.ease[k.solid]!).1 && carried != some k.solid then
        carried := some k.solid
        for (n,j) in axes do
          rows := rows.push (m.angle (key+7+j) torso k.solid n 0 (0,1,0) (-p.wrist*h) (p.wrist*h))
  return rows

/-- The rows of the joints and of the stops of each solid with `Drive.hinge`. -/
def jointRows (g : Ground) (m : Moment) (level : Blockout) : Array Row := Id.run do
  let h := m.h
  let stiff := m.stiff
  let world := level.solids.size + 4
  let mut rows : Array Row := #[]
  let mut number := 0
  for (a,b,j) in g.joints do
    let key := 100 + 8*number
    number := number+1
    let start (i : Nat) (q : Vec) : Vec := match level.solids[i]? with | some s => s.start.toLocal q | none => q
    let now (i : Nat) (q : Vec) : Vec := (m.frame i).toWorld (start i q)
    let along (i : Nat) (v : Vec) : Vec := (m.frame i).dir (match level.solids[i]? with | some s => s.start.dirLocal v | none => v)
    match j.link with
    | .ball q =>
      let (x,y) := (now a q,now b q)
      for (n,k) in axes do rows := rows.push (m.point (key+k) a b x y n ((x-y).dot n) stiff (-many) many)
    | .hinge q axis low high friction =>
      let (x,y) := (now a q,now b q)
      for (n,k) in axes do rows := rows.push (m.point (key+k) a b x y n ((x-y).dot n) stiff (-many) many)
      let axis := axis.unit
      let across := axis.across
      let (na,nb) := (along a axis,along b axis)
      let (ca,cb) := (along a across,along b across)
      let error := nb.cross na
      rows := rows.push (m.angle (key+3) a b cb (error.dot cb) stiff (-many) many)
      rows := rows.push (m.angle (key+4) a b (nb.cross cb) (error.dot (nb.cross cb)) stiff (-many) many)
      let turned := ((cb.cross ca).dot nb).atan2 (ca.dot cb)
      if 0 < friction then rows := rows.push (m.angle (key+5) a b nb 0 (0,1,0) (-friction*h) (friction*h))
      -- Only the nearer stop acts.
      if turned - radians low < radians high - turned then
        rows := rows.push (m.angle (key+6) a b (-nb) (radians low - turned) stiff (-many) 0 false true)
      else rows := rows.push (m.angle (key+7) a b nb (turned - radians high) stiff (-many) 0 false true)
    | .slide q axis low high friction =>
      let (x,y) := (now a q,now b q)
      let axis := axis.unit
      let across := axis.across
      let (n,u) := (along b axis,along b across)
      let w := n.cross u
      rows := rows.push (m.point key a b x y u ((x-y).dot u) stiff (-many) many)
      rows := rows.push (m.point (key+1) a b x y w ((x-y).dot w) stiff (-many) many)
      let error := [axis,across,axis.cross across].foldl (init := ({} : Vec)) fun e v => e + ((along b v).cross (along a v)).scale 0.5
      for (n,k) in axes do rows := rows.push (m.angle (key+2+k) a b n (error.dot n) stiff (-many) many)
      let way := (x-y).dot n
      if 0 < friction then rows := rows.push (m.point (key+5) a b x y n 0 (0,1,0) (-friction*h) (friction*h))
      if way - low < high - way then rows := rows.push (m.point (key+6) a b x y (-n) (low-way) stiff (-many) 0 false true)
      else rows := rows.push (m.point (key+7) a b x y n (way-high) stiff (-many) 0 false true)
    | .rope q q' length =>
      let (x,y) := (now a q,now b q')
      rows := rows.push (m.point key a b x y (x-y).unit ((x-y).length - length) stiff (-many) 0 false true)
    | .pulley q o o' q' length =>
      let (x,y) := (now a q,now b q')
      let (n,n') := ((x-o).unit,(y-o').unit)
      rows := rows.push (m.row key a b n ((x - (m.frame a).at_).cross n) n' ((y - (m.frame b).at_).cross n') ((x-o).length + (y-o').length - length) stiff (-many) 0 false true)
  -- The stops of a solid with `Drive.hinge`.
  for i in g.free do
    if let some (a,limit,_) := g.axles.getD i none then
      let tilt := radians (m.body i).tilt
      let limit := radians limit
      rows := rows.push (if tilt < 0 then m.angle (50000+i) i world (-a) (-limit - tilt) stiff (-many) 0 false true
        else m.angle (50000+i) i world a (tilt - limit) stiff (-many) 0 false true)
  return rows

end Gamelib.Blockout.Rig
