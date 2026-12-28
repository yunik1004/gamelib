import Gamelib.Core.Decimal
import Gamelib.Space.Road

/-! Karts, cars, boats and bikes as a point with a direction and a speed, for the first plan of a race.

Lengths are meters, times are seconds, masses are kilograms and the angles of the data are degrees. `Vehicle.cruise` moves on an open plane and `Vehicle.step` moves on a road. Both use `Vehicle.press` for the speed and the turn.
Each vehicle is a list of numbers, so a heavy car, a boat or a bike needs other numbers and no other code.

Limits: there are no wheels, no suspension and no sideways motion of the body, so nobody spins or rolls over by driving badly. A turn beyond the grip becomes a wider turn. A jump is a flight without turning.
The numbers are floating-point numbers. `Float.exp`, `Float.sin`, `Float.cos` and `Float.atan` come from the system library and can differ in the last digits between two systems. So two machines can get different runs. -/

namespace Gamelib
open Blockout (Vec)

/-- A slide through a corner (a drift). It allows more side force, and its time charges a boost. -/
structure Vehicle.Slide where
  /-- The greatest acceleration to the side in m/s² and the greatest turn in degrees per second. -/
  grip : Float := 25
  agile : Float := 175
  /-- The part of the greatest turn that a slide has at least. So nobody slides straight on. -/
  loose : Float := 0.35
  /-- The part of the speed that the start costs, and the part of the top speed that remains in the slide. -/
  hop : Float := 0.1
  scrub : Float := 0.9
  /-- A slide starts only above this speed. -/
  least : Float := 10
  /-- Pairs of the seconds of the slide and the seconds of the boost after it, in rising order. The last reached pair counts. -/
  levels : List (Float × Float) := [(1,0.2),(1.8,0.5),(2.8,1)]
  deriving Repr, BEq, Inhabited

/-- What a kind of ground leaves of the top speed and of the grip. A boost ignores the loss of speed. `drag` slows down a vehicle above the reduced top speed, in m/s². -/
structure Vehicle.Ground where
  top : Float := 1
  grip : Float := 1
  drag : Float := 14
  deriving Repr, BEq, Inhabited

/-- `top` is the top speed, `pull` the acceleration from rest with full gas, `brake` the slowdown with full brake and `coast` the slowdown without gas. `grip` is the greatest acceleration to the side, `agile` the greatest turn in degrees
per second and `lock` the smallest radius that the steering allows. A boost adds `extra` to the top speed, reaches it with `kick` m/s² and fades with `fade` m/s². -/
structure Vehicle where
  name : String
  top : Float := 22
  pull : Float := 15
  brake : Float := 22
  coast : Float := 3
  grip : Float := 15
  agile : Float := 125
  lock : Float := 2
  mass : Float := 150
  width : Float := 1.4
  length : Float := 2
  extra : Float := 5.5
  kick : Float := 30
  fade : Float := 14
  slide : Option Vehicle.Slide := none
  deriving Repr, BEq, Inhabited

namespace Vehicle

/-- `tick` is the length of a step. A slope changes the speed by `gravity` times `hills`, and with `hills` zero the height does not matter. `ramp` is the angle at the edge of a gap in degrees. After a fall the vehicle stands still for `crane`
seconds, `runup` meters before the gap, or behind the gap with `over`. A rail stands `edge` meters beside the road. It costs `scrape` m/s² while the vehicle touches it. Pieces with the tag `gap` have no ground. `grounds` gives the ground of the other tags, and `beside` is the ground next to the road. -/
structure World where
  tick : Float := 0.05
  gravity : Float := 9.81
  hills : Float := 1
  ramp : Float := 15
  crane : Float := 2.5
  runup : Float := 30
  over : Bool := false
  edge : Float := 2
  scrape : Float := 12
  gap : String := "gap"
  grounds : List (String × Ground) := [("sand",{top := 0.5,grip := 0.8,drag := 18})]
  beside : Ground := {top := 0.5,grip := 0.8,drag := 18}
  deriving Repr, BEq, Inhabited

/-- Inputs of one step. `gas` runs from -1 for the full brake over 0 for no pedal to 1 for full gas. `yaw` is the wished turn in radians per second, positive to the left. -/
structure Wheel where
  yaw : Float := 0
  gas : Float := 1
  slide : Bool := false
  deriving Repr, BEq, Inhabited

/-- `v` is the speed. `s` and `d` are the meters along the road and to the left of its middle, and `turn` is the direction against the road in radians. On an open plane `s` and `d` are the two coordinates.
`side` is 1 in a slide to the left, -1 in a slide to the right and 0 without one. `boost`, `charge`, `out`, `safe` and `air` are seconds or, for `air`, meters: the rest of a boost, the time of the slide, the time without control, the time without new hits and the rest of a flight. -/
structure Ride where
  s : Float := 0
  d : Float := 0
  turn : Float := 0
  v : Float := 0
  boost : Float := 0
  charge : Float := 0
  side : Float := 0
  out : Float := 0
  safe : Float := 0
  air : Float := 0
  time : Float := 0
  falls : Nat := 0
  /-- Seconds beside the road and at a rail. -/
  lost : Float := 0
  deriving Repr, BEq, Inhabited

variable (v : Vehicle)

/-! ## Formulas for a plan without a simulation -/

/-- The gas pulls toward a speed five percent above the top speed, so the vehicle reaches its top speed in a finite time. -/
def spare : Float := 1.05
/-- The speed after some seconds of full gas from rest on flat ground. -/
def speedAfter (time : Float) : Float := let l := v.top*spare; min v.top (l*(1-(-v.pull*time/l).exp))
/-- Seconds of full gas from rest to a speed. A speed above the top speed has no answer. -/
def timeTo (speed : Float) : Option Float := if speed < 0 || v.top < speed || v.pull ≤ 0 then none else let l := v.top*spare; some (-l/v.pull*(1-speed/l).log)
/-- Meters of a full brake. -/
def stopping (speed : Float) : Float := speed*speed/(2*v.brake)
/-- The greatest turn in radians per second at a speed. `sliding` uses the numbers of the slide. -/
def turning (speed : Float) (sliding : Bool := false) (grip : Float := 1) : Float :=
  let (g,a) := match sliding,v.slide with | true,some s => (s.grip,s.agile) | _,_ => (v.grip,v.agile)
  min (Angle.radians a) (min (max 0 speed/max 1e-6 v.lock) (grip*g/max 1e-6 speed))
/-- The radius of the tightest turn at a speed. -/
def radius (speed : Float) (sliding : Bool := false) (grip : Float := 1) : Float := speed/max 1e-9 (v.turning speed sliding grip)
/-- The greatest speed in a corner with this radius, or zero if the steering is too weak for it. -/
def cornering (radius : Float) (sliding : Bool := false) (grip : Float := 1) : Float :=
  let (g,a) := match sliding,v.slide with | true,some s => (s.grip,s.agile) | _,_ => (v.grip,v.agile)
  if radius < v.lock then 0 else min (v.top+v.extra) (min (Angle.radians a*radius) (grip*g*radius).sqrt)
/-- Meters of a flight from a ramp with `angle` degrees. The landing lies `drop` meters below the edge. A landing above the greatest height gives zero. -/
def leap (gravity speed angle : Float) (drop : Float := 0) : Float :=
  let a := Angle.radians angle
  let up := speed*a.sin
  let root := up*up+2*gravity*drop
  if root < 0 || gravity ≤ 0 then 0 else speed*a.cos*(up+root.sqrt)/gravity
/-- The least speed that clears a flat gap. -/
def leapSpeed (gravity length angle : Float) : Float := let a := Angle.radians angle; (length*gravity/(2*a.sin*a.cos)).sqrt
/-- Seconds of the boost after a slide of this length. -/
def Slide.reward (l : Slide) (time : Float) : Float := l.levels.foldl (fun b (t,x) => if t ≤ time then x else b) 0

/-- Faults in the numbers. -/
def issues : List String :=
  let pos (n : String) (x : Float) := if 0 < x && x.isFinite then [] else [s!"{n} must be positive"]
  let part (n : String) (x : Float) := if 0 ≤ x && x ≤ 1 then [] else [s!"{n} must lie between 0 and 1"]
  pos "top" v.top ++ pos "pull" v.pull ++ pos "brake" v.brake ++ pos "grip" v.grip ++ pos "agile" v.agile ++ pos "lock" v.lock ++
    pos "mass" v.mass ++ pos "width" v.width ++ pos "length" v.length ++ pos "kick" v.kick ++ pos "fade" v.fade ++
    (if 0 ≤ v.extra && 0 ≤ v.coast then [] else ["extra and coast must not be negative"]) ++
    match v.slide with
    | none => []
    | some s => pos "slide grip" s.grip ++ pos "slide agile" s.agile ++ part "loose" s.loose ++ part "hop" s.hop ++ part "scrub" s.scrub ++
      if (s.levels.zip s.levels.tail).all fun (a,b) => a.1 < b.1 && a.2 ≤ b.2 then [] else ["the levels must rise"]

/-! ## Steps -/

private def sign (x : Float) : Float := if x < 0 then -1 else 1
private def clamp (a b x : Float) : Float := max a (min b x)

/-- One step of the speed and of the slide. The answer is the new state, the turn in radians per second and the meters of this step. The place does not change. `most` multiplies the top speed, for example for a help at the back of a race.
`slope` is the rise for each meter. `lean` is the extra side force of a banked road to the left in m/s². A boost is over after its time, and two boosts do not add up. -/
def press (dt : Float) (r : Ride) (w : Wheel) (ground : Ground := {}) (most : Float := 1) (slope lean : Float := 0) : Ride × Float × Float := Id.run do
  let mut r := r
  let old := r.v
  if let some l := v.slide then
    if r.side == 0 && w.slide && l.least < r.v && w.yaw != 0 then r := {r with side := sign w.yaw, charge := 0, v := r.v*(1-l.hop)}
    else if r.side != 0 && !w.slide then r := {r with side := 0, charge := 0, boost := max r.boost (l.reward r.charge)}
  let sliding := r.side != 0
  let limit := v.turning r.v sliding ground.grip
  -- A bank helps the turn to its low side and hurts the other one.
  let help := lean/max 1 r.v
  let (left,right) := (max 0 (limit+help),max 0 (limit-help))
  let yaw := match v.slide,sliding with
    | some l,true => if r.side > 0 then clamp (l.loose*left) left w.yaw else -clamp (l.loose*right) right (-w.yaw)
    | _,_ => clamp (-right) left w.yaw
  if sliding then r := {r with charge := r.charge+dt}
  let scrub := match v.slide,sliding with | some l,true => l.scrub | _,_ => 1
  let top := v.top*most*scrub*ground.top
  let speed :=
    if r.boost > 0 then
      let top := v.top*most+v.extra
      if r.v > top then max top (r.v-v.fade*dt) else min top (r.v+v.kick*dt)
    else if w.gas < 0 then max 0 (r.v+v.brake*w.gas*dt)
    else if r.v > top then max top (r.v-ground.drag*dt)
    else if w.gas > 0 then let l := top*spare; min top (l-(l-r.v)*(-v.pull*w.gas*dt/l).exp)
    else max 0 (r.v-v.coast*dt)
  let speed := max 0 (speed-slope*dt)
  return ({r with v := speed, boost := max 0 (r.boost-dt), time := r.time+dt, safe := max 0 (r.safe-dt)},yaw,(old+speed)/2*dt)

/-- One step on an open plane, for example on a lake or a parking lot. `turn` is the direction against the first axis. -/
def cruise (dt : Float) (r : Ride) (w : Wheel) (ground : Ground := {}) (most : Float := 1) : Ride :=
  let (r,yaw,way) := v.press dt r w ground most
  let m := r.turn+yaw*dt/2
  {r with s := r.s+way*m.cos, d := r.d+way*m.sin, turn := r.turn+yaw*dt}

/-- Hold the same input on an open plane. -/
def hold (dt time : Float) (r : Ride) (w : Wheel) : Ride := (List.range (time/dt+0.5).toUInt64.toNat).foldl (fun r _ => v.cruise dt r w) r

end Vehicle

/-- Pieces that this vehicle cannot drive at the speed `speed` on the line `side` meters inside of the middle: the position of the piece, its radius there and the greatest speed. Use the slide with `sliding`. -/
def Road.hard (t : Road) (v : Vehicle) (speed : Float) (sliding : Bool := false) (side : Float := 0) : List (Nat × Float × Float) :=
  t.pieces.zipIdx.filterMap fun (q,i) => if q.turn == 0 then none else
    let r := q.length/(Angle.radians q.turn).abs-side
    let most := v.cornering r sliding
    if most < speed then some (i,r,most) else none

namespace Vehicle
variable (v : Vehicle)

/-- The ground under a place of the road. -/
def World.ground (g : World) (p : Road.Pose) (d : Float) : Ground := if p.width/2 < d.abs then g.beside else (g.grounds.lookup p.tag).getD {}

/-- A fall. The gap begins `back` meters behind the vehicle and ends `front` meters before it. The crane puts the vehicle before the gap with a run-up, or behind the gap. -/
def World.fallen (g : World) (r : Ride) (back front : Float) : Ride :=
  {r with out := g.crane, safe := g.crane+1, v := 0, s := if g.over then r.s+front+0.1 else r.s-back-g.runup, d := 0, turn := 0, boost := 0, charge := 0, side := 0, air := 0, falls := r.falls+1}

/-- One step on a road. At the edge of a gap the speed decides: `leap` must reach the other side at the height of its first meter. In the air and without control the vehicle keeps its direction. `s` grows over the end of a closed road, so the caller counts the rounds. -/
def step (g : World) (l : Road.Lane) (r : Ride) (w : Wheel) (most : Float := 1) : Ride := Id.run do
  let dt := g.tick
  let p := l.at_ r.s
  let clock (r : Ride) : Ride := {r with time := r.time+dt, safe := max 0 (r.safe-dt), boost := max 0 (r.boost-dt), out := max 0 (r.out-dt)}
  if r.air > 0 then
    return {clock r with s := r.s+r.v*dt, air := max 0 (r.air-r.v*dt), side := 0, charge := 0}
  if p.tag == g.gap then
    let long := l.tagLeft r.s
    -- The step before can end inside the gap.
    let part := min (r.v*dt) (max 0 ((l.legs[p.piece]?.elim 0 fun x => l.fit r.s-x.1)))
    let drop := p.at_.z-(l.at_ (r.s+long+0.5)).at_.z
    if r.v > 0 && long+part ≤ leap g.gravity r.v g.ramp drop then return {clock r with s := r.s+r.v*dt, air := max 1e-6 (long-r.v*dt), side := 0, charge := 0}
    return g.fallen (clock r) part long
  if r.out > 0 then
    let n := max 0 (r.v-v.brake*dt)
    return {clock r with v := n, s := r.s+(r.v+n)/2*dt, side := 0, charge := 0, boost := 0, turn := 0}
  let ground := g.ground p r.d
  let (r,yaw,way) := v.press dt r w ground most (g.gravity*g.hills*p.slope) (g.gravity*(Angle.radians p.bank).sin)
  -- The turn relative to the road uses the direction in the middle of the step.
  let m := r.turn+(yaw*dt-p.bend*way)/2
  let ds := way*m.cos/max 0.05 (1-r.d*p.bend)
  let d := r.d+way*m.sin
  let turn := r.turn+yaw*dt-p.bend*ds
  let wall := p.width/2+g.edge
  if wall < d.abs then
    return {r with s := r.s+ds, d := sign d*wall, turn := 0, v := max (min r.v (0.4*v.top)) (r.v*turn.cos.abs-g.scrape*dt), lost := r.lost+dt}
  return {r with s := r.s+ds, d, turn, lost := if p.width/2 < r.d.abs then r.lost+dt else r.lost}

/-- The gain in meters of a driver who slides from side to side on a straight and endless plane, against plain driving. Each slide lasts `beat` seconds. The driver starts a half swing beside the direction, so the swings lie on both sides, and turns as little as the
slide allows. Test many beats: a gain above zero means that players will do this everywhere. -/
def snake (beat : Float) (time : Float := 20) (dt : Float := 0.05) : Float := Id.run do
  let some l := v.slide | return 0
  let swing := l.loose*v.turning (v.top*l.scrub) true*beat
  let mut r : Ride := {v := v.top, turn := -swing/2}
  let mut dir := 1.0
  for _ in List.range (time/dt).toUInt64.toNat do
    let on := r.charge < beat
    if !on then dir := -dir
    r := v.cruise dt r {yaw := if on then 1e-6*dir else 0, slide := on}
  return r.s-v.top*time

end Vehicle
end Gamelib
