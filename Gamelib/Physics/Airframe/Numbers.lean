import Gamelib.Physics.Airframe.Tick

/-! Closed formulas for an aircraft: stall speed, best glide, turns, climb, ceiling, range and the length of a start and a landing.

The formulas treat the aircraft as one wing with a constant drag and a drag that grows with the square of the lift. They leave out the tail, the slipstream over the tail and the trim. `Flight`
contains these
parts, so both can differ by some percent. Use the formulas to choose numbers and to test the steps, and use a flight for the final answer. -/

namespace Gamelib.Airframe
open Blockout (Vec Frame)
variable (a : Airframe)

/-- The greatest lift coefficient of the whole wing at one angle of the body. The angle is searched in steps of one degree
and then of a tenth, because a wing with a twist does not stall at once. `flaps` runs from 0 to 1 and `ice` is in millimeters. -/
def liftMost (flaps : Float := 0) (ice : Float := 0) (r : Rules := {}) : Float × Float :=
  let w := a.wings
  let s := a.wingArea
  let moved := w.map fun x => (x,x.moved {flaps})
  let try_ (best : Float × Float) (angle : Float) : Float × Float :=
    let l := moved.foldl (init := 0) fun l (x,shift,early,_) => l+(x.coefficients angle shift early (ice*r.iceStall)).1*x.area
    if best.1 < l/s then (l/s,angle) else best
  let near := (List.range 30).foldl (fun best k => try_ best k.real) (0,0)
  (List.range 19).foldl (fun best k => try_ best (near.2+(k.real-9)/10)) near

/-- The drag coefficient without lift, and the factor of the square of the lift coefficient. `gear` is 1 with the wheels out. -/
def polar (gear : Float := 1) (flaps : Float := 0) (ice : Float := 0) (r : Rules := {}) : Float × Float :=
  let s := a.wingArea
  let sum := a.surfaces.foldl (init := a.body+a.legs*(if a.retracts then gear else 1)) fun d x =>
    d+x.area*(x.drag+(if x.wing then ice*r.iceDrag else 0)+(x.moved {flaps}).2.2)
  (sum/s,(a.wings.foldl (init := 0) fun d x => d+x.induced*x.area)/s)

/-- The speed in m/s at which the wing cannot carry the weight any more, for a load factor. -/
def stallSpeed (mass : Float) (rho : Float := seaDensity) (flaps : Float := 0) (gees : Float := 1) (ice : Float := 0) : Float :=
  (2*mass*gravity*gees/(rho*a.wingArea*(a.liftMost flaps ice).1)).sqrt

/-- The angle of attack in degrees at which the wing carries the weight, for an indicated speed. It holds below the stall. -/
def attackFor (mass speed : Float) (flaps : Float := 0) (gees : Float := 1) : Float :=
  let (slope,rest) := a.wings.foldl (init := (0,0)) fun (k,r) w => (k+w.slope*w.area,r+w.slope*w.area*(w.rest+(w.moved {flaps}).1))
  2*mass*gravity*gees/(seaDensity*speed*speed*slope)/rad-rest/slope

/-- The speed of the best glide, and the meters forward for each meter down. -/
def bestGlide (mass : Float) (rho : Float := seaDensity) (gear : Float := 1) : Float × Float :=
  let (d,k) := a.polar gear
  ((2*mass*gravity/(rho*a.wingArea)*(k/d).sqrt).sqrt,1/(2*(d*k).sqrt))

/-- The drag from the two numbers of `polar`. -/
private def dragOf (area : Float) (polar : Float × Float) (mass speed rho gees : Float) : Float :=
  let (d,k) := polar
  let q := 0.5*rho*speed*speed*area
  let l := mass*gravity*gees/q
  q*(d+k*l*l)
/-- The drag in newtons in level flight. -/
def dragAt (mass speed : Float) (rho : Float := seaDensity) (gear : Float := 1) (gees : Float := 1) : Float := dragOf a.wingArea (a.polar gear) mass speed rho gees

/-- The radius in meters and the degrees per second of a level turn. -/
def turn (speed bank : Float) : Float × Float :=
  let t := (bank*rad).tan
  (speed*speed/(gravity*t),gravity*t/speed/rad)
/-- The load factor of a level turn. -/
def turnGees (bank : Float) : Float := 1/(bank*rad).cos

/-- The thrust of all engines at a speed, from an ideal propeller with losses. -/
def thrustAt (speed : Float) (rho : Float := seaDensity) (engines : Nat := a.motors.size) : Float :=
  (a.motors.extract 0 engines).foldl (init := 0) fun t m =>
    let p := m.power*m.breath rho*m.use speed
    let v := (List.range 6).foldl (init := (p/(2*rho*0.7853981633974483*m.disk*m.disk)).cbrt) fun v _ => inflow p rho m.disk speed v
    t+2*rho*0.7853981633974483*m.disk*m.disk*v*(speed+v)

/-- The climb in m/s at a speed, for a small angle. -/
def climb (mass speed : Float) (rho : Float := seaDensity) (gear : Float := 1) (engines : Nat := a.motors.size) : Float :=
  (a.thrustAt speed rho engines-a.dragAt mass speed rho gear)*speed/(mass*gravity)
/-- The best climb and its speed, in steps of two m/s from 1.1 times the stall speed. -/
def bestClimb (mass : Float) (rho : Float := seaDensity) (gear : Float := 1) (engines : Nat := a.motors.size) : Float × Float :=
  let low := a.stallSpeed mass rho*1.1
  let p := a.polar gear
  let s := a.wingArea
  (List.range 30).foldl (init := (-100,low)) fun best k =>
    let v := low+2*k.real
    let c := (a.thrustAt v rho engines-dragOf s p mass v rho 1)*v/(mass*gravity)
    if best.1 < c then (c,v) else best
/-- Halve the stretch from `low` to `high` twelve times and keep the last value for which `ok` held. It holds for low values only. -/
private def edge (low high : Float) (ok : Float → Bool) : Float :=
  ((List.range 12).foldl (init := (low,high)) fun (l,h) _ => let m := (l+h)/2; if ok m then (m,h) else (l,m)).1
/-- The greatest height below 10 km at which the aircraft still climbs with 0.5 m/s, with an error of 3 meters. -/
def ceiling (mass : Float) (warm : Float := 0) (engines : Nat := a.motors.size) : Float :=
  edge 0 10000 fun h => 0.5 ≤ (a.bestClimb mass (density h warm) 0 engines).1
/-- The greatest speed in level flight, or 0 if the engines cannot hold the height at any speed. -/
def topSpeed (mass : Float) (rho : Float := seaDensity) : Float :=
  let (c,v) := a.bestClimb mass rho 0
  let p := a.polar 0
  let s := a.wingArea
  if c < 0 then 0 else edge v 300 fun x => dragOf s p mass x rho 1 ≤ a.thrustAt x rho

/-- The power of the engines against a drag. -/
private def powerOf (drag speed rho : Float) : Float :=
  let t := drag/max 1 a.motors.size.real
  a.motors.foldl (init := 0) fun p m =>
    let k := 2*rho*0.7853981633974483*m.disk*m.disk
    -- The speed in the disk solves `k·v·(V+v) = t`.
    let v := (((speed*speed)+4*t/k).sqrt-speed)/2
    p+t*(speed+v)/m.use speed
/-- The power of the engines that a level flight needs, in watts. -/
def powerFor (mass speed : Float) (rho : Float := seaDensity) : Float := a.powerOf (a.dragAt mass speed rho 0) speed rho
/-- Fuel in kilograms for each second of level flight. -/
def burning (mass speed : Float) (rho : Float := seaDensity) : Float := match a.motors[0]? with | some m => a.powerFor mass speed rho*m.burn | none => 0
/-- The meters that the aircraft flies level at one speed until `fuel` is gone, in 100 parts with a falling mass. `wind` blows against it. -/
def range (load fuel speed : Float) (rho : Float := seaDensity) (wind : Float := 0) : Float :=
  (List.range 100).foldl (init := 0) fun s k => let m := (a.massWith (fuel*(1-(k.real+0.5)/100)) load).mass; s+fuel/100/a.burning m speed rho*(speed-wind)
/-- The speed of the longest range against a wind, in steps of one m/s. -/
def rangeSpeed (mass : Float) (rho : Float := seaDensity) (wind : Float := 0) : Float :=
  let low := a.stallSpeed mass rho*1.2
  let top := a.topSpeed mass rho
  let p := a.polar 0
  let s := a.wingArea
  ((List.range 80).foldl (init := (0,low)) fun best k =>
    let v := low+k.real
    if top < v then best else let x := (v-wind)/a.powerOf (dragOf s p mass v rho 1) v rho; if best.1 < x then (x,v) else best).2

/-- The speed at which the start ends its roll, as a multiple of the stall speed. -/
def liftOff : Float := 1.15
/-- The meters of rolling until the lift-off, from the sum of thrust, drag and rolling in 200 steps of speed. `wind` blows against the aircraft. -/
def startRoll (mass : Float) (f : Field) (rho : Float) (flaps : Float := 0.4) (wind : Float := 0) : Float :=
  let off := liftOff*a.stallSpeed mass rho flaps
  let (d,_) := a.polar 1 flaps
  let from_ := max 0 wind
  if off ≤ from_ then 0 else
  let dv := (off-from_)/200
  (List.range 200).foldl (init := 0) fun s k =>
    let v := from_+(k.real+0.5)*dv
    let pull := (a.thrustAt v rho-0.5*rho*v*v*a.wingArea*d)/mass-f.rolling*gravity
    if pull ≤ 0.01 then s+1e5 else s+(v-from_)*dv/pull
/-- The meters of the landing roll with full brakes from 1.1 times the stall speed with full flaps. -/
def stopRoll (mass : Float) (f : Field) (rho : Float) (wind : Float := 0) : Float :=
  let v := max 0 (1.1*a.stallSpeed mass rho 1-wind)
  v*v/(2*gravity*(f.rolling+0.7*f.grip))
/-- The strip that the aircraft needs for a start and for a landing. `spare` is a factor for errors of the pilot. -/
def strip (mass : Float) (f : Field) (rho : Float) (spare : Float := 1.5) (wind : Float := 0) : Float :=
  spare*max (a.startRoll mass f rho 0.4 wind) (a.stopRoll mass f rho wind)
/-- The turning acceleration in radians per second² that the full elevator gives, and the rolling speed in radians per second that the full ailerons reach, at an indicated speed. -/
def handling (m : Mass) (speed : Float) : Float × Float :=
  let q := 0.5*seaDensity*speed*speed
  let pitch := a.surfaces.foldl (init := 0) fun s w => s+(q*w.area*w.slope*(w.moved {pitch := 1}).1*rad*(m.center.x-w.at_.x)*w.normal.z).abs
  let (push,damp) := a.wings.foldl (init := (0,0)) fun (p,d) w => (p+(w.slope*w.area*(w.moved {roll := 1}).1*rad*w.at_.y).abs,d+w.slope*w.area*w.at_.y*w.at_.y)
  (pitch/m.inertia.y,push/damp*speed)
/-- The strongest cross wind in m/s that the rudder can balance in the approach with `flaps`. The fin and the rudder give the moment. -/
def crossWind (speed : Float) : Float :=
  let l := a.surfaces.toList.filter fun x => x.devices.any (·.axis == .yaw)
  let most := l.foldl (fun s x => s+(x.moved {yaw := 1}).1) 0
  -- The fin of an aircraft that slips by the angle of the rudder makes no moment.
  speed*(min 25 most*rad).sin

end Gamelib.Airframe
