import Gamelib.Core.Decimal
import Gamelib.Space.Blockout.Shape

/-! The parts of a rigid aircraft: lifting surfaces, devices that move them, engines with propellers, wheels, fuel and loads.

Lengths are meters, masses are kilograms, times are seconds and the angles of the data are degrees. The axes of the body point forward, to the left and up. All places are measured from one point
of the
aircraft that the author chooses, the datum. Each surface meets the air with its own speed, so roll damping, adverse yaw, the drop of a stalled wing and a spin follow from the places of the surfaces
and need no numbers of their own.

Limits: the aircraft does not bend. A surface has one place and one angle, and the flow along its span does not count. The curve after the stall is a flat plate and comes from no measurement. The
inertia is a
diagonal, so a roll does not pull the nose sideways through the masses. Numbers are floating-point numbers. The functions `Float.sin`, `Float.cos`, `Float.atan2`, `Float.exp` and `Float.pow` come
from the system library, so
two systems can differ in the last digits. On one system, equal seeds give equal flights. -/

namespace Gamelib
open Blockout (Vec Frame)

namespace Airframe

/-- Standard gravity in m/s². -/
def gravity : Float := 9.80665
/-- The density of the air at sea level on a standard day in kg/m³. -/
def seaDensity : Float := 1.225
/-- One degree in radians. -/
def rad : Float := 0.017453292519943295
/-- The number of the range that is nearest to `x`. -/
def clamp (low high x : Float) : Float := if x < low then low else if high < x then high else x
/-- The direction on the ground for a compass course: 0 is north, the second axis, and 90 is east, the first axis. -/
def course (degrees : Float) : Vec := ⟨(degrees*rad).sin,(degrees*rad).cos,0⟩
/-- The compass course of a direction, from 0 up to 360. -/
def courseOf (v : Vec) : Float := let a := v.x.atan2 v.y/rad; if a < 0 then a+360 else a
/-- The turn from course `a` to course `b`, from -180 to 180. A positive turn goes to the right. -/
def turnTo (a b : Float) : Float := let d := b-a; d-360*(d/360).round

/-- What the pilot moves. `roll` is positive to the right, `pitch` is positive for the nose up and `yaw` is positive for the nose to the right. These three and `trim` run from -1 to 1, and the
others from 0 to 1. -/
structure Stick where
  roll : Float := 0
  pitch : Float := 0
  yaw : Float := 0
  trim : Float := 0
  throttle : Float := 0
  flaps : Float := 0
  brake : Float := 0
  gear : Bool := true
  /-- Heat for the probe of the airspeed and, if the aircraft has it, for the wings. -/
  heat : Bool := false
  deriving Repr, BEq, Inhabited

/-- The parts of a stick that move a surface. -/
inductive Axis where
  | roll | pitch | yaw | flaps
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A part of a surface that moves: an aileron, an elevator, a rudder or a flap. All numbers belong to the full deflection. `shift` adds degrees to the angle of the surface, `early` lowers the
angle of the stall and `drag` adds to the drag coefficient. -/
structure Device where
  axis : Axis
  shift : Float
  early : Float := 0
  drag : Float := 0
  deriving Repr, BEq, Inhabited

/-- One lifting surface. `normal` is the direction of its lift for flow from the front. The lift coefficient is `slope` times the angle in radians up to `stall` degrees. In the next `fade`
degrees it falls to that of a flat plate. -/
structure Surface where
  name : String
  at_ : Vec
  normal : Vec := ⟨0,0,1⟩
  area : Float
  slope : Float := 5
  /-- The angle at which the surface stands to the body, with its camber, in degrees. -/
  rest : Float := 0
  stall : Float := 15
  fade : Float := 6
  drag : Float := 0.008
  /-- The drag coefficient of the lift is `induced` times the square of the lift coefficient. A wing alone has `1/(π·e·A)` with the aspect ratio `A`. -/
  induced : Float := 0.05
  devices : List Device := []
  /-- The part of the slipstream that meets the surface. -/
  washed : Float := 0
  /-- Degrees that the angle falls for each unit of the mean lift coefficient of the surfaces before it in the list. Use it for a tail behind a wing. -/
  downwash : Float := 0
  /-- It belongs to the wing: ice, ground effect, the mean lift coefficient and the formulas use it. -/
  wing : Bool := true
  deriving Repr, BEq, Inhabited

/-- One engine with a propeller. `power` is in watts at sea level. `critical` is the height up to which a compressor keeps the power. -/
structure Motor where
  at_ : Vec := ⟨1.5,0,0⟩
  power : Float
  critical : Float := 0
  /-- The diameter of the propeller in meters, and the turns per minute at full power. -/
  disk : Float := 1.9
  rpm : Float := 2500
  /-- The part of the power that the ideal propeller gets. -/
  efficiency : Float := 0.8
  /-- A fixed propeller is best at `best` m/s and loses `loss` times the square of the relative distance from this speed. A propeller that turns its blades has the loss 0. -/
  best : Float := 50
  loss : Float := 0
  /-- Fuel in kilograms for each joule. An old piston engine needs about 9e-8. -/
  burn : Float := 9e-8
  deriving Repr, BEq, Inhabited

/-- One wheel with its spring. `at_` is the lowest point without load. -/
structure Wheel where
  at_ : Vec
  spring : Float := 60000
  damper : Float := 6000
  brakes : Bool := false
  steers : Bool := false
  deriving Repr, BEq, Inhabited

/-- A mass at a place, such as a pilot, a bag or a full tank. -/
structure Weight where
  name : String := "load"
  at_ : Vec := {}
  mass : Float
  deriving Repr, BEq, Inhabited

end Airframe

/-- A rigid aircraft. -/
structure Airframe where
  name : String
  /-- The empty mass, its center and its moments of inertia in kg·m² for roll, pitch and yaw. -/
  empty : Airframe.Weight
  inertia : Vec
  surfaces : Array Airframe.Surface
  motors : Array Airframe.Motor
  /-- The place of the tanks. `mass` is the fuel that they hold. -/
  tank : Airframe.Weight
  /-- The place of the load. `mass` is the greatest load. -/
  hold : Airframe.Weight
  /-- The greatest mass at the start. -/
  heaviest : Float
  /-- The allowed places of the center of mass along the body, from the back to the front. -/
  center : Float × Float
  wheels : Array Airframe.Wheel
  /-- Points that must not touch the ground: the nose, the tail and the tips of the wings. -/
  frail : Array Vec := #[]
  /-- The drag area of the body from the front, the drag area of the wheels, and the drag area from the side, in m². -/
  body : Float := 0.2
  legs : Float := 0.1
  flank : Float := 2
  retracts : Bool := false
  span : Float := 10
  /-- Degrees that the slipstream turns the flow at the fin at zero speed and full power. A positive number pushes the nose to the left. -/
  swirl : Float := 0
  /-- The greatest and the least load factor, and the greatest indicated speed in m/s. -/
  strength : Float × Float := (3.8,-1.5)
  never : Float := 90
  /-- The greatest sinking speed at the touch of the ground in m/s. -/
  sturdy : Float := 3.5
  /-- Ice that the heat of the wing removes in millimeters per second. Zero stands for a wing without heat. -/
  boots : Float := 0
  /-- The probe of the airspeed has heat. -/
  probe : Bool := false
  deriving Repr, BEq, Inhabited

namespace Airframe
variable (a : Airframe)

/-- Mass, center and moments of inertia with fuel and load. -/
structure Mass where
  mass : Float := 1
  center : Vec := {}
  inertia : Vec := ⟨1,1,1⟩
  deriving Repr, BEq, Inhabited

/-- Add the masses. Fuel and load are points. -/
def massWith (fuel load : Float) : Mass :=
  let l := [a.empty,{a.tank with mass := fuel},{a.hold with mass := load}]
  let m := l.foldl (fun s w => s+w.mass) 0
  let c := (l.foldl (fun s w => s+w.at_.scale w.mass) ({} : Vec)).scale (1/m)
  let i := l.foldl (fun s w => let d := w.at_-c; s + (⟨d.y*d.y+d.z*d.z,d.x*d.x+d.z*d.z,d.x*d.x+d.y*d.y⟩ : Vec).scale w.mass) a.inertia
  ⟨m,c,i⟩

/-- The surfaces that carry the aircraft. -/
def wings : Array Surface := a.surfaces.filter (·.wing)
/-- The area of the wings in square meters. -/
def wingArea : Float := a.wings.foldl (fun s w => s+w.area) 0
/-- The square of the span over the area. -/
def aspect : Float := a.span*a.span/a.wingArea
/-- The power of all engines at sea level in watts. -/
def fullPower : Float := a.motors.foldl (fun s m => s+m.power) 0

/-- The amount of each axis for a device. -/
@[inline] def Stick.of (s : Stick) : Axis → Float
  | .roll => s.roll
  | .pitch => clamp (-1) 1 (s.pitch+s.trim)
  | .yaw => s.yaw
  | .flaps => s.flaps

/-- The change of the angle, the change of the stall angle and the drag of all devices. -/
@[inline] def Surface.moved (w : Surface) (s : Stick) : Float × Float × Float :=
  w.devices.foldl (init := (0,0,0)) fun (x,e,d) v => let k := s.of v.axis; (x+k*v.shift,e+k*v.early,d+k.abs*v.drag)

/-- The coefficients of lift and drag. `angle` is the angle of the flow to the body in degrees. `shift` and `early` come from the devices, and `rough` lowers the stall angle for ice. The last
number is the part of the flow that has left the surface, from 0 to 1. -/
def Surface.coefficients (w : Surface) (angle shift early : Float) (rough : Float := 0) (near : Float := 1) : Float × Float × Float :=
  let full := angle + w.rest + shift
  -- Lift grows up to this angle of the flow. A device that moves lift also moves the stall.
  let past := (angle+w.rest).abs - (w.stall-early-rough)
  let part := if past ≤ 0 then 0 else if w.fade ≤ past then 1 else past/w.fade
  let lift := w.slope*full*rad
  if part == 0 then (lift,w.drag + w.induced*near*lift*lift,0) else
  let s := (full*rad).sin
  let c := (full*rad).cos
  let plate := 2*s*s.abs*c
  let l := (1-part)*lift + part*plate
  (l,w.drag + (1-part)*w.induced*near*lift*lift + part*2*s*s,part)

/-- Faults in the data that would make each flight useless. -/
def issues : List String :=
  let bad (c : Bool) (s : String) := if c then [s] else []
  let m := a.massWith a.tank.mass a.hold.mass
  let clean (l : List Float) := l.all fun x => 0 < x && x < 1e12
  bad (!clean ([a.empty.mass,a.heaviest,a.span,a.never,a.sturdy,a.inertia.x,a.inertia.y,a.inertia.z] ++ a.surfaces.toList.map (·.area) ++ a.surfaces.toList.map (·.slope) ++
    a.surfaces.toList.map (·.fade) ++ a.motors.toList.map (·.power) ++ a.motors.toList.map (·.disk)))
    "masses, areas, slopes, power and speeds must be positive numbers" ++
  bad a.wings.isEmpty "no surface belongs to the wing" ++
  bad (a.wheels.size < 3) "three wheels are the least number" ++
  bad (a.surfaces.any fun w => 0.001 < (w.normal.length-1).abs) "a normal has not the length one" ++
  -- The formulas of `Numbers` need a peak of the lift at the stall angle.
  (a.surfaces.toList.filterMap fun w => let (top,_,_) := w.coefficients (w.stall-w.rest) 0 0; let (next,_,_) := w.coefficients (w.stall-w.rest+w.fade/4) 0 0
    if top ≤ next then some s!"the lift of '{w.name}' does not fall after the stall" else none) ++
  bad (a.heaviest < a.empty.mass) "the empty aircraft is too heavy" ++
  bad (a.heaviest < m.mass) "full tanks and a full hold are too heavy, so the player must choose" ++
  ([(0,0),(a.tank.mass,0),(0,a.hold.mass),(a.tank.mass,a.hold.mass)].filterMap fun (f,l) => let x := (a.massWith f l).center.x
    if x < a.center.1 || a.center.2 < x then some s!"the center of mass is at {x} with {f} kg fuel and {l} kg load" else none) ++
  (["pitch","roll","yaw"].zip [Axis.pitch,.roll,.yaw]).filterMap fun (n,x) => if a.surfaces.any (·.devices.any (·.axis == x)) then none else some s!"nothing moves the axis of {n}"

/-- Faults that stop a flight. A hold and a tank that are too much together are a choice of the player and no fault. -/
def faults : List String := a.issues.filter fun s => !s.startsWith "full tanks"

/-- The numbers of a usual aircraft: one straight wing in front, a tail behind it and wheels below. `Layout.build` places the surfaces. -/
structure Layout where
  name : String
  /-- The empty mass, the greatest mass at the start, the fuel and the load in kilograms. -/
  empty : Float
  heaviest : Float
  fuel : Float
  load : Float
  /-- The span in meters and the area of the wing in m². -/
  span : Float
  area : Float
  /-- The angle at which the wing loses its flow, and the degrees that full flaps add to the angle of the inner wing. -/
  stall : Float := 15
  flaps : Float := 8
  /-- The outer wing stands at an angle that is smaller by these degrees, so the inner wing loses its flow first. -/
  twist : Float := 2
  /-- The angle of the wings above the horizon, which rolls a slipping aircraft level again. -/
  dihedral : Float := 4
  /-- The part of the ideal lift distribution that the wing reaches. -/
  oswald : Float := 0.8
  /-- The distance from the wing to the tail in meters, the areas of the tail and of the fin in m². -/
  arm : Float
  tail : Float
  fin : Float
  /-- The full change of angle by the ailerons, the elevator and the rudder, in degrees. -/
  aileron : Float := 6
  elevator : Float := 15
  rudder : Float := 15
  /-- The center of mass of the empty aircraft, of the fuel and of the load, in meters in front of the center of the wing. -/
  center : Float := 0.05
  fuelAt : Float := 0
  loadAt : Float := -0.1
  /-- The drag areas of the body, of the wheels and from the side in m². -/
  body : Float := 0.2
  legs : Float := 0.1
  flank : Float := 2
  motors : Array Motor
  swirl : Float := 0
  retracts : Bool := false
  /-- The third wheel is at the tail, so the nose points up on the ground and the aircraft likes to turn around when it rolls. -/
  tailwheel : Bool := false
  strength : Float × Float := (3.8,-1.5)
  never : Float := 90
  sturdy : Float := 3.5
  boots : Float := 0
  probe : Bool := false
  deriving Repr, BEq, Inhabited

/-- Place the surfaces, the wheels and the frail points of a usual aircraft. The moments of inertia come from the size and the empty mass. -/
def Layout.build (l : Layout) : Airframe :=
  let ratio := l.span*l.span/l.area
  let slope := 6.283185307179586*ratio/(ratio+2.5)
  let induced := 1/(3.141592653589793*l.oswald*ratio)
  let (s,c) := ((l.dihedral*rad).sin,(l.dihedral*rad).cos)
  let long := 1.6*l.arm
  let wing (side : Float) (outer : Bool) : Surface := {
    name := (if outer then "outer" else "inner") ++ if side < 0 then " right" else " left",at_ := ⟨0,side*l.span*(if outer then 0.37 else 0.15),l.span*(if outer then 0.37 else 0.15)*s/c⟩
    normal := ⟨0,-side*s,c⟩
    area := l.area*(if outer then 0.21 else 0.29),slope,rest := if outer then 2-l.twist else 2,stall := l.stall,induced
    devices := if outer then [⟨.roll,side*l.aileron,l.aileron/4*side,0.004⟩] else [⟨.flaps,l.flaps,l.flaps/5,0.05⟩]}
  let low := 0.16*long
  let far := 0.45*long
  {name := l.name,empty := {name := "empty",at_ := ⟨l.center,0,0⟩,mass := l.empty}
   inertia := ⟨l.empty*(0.125*l.span)*(0.125*l.span),l.empty*(0.19*long)*(0.19*long),l.empty*(0.0975*(l.span+long))*(0.0975*(l.span+long))⟩
   surfaces := #[wing 1 false,wing (-1) false,wing 1 true,wing (-1) true,
    {name := "tail",at_ := ⟨-l.arm,0,0⟩,area := l.tail,slope := 4,stall := 16,induced := 0.08,rest := -1,devices := [⟨.pitch,-l.elevator,0,0.01⟩]
     washed := 0.6,downwash := 2/(3.141592653589793*ratio)/rad,wing := false},
    {name := "fin",at_ := ⟨-l.arm,0,0.08*long⟩,normal := ⟨0,1,0⟩,area := l.fin,slope := 3,stall := 18,induced := 0.12,devices := [⟨.yaw,l.rudder,0,0.01⟩],washed := 0.6,wing := false}]
   motors := l.motors,tank := {name := "fuel",at_ := ⟨l.fuelAt,0,0⟩,mass := l.fuel},hold := {name := "load",at_ := ⟨l.loadAt,0,0⟩,mass := l.load},heaviest := l.heaviest
   center := (-0.09*l.arm*l.tail/l.area*5,0.25*l.area/l.span)
   wheels :=
    let k := l.heaviest*gravity
    let main (x side : Float) : Wheel := {at_ := ⟨x,side*0.11*l.span,-low⟩,spring := k*5,damper := k*0.6,brakes := true}
    if l.tailwheel then #[main (0.09*long) 1,main (0.09*long) (-1),{at_ := ⟨-0.95*l.arm,0,-low*0.25⟩,spring := k*2.5,damper := k*0.3,steers := true}]
    else #[main (-0.05*long) 1,main (-0.05*long) (-1),{at_ := ⟨0.2*long,0,-low⟩,spring := k*2.5,damper := k*0.3,steers := true}]
   frail := #[⟨far*0.7,0,-low*0.35⟩,⟨-l.arm,0,-low*0.12⟩,⟨0,l.span/2,l.span/2*s/c-0.1⟩,⟨0,-l.span/2,l.span/2*s/c-0.1⟩,⟨0,0,-low*0.45⟩]
   body := l.body,legs := l.legs,flank := l.flank,retracts := l.retracts,span := l.span,swirl := l.swirl,strength := l.strength,never := l.never,sturdy := l.sturdy,boots := l.boots,probe := l.probe}

end Airframe
end Gamelib
