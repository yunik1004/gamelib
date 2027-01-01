import Gamelib.Physics.Chassis.Tire

/-! The numbers of a car, the setup sheet of the player and closed formulas for both.

The formulas give the distance of a full brake, the speed in a steady corner, the top speed, the load that moves between the tires and the understeer gradient. They need no simulation, so use
them for a first plan and as a test of `Rig.step`.

Limits: the springs act straight up at each wheel, and the roll axis lies on the ground. There is no mass of the wheels, no camber and no play in the steering. The front wheels steer by the same
angle. -/

namespace Gamelib.Chassis

/-- The fall in m/s². -/
def gravity : Float := 9.81
/-- Half of the mass of a cubic meter of air. -/
def air : Float := 0.6
/-- Half of a full turn in radians. -/
def pi : Float := 3.141592653589793

/-- `torque` lists pairs of engine speed in turns per minute and torque in Nm at full gas. Between two pairs the torque changes evenly. Without gas the engine brakes with `drag` Nm at the speed
`limit`, above which it gives no torque. `burn` is the fuel in kilograms for each megajoule. The engine burns fuel for 4 kW more than its work at all times. -/
structure Engine where
  torque : List (Float × Float)
  idle : Float := 1200
  limit : Float := 7000
  drag : Float := 50
  inertia : Float := 0.12
  burn : Float := 0.075
  deriving Repr, BEq, Inhabited

/-- `gears` holds the ratios from the first gear on. A change of the gear takes `shift` seconds without drive. The clutch carries `clutch` Nm. `front` is the part of the drive at the front axle,
so zero is rear drive. The differential of each axle holds its wheels together
with `preload` Nm and with the part `lock` of the torque. Zero for both is an open one. -/
structure Gearbox where
  gears : List Float
  final : Float := 4
  shift : Float := 0.15
  clutch : Float := 600
  front : Float := 0
  preload : Float := 30
  lock : Float := 0.3
  deriving Repr, BEq, Inhabited

/-- An axle: the distance between the wheels, and for each wheel the spring in N/m and the damper in N s/m. The roll bar adds `bar` N/m for a difference between both sides. -/
structure Axle where
  track : Float := 1.55
  spring : Float := 60000
  damper : Float := 5000
  bar : Float := 20000
  deriving Repr, BEq, Inhabited

/-- `torque` is the torque of a full brake for all wheels together, and `front` the part of the front axle. A brake holds `heat` kJ for each degree and loses the part `cool` of its heat in each
second at 100 km/h. Above `fade` degrees it loses torque, and `gone` degrees later one half is left. -/
structure Brakes where
  torque : Float := 7000
  front : Float := 0.72
  heat : Float := 4
  cool : Float := 0.008
  fade : Float := 600
  gone : Float := 300
  deriving Repr, BEq, Inhabited

/-- `drag` and `down` are the areas in square meters that the air pushes on. `front` is the part of the downforce at the front axle. Right behind another car the drag falls by the part `tow` and
the downforce by the part `wake`. Both effects halve at a distance of `reach` meters. -/
structure Aero where
  drag : Float := 0.8
  down : Float := 0.5
  front : Float := 0.42
  tow : Float := 0.35
  wake : Float := 0.2
  reach : Float := 12
  deriving Repr, BEq, Inhabited

/-- A car without fuel. `front` is the part of the weight on the front axle, `height` the height of the center of mass. `yaw`, `pitch` and `roll` are the inertias in kg m². `spin` is the inertia
of one wheel. `lock` is the greatest steering angle in degrees. -/
structure Car where
  name : String
  mass : Float := 1100
  front : Float := 0.48
  base : Float := 2.5
  height : Float := 0.45
  yaw : Float := 1500
  pitch : Float := 1400
  roll : Float := 400
  radius : Float := 0.32
  spin : Float := 1.2
  lock : Float := 28
  rolling : Float := 0.013
  width : Float := 1.8
  length : Float := 4.3
  tank : Float := 60
  engine : Engine
  box : Gearbox
  fore : Axle := {bar := 30000}
  rear : Axle := {bar := 10000}
  brakes : Brakes := {}
  aero : Aero := {}
  deriving Repr, BEq, Inhabited

/-- What a player changes on a car. A step of a wing adds `wingDown` and `wingDrag`, and its place moves the balance. All other fields are percent of the number of the car, apart from the balance
of the brakes and the lock, which add percent points. `duct` opens the brake cooling: each step cools ten percent
more and costs half a percent of drag. -/
structure Setup where
  wingFront : Int := 0
  wingRear : Int := 0
  springFront : Int := 100
  springRear : Int := 100
  damper : Int := 100
  barFront : Int := 100
  barRear : Int := 100
  balance : Int := 0
  final : Int := 100
  lock : Int := 0
  duct : Int := 0
  deriving Repr, BEq, DecidableEq, Inhabited

/-- What one step of a wing does, in square meters of downforce and drag. -/
structure Wings where
  down : Float := 0.06
  drag : Float := 0.012
  deriving Repr, BEq, Inhabited

/-- The torque in Nm at full gas for an engine speed. Outside of the table the nearest entry counts, and above the limit there is none. -/
def Engine.at_ (e : Engine) (rpm : Float) : Float :=
  if e.limit < rpm then 0 else
  let rec go : List (Float × Float) → Float
    | [] => 0
    | [(_,t)] => t
    | (a,t) :: (b,u) :: rest => if rpm ≤ a then t else if rpm ≤ b then t+(u-t)*(rpm-a)/max 1e-6 (b-a) else go ((b,u) :: rest)
  go e.torque
/-- The stiffness of an axle against roll in Nm for each radian. -/
def Axle.stiff (a : Axle) : Float := (a.spring+2*a.bar)*a.track*a.track/2

namespace Car
variable (c : Car)

/-- The car with a setup sheet. -/
def tuned (s : Setup) (w : Wings := {}) : Car :=
  let part (n : Int) (x : Float) := x*n.real/100
  let axle (a : Axle) (spring bar : Int) : Axle := {a with spring := part spring a.spring, damper := part s.damper a.damper, bar := part bar a.bar}
  let (front,rear) := (c.aero.front*c.aero.down+s.wingFront.real*w.down,(1-c.aero.front)*c.aero.down+s.wingRear.real*w.down)
  {c with
    fore := axle c.fore s.springFront s.barFront, rear := axle c.rear s.springRear s.barRear
    brakes := {c.brakes with front := c.brakes.front+s.balance.real/100, cool := c.brakes.cool*(1+s.duct.real/10)}
    box := {c.box with final := part s.final c.box.final, lock := max 0 (c.box.lock+s.lock.real/100)}
    aero := {c.aero with
      down := front+rear, front := if front+rear ≤ 0 then c.aero.front else front/(front+rear)
      drag := (c.aero.drag+(s.wingFront+s.wingRear).real*w.drag)*(1+s.duct.real/200)}}

/-- Meters from the center of mass to the front axle and to the rear axle. -/
def nose : Float := c.base*(1-c.front)
/-- The distance from the center of mass to the rear axle in meters. -/
def tail : Float := c.base*c.front

/-- The engine speed in turns per minute for a speed in a gear without slip. -/
def rpm (speed ratio : Float) : Float := speed/c.radius*ratio*c.box.final*30/pi
/-- The push of the engine in newtons at a speed, in the best gear. -/
def push (speed : Float) : Float := (c.box.gears.map fun g => if c.engine.limit < c.rpm speed g then 0 else c.engine.at_ (max c.engine.idle (c.rpm speed g))*g*c.box.final/c.radius).foldl max 0
/-- The greatest power in watts, from 200 points of the table. -/
def power : Float := (List.range 201).foldl (fun m i => let n := c.engine.limit*i.real/200; max m (c.engine.at_ n*n*pi/30)) 0

/-! ## Formulas -/

/-- Meters of a full brake from a speed with a constant friction, where all tires brake at their limit. The air helps with drag and downforce. -/
def stopping (friction speed : Float) (fuel : Float := 0) : Float :=
  let m := c.mass+fuel
  let k := air*(friction*c.aero.down+c.aero.drag)
  let g := friction*gravity*m
  if k ≤ 0 then speed*speed*m/(2*g) else m/(2*k)*(1+k*speed*speed/g).log
/-- The part of the brake torque at the front axle with which both axles reach their limit together. -/
def ideal (friction : Float) : Float := c.front+friction*c.height/c.base
/-- The slowdown in m/s² at which the first axle locks. `Car.ideal` gives the balance without a loss, and then it is the friction times the gravity. -/
def firstLock (friction : Float) : Float :=
  let (p,k) := (c.brakes.front,friction*c.height/c.base)
  let axle (part weight : Float) := if part ≤ 1e-6 then 1e9 else friction*gravity*weight/part
  min (friction*gravity) (min (axle (p-k) c.front) (axle (1-p+k) (1-c.front)))
/-- The speed of a steady corner with a constant friction. With enough downforce there is no limit, and the answer is infinite. -/
def cornering (friction radius : Float) (fuel : Float := 0) : Float :=
  let m := c.mass+fuel
  let left := 1-friction*air*c.aero.down*radius/m
  if left ≤ 0 then 1/0 else (friction*gravity*radius/left).sqrt
/-- The top speed in m/s: the greatest speed at which the push of the engine still pays for drag and rolling. The gears can limit it. -/
def top (fuel : Float := 0) (tow : Float := 1) : Float := Id.run do
  let left (v : Float) := c.push v-air*c.aero.drag*tow*v*v-c.rolling*((c.mass+fuel)*gravity+air*c.aero.down*v*v)
  -- The push has steps, so look from above for the last speed with a rest.
  let mut hi := 150.0
  while 0 < hi && left hi < 0 do hi := hi-0.5
  let mut lo := hi
  hi := hi+0.5
  for _ in [0:30] do
    let m := (lo+hi)/2
    if 0 ≤ left m then lo := m else hi := m
  return lo
/-- The top speed that the power alone allows, without rolling. -/
def topByPower : Float := (c.power/(air*c.aero.drag)).cbrt
/-- The load in newtons that moves from the rear axle to the front one when the car brakes with `slow` m/s². -/
def dive (slow : Float) (fuel : Float := 0) : Float := (c.mass+fuel)*slow*c.height/c.base
/-- The load in newtons that moves from the inner to the outer wheel of the front axle and of the rear axle, in a corner with `side` m/s². -/
def shift (side : Float) (fuel : Float := 0) : Float × Float :=
  let moment := (c.mass+fuel)*side*c.height
  let all := c.fore.stiff+c.rear.stiff
  (moment*c.fore.stiff/all/c.fore.track,moment*c.rear.stiff/all/c.rear.track)
/-- The understeer gradient in degrees of steering for each m/s² of side acceleration, for small slip and without load transfer. A positive car needs more steering at a higher speed. The tires are
warm and new. -/
def understeer (tire : Compound) : Float :=
  let w := c.mass*gravity
  let stiff (part : Float) := let load := w*part/2; 2*tire.stiffness load tire.best 0 0
  (c.front*c.mass/stiff c.front-(1-c.front)*c.mass/stiff (1-c.front))*180/pi
/-- The steering angle in degrees that holds a corner at a speed, for small slip. -/
def steering (tire : Compound) (radius speed : Float) : Float := c.base/radius*180/pi+c.understeer tire*speed*speed/radius

/-- Faults in the numbers. -/
def issues : List String :=
  let pos (n : String) (x : Float) := if 0 < x && x.isFinite then [] else [s!"{c.name}: {n} must be positive"]
  let part (n : String) (x : Float) := if 0 ≤ x && x ≤ 1 then [] else [s!"{c.name}: {n} must lie between 0 and 1"]
  let rises (l : List Float) := (l.zip l.tail).all fun (a,b) => a < b
  pos "mass" c.mass ++ pos "base" c.base ++ pos "height" c.height ++ pos "yaw" c.yaw ++ pos "pitch" c.pitch ++ pos "roll" c.roll ++ pos "radius" c.radius ++ pos "spin" c.spin ++
    pos "front track" c.fore.track ++ pos "rear track" c.rear.track ++ pos "front spring" c.fore.spring ++ pos "rear spring" c.rear.spring ++ pos "brake torque" c.brakes.torque ++
      pos "brake heat" c.brakes.heat ++
    pos "final ratio" c.box.final ++ pos "clutch" c.box.clutch ++ pos "tank" c.tank ++ pos "drag" c.aero.drag ++ pos "engine inertia" c.engine.inertia ++
    part "weight in front" c.front ++ part "brake in front" c.brakes.front ++ part "drive in front" c.box.front ++ part "tow" c.aero.tow ++ part "wake" c.aero.wake ++
    (if c.box.gears.isEmpty || !c.box.gears.all (0 < ·) || !rises c.box.gears.reverse then [s!"{c.name}: the ratios must fall from gear to gear"] else []) ++
    (if c.engine.torque.isEmpty || !rises (c.engine.torque.map (·.1)) then [s!"{c.name}: the torque table must rise in speed"] else []) ++
    -- At 1.5 times the gravity, the rear axle and the inner wheels must stay on the road.
    if 1.5*c.height/c.base < 1-c.front && 3*c.height < min c.fore.track c.rear.track then [] else [s!"{c.name}: the car tips over"]
end Car
end Gamelib.Chassis
