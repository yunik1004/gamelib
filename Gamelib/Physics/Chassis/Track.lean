import Gamelib.Physics.Chassis.Motion
import Gamelib.Simulation.Racing.Course

/-! A race course from `Gamelib.Simulation.Racing.Course` with real ground: curbs, grass, bumps, slopes, banks and water that dries on the line.

`Track.of` reads the road once for each meter. `Track.ease` turns the racing line of `Road.Lane.racing` into a line with small bends, which a car with inertia can follow. `Track.pace` gives the
greatest speed for each meter and an estimate of the time of a round without a simulation. `Track.move` moves a car
for one step.

Limits: the place of a car is its distance on the middle line and its offset to the left. Bumps are waves with one length for each ground. Shortcuts and boxes of the course do not count. The
estimate treats the car as one tire with a load, so it is too fast by some percent, but it orders cars and setups in a small part of
a second. -/

namespace Gamelib.Chassis
open Gamelib.Racing (Course)

/-- A kind of ground. `grip` multiplies the friction of the tires, `drag` is more rolling resistance, and bumps are `bump` meters high and `wave` meters long. -/
structure Surface where
  grip : Float := 1
  drag : Float := 0
  bump : Float := 0.002
  wave : Float := 9
  deriving Repr, BEq, Inhabited

/-- The way through the pits. It leaves the road `enter` meters before the line and returns `leave` meters after it. The limit is `speed` m/s. -/
structure Pit where
  enter : Float := 150
  leave : Float := 150
  speed : Float := 20
  deriving Repr, BEq, Inhabited

/-- The ground of a course. Pieces with a tag in `kinds` have that ground, and all other pieces have `road`. A curb of `curbWidth` meters lies beside the road, then comes `beside`, and a wall
stands `wall` meters from the edge of the road. -/
structure Land where
  road : Surface := {}
  kinds : List (String × Surface) := []
  curb : Surface := {grip := 0.95, bump := 0.008, wave := 2.5}
  curbWidth : Float := 1
  beside : Surface := {grip := 0.55, drag := 0.12, bump := 0.012, wave := 7}
  wall : Float := 9
  pit : Pit := {}
  deriving Repr, Inhabited

/-- A course with one number for each mark. Marks are `unit` meters apart, which is about one meter. `line` is the offset of the racing line, `slant` its change for each meter and `curl` its bend. -/
structure Track where
  course : Course
  land : Land
  length : Float
  unit : Float
  bend : FloatArray
  width : FloatArray
  slope : FloatArray
  bank : FloatArray
  grip : FloatArray
  drag : FloatArray
  bump : FloatArray
  wave : FloatArray
  line : FloatArray
  slant : FloatArray
  curl : FloatArray
  deriving Inhabited

/-- Read a list of marks at a distance. The distance must lie between zero and the length of the course. -/
@[inline] def Track.read (t : Track) (a : FloatArray) (s : Float) : Float :=
  let x := s/t.unit
  let i := x.toUInt64.toNat
  if h : i < a.size then a.get i h else a.get! 0
/-- Read a list of marks and mix the two nearest ones. -/
@[inline] def Track.blend (t : Track) (a : FloatArray) (s : Float) : Float :=
  let x := s/t.unit
  let i := x.toUInt64
  let p := x-i.toFloat
  let i := i.toNat
  let n := a.size
  let i := if i < n then i else i-n
  let j := if i+1 < n then i+1 else 0
  a.get! i*(1-p)+a.get! j*p
/-- The same place between zero and the length. -/
@[inline] def Track.fit (t : Track) (s : Float) : Float := if s < 0 then s+t.length else if t.length ≤ s then s-t.length else s

namespace Track

/-- A line with small bends near the line `start`, with one offset for each meter. Each round moves all nodes, which are five meters apart, toward the smallest sum of the squares of the bends.
The line keeps `free` meters to the edge. -/
def ease (c : Course) (start : Array Float) (free : Float := 1) (rounds : Nat := 1500) : Array Float := Id.run do
  let n := c.main.meters
  let m := max 8 (n/5)
  let h := c.main.length/m.real
  let pose := (Array.range m).map fun i => c.main.at_ (i.real*h)
  let bend : FloatArray := ⟨pose.map (·.bend)⟩
  let room : FloatArray := ⟨pose.map fun p => max 0 (p.width/2-free)⟩
  let mut d : FloatArray := ⟨(Array.range m).map fun i => start[(i.real*h).toUInt64.toNat]?.getD 0⟩
  let get (a : FloatArray) (i : Nat) : Float := a.get! (i%m)
  let curl (d : FloatArray) (i : Nat) : Float := let k := get bend i; let y := get d i; k*(1+k*y)+(get d (i+m-1)-2*y+get d (i+1))/(h*h)
  for _ in [0:rounds] do
    for i in [0:m] do
      let slope := curl d (i+m-1)-2*curl d i+curl d (i+1)
      let r := room.get! i
      d := d.set! i (max (-r) (min r (d.get! i-slope*h*h/6*1.6)))
  return (Array.range n).map fun i =>
    let x := i.real/h
    let k := x.toUInt64.toNat
    let p := x-k.real
    get d k*(1-p)+get d (k+1)*p

/-- The mean of each entry of a closed list and its neighbors up to `reach` places away. -/
def soft (a : Array Float) (reach : Nat := 4) : Array Float :=
  let n := a.size
  (Array.range n).map fun i => ((List.range (2*reach+1)).map fun j => a[(i+n+j-reach)%n]?.getD 0).sum/(2*reach+1).real

/-- Read a course. The line is the racing line after `ease`. -/
def of (c : Course) (land : Land := {}) (free : Float := 1.2) : Track :=
  let n := c.main.meters
  let unit := c.main.length/n.real
  let poses := (Array.range n).map fun i => c.main.at_ (i.real*unit)
  let kind (p : Road.Pose) := (land.kinds.lookup p.tag).getD land.road
  let line := ease c c.best free
  let slant := (Array.range n).map fun i => ((line[(i+2)%n]?.getD 0)-(line[(i+n-2)%n]?.getD 0))/(4*unit)
  { course := c, land, length := c.main.length, unit
    bend := ⟨poses.map (·.bend)⟩, width := ⟨poses.map (·.width)⟩, slope := ⟨soft (poses.map (·.slope)) 10⟩, bank := ⟨soft (poses.map fun p => p.bank*pi/180) 10⟩
    grip := ⟨poses.map fun p => (kind p).grip⟩, drag := ⟨poses.map fun p => (kind p).drag⟩, bump := ⟨poses.map fun p => (kind p).bump⟩, wave := ⟨poses.map fun p => (kind p).wave⟩
    line := ⟨line⟩, slant := ⟨soft slant⟩, curl := ⟨soft (c.main.bends line) 5⟩ }

variable (t : Track)

/-! ## Water -/

/-- Water in cells. A cell is about 25 meters long and a fifth of the road wide. The number lies between zero for a dry road and one for a road under water. -/
abbrev Water := FloatArray
/-- The number of cells of water along the road, one for about 25 meters. -/
def cells : Nat := max 1 (t.length/25).toUInt64.toNat
/-- The same water everywhere. -/
def flood (water : Float) : Water := ⟨Array.replicate (5*t.cells) water⟩
/-- The number of the cell at a place. -/
@[inline] def cell (s d : Float) : Nat :=
  let w := t.read t.width s
  let k := min (t.cells-1) (s/t.length*t.cells.real).toUInt64.toNat
  5*k+min 4 (max 0 ((d/w+0.5)*5)).toUInt64.toNat
/-- `rain` adds water in each second, and the sun takes the part `dry` of it away. Without rain, 0.0005 more dries in each second. -/
def weather (w : Water) (rain dry time : Float) : Water := ⟨w.data.map fun x => max 0 (min 1 (x+rain*time-(dry*x+0.0005*(if rain ≤ 0 then 1 else 0))*time))⟩
/-- A car that drives over a cell pushes the part `part` of the water away. -/
def swept (w : Water) (s d : Float) (part : Float := 0.02) : Water := let i := t.cell s d; w.set! i (w.get! i*(1-part))
/-- The mean water on the racing line. -/
def onLine (w : Water) : Float := ((List.range t.cells).map fun k => let s := (k.real+0.5)*t.length/t.cells.real; w.get! (t.cell s (t.read t.line s))).sum/t.cells.real

/-! ## One step -/

/-- A car on a course: `s` meters after the line, `d` meters to the left of the middle and `turn` radians against the direction of the road. `round` counts the rounds, `wide` counts the seconds
with four wheels beside the road, and `hits` the touches of the wall. -/
structure Ride where
  s : Float := 0
  d : Float := 0
  turn : Float := 0
  round : Nat := 0
  car : State := {}
  wide : Float := 0
  hits : Nat := 0
  /-- Seconds below 3 m/s or with a turn of more than 1.5 radians, and how often helpers put the car back on the road. -/
  stuck : Float := 0
  rescues : Nat := 0
  deriving Repr, Inhabited

/-- The ground below one wheel. -/
@[inline] def ground (w : Water) (s d ahead u : Float) : Ground :=
  let half := t.read t.width s/2
  let out := d.abs-half
  let l := t.land
  let on := out ≤ 0
  let k := if out ≤ l.curbWidth then l.curb else l.beside
  let grip := if on then t.read t.grip s else k.grip
  let drag := if on then t.read t.drag s else k.drag
  let bump := if on then t.read t.bump s else k.bump
  let wave := if on then t.read t.wave s else k.wave
  -- The left side and the right side of the car meet other parts of the wave.
  let x := 2*pi/wave*(s+ahead+3*d)
  {grip, drag, water := w.get! (t.cell s d), bump := bump*x.sin, rise := bump*2*pi/wave*u*x.cos}

/-- Move a car for one step. `tow` and `wake` are the parts of drag and downforce behind another car. A wall takes the speed toward it and a part of the speed along it, and a hit above 3 m/s
damages the car. -/
def move (g : Rig) (dt : Float) (w : Water) (x : Ride) (p : Pedals) (tow wake : Float := 1) (air : Float := 22) : Ride :=
  let c := g.car
  let y := x.car
  let (sn,cs) := (x.turn.sin,x.turn.cos)
  let (a,b) := (c.nose,c.tail)
  let (tf,tr) := (c.fore.track/2,c.rear.track/2)
  let o : Around := {ground := ⟨t.ground w x.s (x.d+a*sn+tf*cs) a y.u,t.ground w x.s (x.d+a*sn+(-tf)*cs) a y.u,
    t.ground w x.s (x.d+(-b)*sn+tr*cs) (-b) y.u,t.ground w x.s (x.d+(-b)*sn+(-tr)*cs) (-b) y.u⟩, slope := t.read t.slope x.s*cs, bank := t.read t.bank x.s, tow, wake, air}
  let y := g.step dt y p o
  let k := t.read t.bend x.s
  let ds := (y.u*cs-y.v*sn)/max 0.2 (1-x.d*k)*dt
  let across := y.u*sn+y.v*cs
  let d := x.d+across*dt
  let turn := x.turn+y.r*dt-k*ds
  let turn := if pi < turn then turn-2*pi else if turn < -pi then turn+2*pi else turn
  let half := t.read t.width x.s/2
  let s := x.s+ds
  let (s,round) := if t.length ≤ s then (s-t.length,x.round+1) else if s < 0 then (s+t.length,x.round-1) else (s,x.round)
  let wide := if half+c.width/2 < d.abs then x.wide+dt else x.wide
  let stuck := if y.u < 3 || 1.5 < x.turn.abs then x.stuck+dt else 0
  let edge := half+t.land.wall
  if edge < d.abs then
    let hit := across.abs
    let hurt := max 0 (hit-3)*0.02
    let left := 1-0.35*(min 1 (hit/8))
    {s, d := if d < 0 then -edge else edge, turn := turn*0.7, round, wide, stuck, rescues := x.rescues, hits := if 1 < hit then x.hits+1 else x.hits
     car := {y with u := y.u*left, v := -(y.v*0.3), r := y.r*0.3, skin := min 1 (y.skin+hurt), arms := min 1 (y.arms+hurt*0.6)}}
  else {x with s, d, turn, round, car := y, wide, stuck}

/-- When `stuck` reaches `wait` seconds, helpers put the car on the line again. It stands and points along the road. -/
def rescue (g : Rig) (x : Ride) (wait : Float := 4) : Ride :=
  if x.stuck < wait then x else
  let y := x.car
  let z := g.still 0 y.fuel
  {x with d := t.read t.line x.s, turn := 0, stuck := 0, rescues := x.rescues+1, car := {z with
    wheels := ⟨{y.wheels.fl with spin := 0},{y.wheels.fr with spin := 0},{y.wheels.rl with spin := 0},{y.wheels.rr with spin := 0}⟩, skin := y.skin, arms := y.arms, time := y.time}}

/-! ## The speed without a simulation -/

/-- What a car can do on a course. `most` is the greatest speed for each mark that still leaves the way to brake, for a friction `friction` of the tires. `flow` is the speed with a real engine,
and `time` the seconds of a flying round with it. -/
structure Pace where
  friction : Float
  most : FloatArray
  flow : FloatArray
  time : Float
  deriving Inhabited

/-- The friction of the weaker axle in a corner at the limit, with warm and new tires. The outer wheel carries more than the inner one, and a tire with more load has less friction. -/
def _root_.Gamelib.Chassis.Rig.friction (g : Rig) (fuel : Float := 30) : Float :=
  let c := g.car
  let t := g.tire
  let w := (c.mass+fuel)*gravity/2
  let (front,rear) := c.shift (t.grip*gravity) fuel
  let axle (load move : Float) : Float :=
    let (a,b) := (load+min load move,load-min load move)
    (t.friction a t.best 0 0*a+t.friction b t.best 0 0*b)/(2*load)
  min (axle (w*c.front) front) (axle (w*(1-c.front)) rear)

/-- The greatest speeds on the racing line and an estimate of the round. Both runs go around the course twice, so the start does not matter. A car that leans, steers and drives against the drag
of its front tires reaches only the part `hold` of the side force of the formula. -/
def pace (g : Rig) (fuel : Float := 30) (friction : Float := g.friction fuel) (hold : Float := 0.92) : Pace := Id.run do
  let n := t.line.size
  let c := g.car
  let m := c.mass+fuel
  let down := air*c.aero.down/m
  let drag := air*c.aero.drag/m
  let push : FloatArray := ⟨(Array.range 120).map fun v => c.push v.real/m⟩
  -- The first axle that locks ends a brake.
  let stop := c.firstLock friction/(friction*gravity)
  -- Only the driven wheels push, and load moves to the rear.
  let driven := min 1 ((if c.box.front ≤ 0 then 1-c.front+0.15 else if 1 ≤ c.box.front then c.front-0.12 else 1))
  let mu (i : Nat) := friction*t.grip.get! i
  let bend (i : Nat) : Float := (t.curl.get! i).abs
  -- A bank helps in a corner to its low side.
  let help (i : Nat) : Float := gravity*t.bank.get! i*(if t.curl.get! i < 0 then -1 else 1)
  let mut top := (Array.range n).foldl (init := FloatArray.emptyWithCapacity n) fun a i =>
    let left := bend i-hold*mu i*down
    a.push (if left ≤ 1e-6 then 110 else min 110 (max 1 (hold*mu i*gravity+help i)/left).sqrt)
  -- Four tires never share brake and turn as well as one would, so the part for the brake falls faster than on a circle.
  let rest (i : Nat) (v : Float) : Float × Float :=
    let all := mu i*(gravity+down*v*v)
    let side := max 0 (bend i*v*v-help i)/hold
    (all,max 0 (1-side*side/(all*all)))
  for j in [0:2*n] do
    let i := (2*n-1-j)%n
    let next := top.get! (if i+1 < n then i+1 else 0)
    let (all,part) := rest i next
    let slow := all*part*stop+drag*next*next+gravity*t.slope.get! i
    top := top.set! i (min (top.get! i) (next*next+2*slow*t.unit).sqrt)
  let mut flow := top
  for j in [0:2*n] do
    let i := j%n
    let before := flow.get! (if i == 0 then n-1 else i-1)
    let (all,part) := rest i before
    let more := min (push.get! before.toUInt64.toNat) (all*part*driven)-drag*before*before-c.rolling*gravity-gravity*t.slope.get! i
    flow := flow.set! i (min (top.get! i) (max 1 (before*before+2*more*t.unit)).sqrt)
  let mut time := 0.0
  for i in [0:n] do time := time+2*t.unit/(flow.get! i+flow.get! (if i+1 < n then i+1 else 0))
  return {friction, most := top, flow, time}

end Track
end Gamelib.Chassis
