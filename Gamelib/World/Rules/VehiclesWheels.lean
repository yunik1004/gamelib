import Gamelib.World.Rules.VehiclesTools

/-! Wheels on springs with tires that slip, heat and wear. One rule moves cars, karts, trucks, bikes, skateboards, skis and sleds: only the numbers differ. It works on each land, on ramps, on a deck
and on a moving bridge, because each wheel looks for the ground with a ray and pushes back what it stands on.

Orders of the vehicle:
* `gas` from -1 (back) to 1, `brake` from 0 to 1, `steer` from -1 (right) to 1 (left) and `slide` from 0 to 1 for the hand brake. A locked wheel loses its hold to the side, so the vehicle drifts.
* `go` is the easy way: the nose turns toward `aim`, and the length of `aim` is the part of the speed `top`. It does not count if `gas`, `brake` or `steer` is there.
* `clutch` from 0 to 1 opens the clutch, and `gear` asks for a gear, -1 for the one backward. Only a vehicle with the stat `manual` needs them, and only a set with a gearbox (`box`) has them.

With `box`, each wheel has its own speed, a clutch holds the engine, a change of the gear takes time and a differential joins the wheels of an axle. Without it, the force of the engine comes from a
table of the speed.

Meters that a vehicle can have: `tread` from 1 (new) to 0, `tire` and `brakes` in degrees Celsius, and the fuel. The meters `tread:K`, `tire:K` and `brakes:K` belong to the wheel K alone, from zero
on. Without a meter its effect is absent. The fact `tire` names a tire in `tires`. The meter `wet` of the ground from 0 to 1, or an area of the kind `wet`, takes grip away. The stat `rolling` of the
ground is its resistance as a part of the weight, for example 0.1 for sand.

Marks: `wheels` is the number of wheels on the ground, and `slip` is the greatest used part of the grip, above one for a sliding wheel. With a gearbox, `rpm` is the speed of the engine in turns per
minute and `gear` the gear from one on.

Limits: without a gearbox a wheel has no speed of its own, so a wheel with too much gas or brake slides at once. A vehicle that shifts alone never chokes its engine. A body must be lower than about
one radius of its wheels before the springs can feel the ground. -/

namespace Gamelib.World.Rules.Vehicles
open Blockout (Vec)

/-- A tire or an edge. `grip` is the friction at the load `load` in newtons, and it falls by the part `sense` at twice the load. It is greatest at the slip angle `angle` in degrees and falls to the
part `slide` in a full slide. `best` and `range` are degrees Celsius: `range` degrees beside the best temperature one half is left. `heat` is degrees for each kilojoule of sliding, and `cool` the
part of the heat that is lost in a second at 28 m/s. `life` is the sliding in megajoules that wears the tire out. A worn tire has lost the part `worn`, and in the last part of its life after `cliff`
it also loses `drop`. On a wet road the part `soak` is left. -/
structure Tire where
  grip : Float := 1
  load : Float := 3500
  sense : Float := 0.1
  angle : Float := 8
  slide : Float := 0.8
  best : Float := 80
  range : Float := 100
  heat : Float := 0.03
  cool : Float := 0.008
  life : Float := 80
  worn : Float := 0.08
  cliff : Float := 0.75
  drop : Float := 0.2
  soak : Float := 0.5
  deriving Repr, BEq, Inhabited

/-- The part of the grip at a slip, where one is the best slip. -/
@[inline] def Tire.curve (c : Tire) (x : Float) : Float := if x < 1 then let y := 1-x; 1-y*y*y else c.slide + (1-c.slide)*2*x/(1+x*x)
/-- The part of the grip that a wear from 0 to 1 leaves. -/
def Tire.tread (c : Tire) (wear : Float) : Float := 1 - c.worn*wear - c.drop*(if wear < c.cliff then 0 else min 1 ((wear-c.cliff)/max 0.01 (1-c.cliff)))

/-- A wheel. `at_` is the upper end of its spring in the axes of the body, and `long` the meters from there to the ground without a load. `spring` is in N/m and `damper` in N s/m. `drive`, `brake`
and `hand` are the parts of the forces of the engine, of the brake and of the hand brake. `steer` is the angle in degrees at the full wheel, and a wheel behind can have a negative one. -/
structure Mount where
  at_ : Vec
  long : Float := 0.6
  spring : Float := 40000
  damper : Float := 3500
  drive : Float := 0.25
  brake : Float := 0.25
  hand : Float := 0
  steer : Float := 0
  deriving Repr, BEq, Inhabited

/-- A gearbox with its engine. `torque` lists turns per minute with newton meters at full gas. `ratios` are the gears from the first one on, `back` the one backward and `final` multiplies all of
them. `radius` is the radius of the wheels in meters. A change takes `shift` seconds without drive. The clutch carries `clutch` Nm. `engine` and `wheel` are the inertias in kg m², and `drag` is the
torque of the engine without gas at the speed `limit`. The differential holds two wheels of an axle together with `preload` Nm and the part `lock` of the torque. A wheel has its best grip at the
slip `give`. Below `dies` turns the engine of a vehicle with the stat `manual` stops with the event `stalled`, if the clutch is closed. It starts again by the order `start` with an open clutch, or
when the rolling wheels turn it. With `dies` at zero the clutch slips by itself and the engine never stops. -/
structure Gears where
  torque : List (Float × Float)
  ratios : List Float
  back : Float := 3.5
  final : Float := 4
  radius : Float := 0.32
  idle : Float := 900
  limit : Float := 7000
  shift : Float := 0.2
  clutch : Float := 600
  engine : Float := 0.15
  wheel : Float := 1.2
  drag : Float := 40
  preload : Float := 30
  lock : Float := 0.3
  give : Float := 0.1
  dies : Float := 0
  deriving Repr, BEq, Inhabited

/-- The torque at full gas, and none above the limit. -/
def Gears.at_ (g : Gears) (rpm : Float) : Float := if g.limit < rpm then 0 else table g.torque rpm
/-- The turns per minute for each gear above which the next one pushes more. -/
def Gears.ups (g : Gears) : Array Float := ((g.ratios.zip (g.ratios.drop 1)).map fun (a,b) =>
  ((List.range 40).findSome? fun k => let n := g.limit*(0.4 + 0.59*k.real/39); if g.at_ n*a ≤ g.at_ (n*b/a)*b then some n else none).getD (0.99*g.limit)).toArray

/-- What a vehicle with a gearbox keeps: the speed of each wheel and of the engine in radians per second, the gear from zero on with -1 for back, and the seconds that are left of a change. -/
structure Train where
  who : Id
  spins : Array Float
  turns : Float := 100
  gear : Int := 0
  cut : Float := 0
  dead : Bool := false
  deriving Repr, Inhabited

/-- A set of wheels. All things whose stat `stat` is above zero have it. `push` lists speeds in m/s with the force of the engine in newtons at full gas, and after the last pair there is no force.
`back` is the force backward, `brake` the force of all brakes, `hand` the force of the hand brake and `top` the speed for the order `go`. `aids` from 0 to 1 tells how well the car or the feet keep a
wheel at its limit under gas and brake. `bars` joins two wheels by a roll bar in N/m. With `twin` the order `go` drives with each end ahead, as a board does. `tires` are other tires with their
names. A full megajoule of the engine burns `burn` of the meter `fuel`. Above `fade` degrees the brakes get weaker. -/
structure Wheels where
  stat : String
  mounts : Array Mount
  push : List (Float × Float) := [(0,6000),(20,5000),(50,2000)]
  back : Float := 3000
  brake : Float := 12000
  hand : Float := 0
  top : Float := 40
  twin : Bool := false
  rolling : Float := 0.013
  tire : Tire := {}
  tires : List (String × Tire) := []
  box : Option Gears := none
  aids : Float := 0
  bars : List (Nat × Nat × Float) := []
  fuel : String := "fuel"
  burn : Float := 0.075
  fade : Float := 600
  deriving Repr, Inhabited

/-- Four equal wheels under a body. `base` and `track` are the distances between the axles and between the sides, and `height` the place of the springs against the center of mass. `front` is the
part of the drive in front. -/
def fourWheels (base track height long mass : Float) (front : Float := 0) (steer : Float := 30) : Array Mount :=
  let wheel (x y : Float) : Mount := {at_ := ⟨x*base/2,y*track/2,height⟩,long,spring := mass*9.8/4/(0.25*long),damper := mass/4*4
                                      drive := (if 0 < x then front else 1-front)/2,brake := if 0 < x then 0.3 else 0.2
                                      hand := if 0 < x then 0 else 0.5,steer := if 0 < x then steer else 0}
  #[wheel 1 1,wheel 1 (-1),wheel (-1) 1,wheel (-1) (-1)]

/-- The force of an engine with gears at each speed, always in the best gear. `torque` lists turns per minute with newton meters, `radius` is the radius of the wheels. -/
def geared (torque : List (Float × Float)) (gears : List Float) (final radius : Float) (limit : Float := 7000) (idle : Float := 1200) : List (Float × Float) :=
  let top := limit*radius/(9.5493*final*max 1e-6 (gears.foldl min 1e9))
  (List.range 41).map fun k =>
    let v := top*k.real/40
    (v,gears.foldl (init := 0) fun m g => let n := 9.5493*v/radius*g*final; if limit*1.0001 < n then m else max m (table torque (max idle n)*g*final/radius))

/-- The speed in m/s of a steady corner with a radius in meters. -/
def cornering (grip radius : Float) (gravity : Float := 9.8) : Float := (grip*gravity*radius).sqrt
/-- Meters of a full brake. -/
def stopping (grip speed : Float) (gravity : Float := 9.8) : Float := speed*speed/(2*grip*gravity)

/-- The pedals: gas, brake, the wheel and the hand brake. -/
private def pedals (w : World) (i : Id) (t : Thing) (c : Wheels) : Float × Float × Float × Float :=
  let get (verb : String) : Option Float := (w.order? i verb).map (·.amount)
  let (gas,brake,steer) := (if (t.meter? "gas").isSome then some (t.level "gas") else get "gas",get "brake",(get "steer").or ((w.order? i "stick").map (·.aim.z)))
  let slide := bound 0 1 ((get "slide").getD 0)
  match gas,brake,steer,w.order? i "go" with
  | none,none,none,some o =>
    -- A board rides with each end ahead: the end that leads counts as the nose.
    let sign : Float := if c.twin && t.velocity.dot t.frame.ex < -0.5 then -1 else 1
    let speed := sign*t.velocity.dot t.frame.ex
    let aim := Vec.scale (t.frame.dirLocal (o.aim - t.frame.ez.scale (o.aim.dot t.frame.ez))) sign
    let n := aim.length
    if n < 0.01 then (0,1,0,slide) else
    let angle := Angle.degrees (aim.y.atan2 aim.x)
    let lock := c.mounts.foldl (fun m x => max m x.steer) 1
    -- A wheel that turns more than the tires can follow only brakes.
    let base := c.mounts.foldl (fun m x => max m x.at_.x) 0 - c.mounts.foldl (fun m x => min m x.at_.x) 0
    let most := min lock (Angle.degrees ((1.2*c.tire.grip*9.8*base).atan2 (speed*speed)) + 0.8*c.tire.angle)
    -- The goal lies behind, so the vehicle goes around slowly and does not lose its tail.
    let back := 100 < angle.abs
    let want := c.top*min 1 n
    let want := if back then min want (0.25*c.tire.grip*9.8*base/max 0.1 (Angle.radians lock).tan).sqrt else want
    let side := sign*t.velocity.dot t.frame.ey
    -- Turn into a slide.
    let drift := if speed < 3 then 0 else Angle.degrees (side.atan2 speed)
    -- In a turn the gas takes grip away from the side, so the foot answers to the tires.
    let foot := if c.twin || angle.abs < 5 && drift.abs < 3 then 1 else bound 0 1 (2.4 - 2*w.stat i "slip")
    (sign*foot*bound 0 (if back then 0.3 else 1) (0.5*(want-speed)),bound 0 1 (0.3*(speed-want-0.5)),sign*bound (-1) 1 (bound (-most) most (angle - (min 10 (4*base))*t.spin.z + 0.7*drift)/lock),slide)
  | _,_,_,_ => (bound (-1) 1 (gas.getD 0),bound 0 1 (brake.getD 0),bound (-1) 1 (steer.getD 0),slide)

/-- A wheel on the ground: its number, the place, what it stands on, the directions ahead and to the side, the speeds along them, the load, the greatest force, the brake force and the steepness. -/
private structure WheelPrint where
  wheel : Nat
  at_ : Vec
  on : Id
  base : Thing
  normal : Vec
  ahead : Vec
  side : Vec
  along : Float
  across : Float
  speed : Float
  load : Float
  most : Float
  stop : Float
  brake : Float
  steep : Float
  tilt : Float
  y : Float
  deriving Inhabited

/-- The name of the meter of one wheel: its own one, or the one of all wheels. -/
private def own (t : Thing) (name : String) (k : Nat) : Option (String × Float) :=
  if t.meters.isEmpty then none else match t.meter? s!"{name}:{k}" with
  | some m => some (s!"{name}:{k}",m.value)
  | none => (t.meter? name).map fun m => (name,m.value)

/-- The next speed of a wheel that fits to the force of its tire. `push` is the greatest force times the radius and the time. -/
private def settle (c : Tire) (g : Gears) (was along base ny push drive brake spin : Float) : Float :=
  let x := (spin*g.radius - along)/base/g.give
  let r := (x*x + ny*ny).sqrt
  let k := push*(if r < 1e-6 then 3 else c.curve r/r)/g.give/base
  let f := (g.wheel*was + drive + k*along)/(g.wheel + k*g.radius)
  let d := brake/(g.wheel + k*g.radius)
  if f.abs ≤ d then 0 else if f < 0 then f + d else f - d

/-- One tick of the engine, the clutch and the wheels: the new state and the force ahead of each wheel on the ground. It takes short steps of its own, in which the body also gets faster. -/
private def Gears.run (g : Gears) (c : Wheels) (tire : Tire) (holds : Array WheelPrint) (old : Train)
    (mass gas clutch : Float) (ask : Option Int) (start : Bool) (dt : Float) : Train × Array Float := Id.run do
  let n := 4
  let h := dt/n.toFloat
  let rpm := 9.5493
  let shares := (c.mounts.foldl (fun s m => s + m.drive) 0)
  let share (k : Nat) : Float := (c.mounts.getD k default).drive/max 1e-9 shares
  let ratio (k : Int) : Float := if k < 0 then -g.back*g.final else ((g.ratios[k.toNat]?).getD 1)*g.final
  let shaft (spins : Array Float) : Float := (List.range spins.size).foldl (fun s k => s + share k*spins.getD k 0) 0
  let road := (holds.foldl (fun s x => s + x.along) 0)/max 1 holds.size.toFloat
  -- The gear. Wheels that spin in place do not ask for the next one, because the body is still slow.
  let ups := g.ups
  let fast := (shaft old.spins)*rpm
  let gear : Int := if 0 < old.cut then old.gear else match ask with
    | some k => max (-1) (min (g.ratios.length-1) k)
    | none => if gas < 0 then (if road < 1 then -1 else old.gear) else if old.gear < 0 then (if -1 < road then 0 else old.gear) else
      let up := ups.getD old.gear.toNat 1e9
      if up < old.turns*rpm && 0.9*up < road/g.radius*ratio old.gear*rpm then old.gear+1
      else if 0 < old.gear && fast*ratio (old.gear-1) < 0.8*ups.getD (old.gear-1).toNat 0 then old.gear-1 else old.gear
  let mut cut := if gear == old.gear then old.cut else g.shift
  let ratio := ratio gear
  let idle := g.idle/rpm
  -- A driver with a clutch can choke the engine. It starts again by the order, or when the wheels turn it.
  let strict := 0 < g.dies && ask.isSome
  let starts := old.dead && (start && 0.9 < clutch || 0 < gas.abs && 1.5*g.dies < old.turns*rpm)
  let mut dead := old.dead && !starts
  let gas := gas.abs
  let mut spins := c.mounts.mapIdx fun k _ => old.spins.getD k 0
  let mut turns := if starts then max idle old.turns else old.turns
  let mut gain : Float := 0
  let mut sums : Array Float := holds.map fun _ => 0
  let light := (List.range spins.size).foldl (fun s k => s + share k*share k/g.wheel) 0
  let cap := holds.foldl (fun s x => if 0 < share x.wheel then s + x.most*g.radius else s) 0
  for _ in [0:n] do
    let firm (k : Nat) : Float := match holds.find? (·.wheel == k) with
      | some x => let y := max 0 (1 - x.y); g.wheel + h*g.radius*g.radius*x.most*3*y*y/g.give/max 3 x.along.abs
      | none => g.wheel
    let now := shaft spins
    let pull := if dead then -g.drag*min 1 (turns/idle) else
      gas*g.at_ (turns*rpm) - (1-gas)*g.drag*turns*rpm/g.limit + (if strict then bound 0 (0.5*g.at_ g.idle) (4*(idle - turns)) else 0)
    let mut torque : Float := 0
    if 0 < cut then
      turns := turns + (now*ratio - turns)*min 1 (h/0.04)
      cut := max 0 (cut - h)
    else
      let bite := (if strict then 1 else bound 0 1 ((turns - idle)/(0.8*idle+1)))*g.clutch*(1-clutch)
      let spread := (List.range spins.size).foldl (fun s k => s + share k*share k/firm k) 0
      -- What the tires cannot hold only turns the light wheels, and these must not overtake the engine.
      let gap := (turns + h*pull/g.engine - now*ratio)/h
      let loose := gap.abs/(1/g.engine + ratio*ratio*light) + cap/max 0.1 ratio.abs
      torque := bound (-loose) loose (bound (-bite) bite (gap/(1/g.engine + ratio*ratio*spread)))
      turns := turns + h*(pull - torque)/g.engine
    turns := max (if strict then 0 else idle) turns
    if strict && turns*rpm < g.dies then dead := true
    let before := spins
    let mut all : Float := 0
    for k in [0:spins.size] do
      let m := c.mounts.getD k default
      let was := before.getD k 0
      -- The differential moves torque to the slower wheel of the axle.
      let drive := torque*ratio*share k
      let mates := (List.range spins.size).filter fun j => ((c.mounts.getD j default).at_.x - m.at_.x).abs < 0.05
      let mean := (mates.foldl (fun s j => s + before.getD j 0) 0)/max 1 mates.length.toFloat
      let most := if m.drive ≤ 0 then 0 else g.preload + g.lock*(drive*mates.length.toFloat).abs
      let drive := drive + bound (-most) most ((mean - was)*firm k/h/2)
      match holds.findIdx? (·.wheel == k) with
      | none => spins := spins.set! k (was + h*drive/g.wheel)
      | some q =>
        let x := holds.getD q (holds[0]!)
        let along := x.along + gain
        let base := max 3 along.abs
        let ny := x.y
        let go := settle tire g was along base ny (h*g.radius*x.most) (h*drive) (h*x.stop*g.radius)
        let a := go was
        let b := go ((a + was)/2)
        let spin := go ((a + b)/2)
        -- The aids keep the slip inside of the best one.
        let room := g.give*(max 0.04 (1 - min 1 (ny*ny))).sqrt*base
        let spin := if c.aids ≤ 0 then spin else if 0 < x.brake && 3 < along then max spin ((along - room)/g.radius) else if 0 < gas
            then bound ((along - room)/g.radius) ((along + room)/g.radius) spin else spin
        let sx := (spin*g.radius - along)/base/g.give
        let r := (sx*sx + ny*ny).sqrt
        let f := x.most*(if r < 1e-6 then 3 else tire.curve r/r)*sx
        sums := sums.modify q (· + f/n.toFloat)
        all := all + f
        spins := spins.set! k spin
    gain := gain + h*all/mass
  return ({old with spins,turns,gear,cut,dead},sums)

/-- Springs, tires, engine and brakes of all vehicles with the sets in the list. The memory belongs to the vehicles with a gearbox. -/
def wheels (sets : List Wheels) : Rule (Array Train) := .keep "wheels" (fun _ => #[]) fun w trains => Id.run do
  let mut out := #[]
  let mut next := #[]
  let dry := w.areas.all (·.kind != "wet")
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.mass ≤ 0 || t.on.isSome then continue
    let some c := sets.find? fun c => 0 < t.base c.stat | continue
    let f := t.frame
    let dt := w.tick*max 0.1 (w.pace i)
    let (gas,brake,steer,slide) := pedals w i t c
    let tire := if c.tires.isEmpty then c.tire else ((t.fact? "tire").bind fun n => c.tires.lookup n).getD c.tire
    let pull := w.pull t.at_
    let heavy := t.base "weight" 1
    let spots := c.mounts.map fun m => let p := f.toWorld m.at_
      (w.ray p (-f.ez) m.long fun k => k == i || root w.things k == i).map fun s => (m.long - s.way,s)
    let count := (spots.filter (·.isSome)).size
    out := out.push (.mark {who := i,stat := "wheels",plus := count.real})
    if count == 0 && c.box.isNone then continue
    let burns := (t.meter? c.fuel).isSome
    let full := if burns && t.level c.fuel ≤ 0 then 0 else w.stat i "drive" 1
    let hold := w.stat i "grip" 1
    let share := t.mass/max 1 count.real
    let mut holds : Array WheelPrint := #[]
    for h : k in [0:c.mounts.size] do
      let m := c.mounts[k]
      let some (some (press,s)) := spots[k]? | continue
      let ground := w.things.getD s.id default
      let base := w.things.getD (root w.things s.id) ground
      let part := ground.parts.getD s.part default
      let v := t.speedAt s.at_ - base.speedAt s.at_ - (part.place ground).dir part.belt
      -- The load of the spring, with the roll bar. It cannot throw the wheel back faster than it came.
      let bar := c.bars.foldl (init := 0) fun n (a,b,x) =>
        let other (j : Nat) : Float := match spots[j]? with | some (some q) => q.1 | _ => 0
        if a == k then n + x*(press - other b) else if b == k then n + x*(press - other a) else n
      let load := bound 0 (share*(9.8*6 + 1.5*(max 0 (-(v.dot s.normal)))/dt)) (m.spring*press - m.damper*v.dot f.ez + bar)
      if load ≤ 0 then continue
      let angle := m.steer*steer
      let nose := if angle == 0 then f.ex else Blockout.Frame.spin f.ez angle f.ex
      let ahead := (nose - s.normal.scale (nose.dot s.normal)).unit
      let side := s.normal.cross ahead
      let (along,across) := (v.dot ahead,v.dot side)
      let wear := match own t "tread" k with | some (_,x) => 1 - x | none => 0
      let warm := match own t "tire" k with | some (_,x) => let x := (x - tire.best)/tire.range; 1/(1+x*x) | none => 1
      let weak := match own t "brakes" k with | some (_,x) => if x < c.fade then 1 else 1/(1+(x-c.fade)/300) | none => 1
      let wet := if dry || (w.areasAt "wet" (s.at_ + s.normal.scale 0.01)).isEmpty then ground.level "wet" else 1
      let wade := 1 - (1-tire.soak)*wet
      let most := tire.grip*warm*tire.tread wear*hold*part.grip*wade*max 0.3 (1 - tire.sense*(load/tire.load-1))*load
      if most ≤ 0 then
        out := out.push (.push i (s.normal.scale load) (some s.at_))
        continue
      let brake := weak*brake*m.brake*c.brake + slide*m.hand*(if 0 < c.hand then c.hand else 3*c.brake)
      -- A tire cannot answer faster than within a few ticks.
      let firm := max along.abs (45*tire.grip*9.8*dt/tire.angle)
      holds := holds.push {wheel := k,at_ := s.at_,on := s.id,base,normal := s.normal,ahead,side,along,across,speed := v.length,load,most,brake
                           stop := brake + (c.rolling + ground.base "rolling")*load,steep := -(pull.dot ahead)*heavy,tilt := -(pull.dot side)*heavy
                           y := across/firm/(Angle.radians tire.angle).tan}
    let mut pushes : Option (Array Float) := none
    let mut spins : Array Float := #[]
    let (give,radius) : Float × Float := match c.box with | some g => (g.give,g.radius) | none => (0.1,0.3)
    if let some g := c.box then
      let old := (trains.find? (·.who == i)).getD {who := i,spins := c.mounts.mapIdx fun k _ => ((holds.find? (·.wheel == k)).map (·.along/g.radius)).getD 0,turns := g.idle/9.5493}
      let ask := if t.base "manual" ≤ 0 then none else some (match w.order? i "gear" with | some o => (if o.amount < 0 then -1 else o.amount.round.toUInt64.toNat - 1) | none => old.gear)
      let (new,l) := g.run c tire holds old t.mass (gas*full) (bound 0 1 (((w.order? i "clutch").map (·.amount)).getD 0)) ask (w.order? i "start").isSome dt
      next := next.push new
      pushes := some l
      spins := new.spins
      out := out ++ #[.mark {who := i,stat := "rpm",plus := new.turns*9.5493},.mark {who := i,stat := "gear",plus := if new.gear < 0 then -1 else new.gear.toNat.real+1}]
      if new.dead && !old.dead then out := out.push (.event {kind := "stalled",who := some i,at_ := t.at_})
      if new.gear != old.gear then out := out.push (.event {kind := "shift",who := some i,at_ := t.at_,amount := if new.gear < 0 then -1 else new.gear.toNat.real+1})
    let mut burnt : Float := 0
    let mut used : Float := 0
    let wind := t.velocity.length/28
    for h : q in [0:holds.size] do
      let x := holds[q]
      let m := c.mounts.getD x.wheel default
      let still := x.load/9.8*(0.5*x.along/dt - x.steep)
      let sign (v : Float) : Float := if v < 0 then -1 else 1
      let rests := match pushes with | some _ => x.along.abs < 0.3 && 0 < x.brake && gas == 0 | none => true
      let (fx,skids,drive) := match pushes with
        | some l => if rests then (-(bound (-(min x.most x.stop)) (min x.most x.stop) still),false,0) else
            let fx := l.getD q 0
            (fx,1.2*x.along.abs*give < (spins.getD x.wheel 0*radius - x.along).abs && 2 < x.speed,max 0 fx)
        | none =>
          -- The engine, the brakes and the rolling. Near the stop they only hold, also on a slope.
          let past := c.push.getLast?.any fun (q : Float × Float) => q.1 < x.along
          let drive := full*m.drive*(if 0 ≤ gas then (if past then 0 else gas*table c.push (max 0 x.along)) else gas*(if c.twin then table c.push x.along.abs else if x.along < -5 then 0 else c.back))
          let wish := drive - bound (-x.stop) x.stop (still + drive)
          if wish.abs ≤ x.most then (wish,false,drive) else
          let edge := 0.97*x.most*sign wish
          if 0 < c.aids then (edge*(c.aids + (1-c.aids)*tire.slide),c.aids < 0.5,drive) else (edge*tire.slide,true,drive)
      -- The side force. A sliding tire pushes against its whole way.
      let room := (max 0 (1 - (fx/x.most)*(fx/x.most))).sqrt
      let want := x.load/9.8*(0.5*x.across/dt - x.tilt)
      let fy := if x.speed < 1 then -(bound (-x.most) x.most want)*room
        else -x.most*sign x.across*tire.curve x.y.abs*(if skids then tire.slide*x.across.abs/max 0.1 x.speed else room)
      let force := x.normal.scale x.load + x.ahead.scale fx + x.side.scale fy
      out := out.push (.push i force (some x.at_))
      if 0 < x.base.mass then out := out.push (.push x.on (-force) (some x.at_))
      used := max used (max (fx.abs/x.most) (if x.speed < 1 then 0 else if skids then 1.5 else x.y.abs))
      burnt := burnt + max 0 (drive*x.along)
      let work := (fy*x.across).abs + (if skids then (fx*x.along).abs*0.3 else 0)
      -- All wheels share one meter, or each one has its own.
      if let some (n,_) := own t "tread" x.wheel then
        let part : Float := if n == "tread" then 1 else c.mounts.size.real
        let hot : Float := match own t "tire" x.wheel with | some (_,v) => 1 + 2*max 0 ((v - tire.best)/tire.range) | none => 1
        out := out.push (.fill i n (-work*part*hot*dt/1e6/tire.life))
      if let some (n,v) := own t "tire" x.wheel then
        let part : Float := if n == "tire" then 1 else c.mounts.size.real
        out := out.push (.fill i n (dt*(part*(tire.heat*work + 1.5*t.velocity.length)/1000 - tire.cool*(0.3+0.7*wind)*(v - 20)/(if n == "tire" then count.real else 1))))
      if let some (n,v) := own t "brakes" x.wheel then
        let part : Float := if n == "brakes" then 1 else c.mounts.size.real
        out := out.push (.fill i n (dt*(part*x.brake*x.along.abs/1000/16 - 0.008*(0.15+0.85*wind)*(v - 20)/(if n == "brakes" then count.real else 1))))
    out := out.push (.mark {who := i,stat := "slip",plus := used})
    if burns then out := out.push (.fill i c.fuel (-(burnt/1e6 + 0.004*full)*c.burn*dt))
  return (out,next)

/-- A drift charges a boost. `levels` lists the seconds of a slide with the seconds of the boost after it. Each vehicle with the stat `drifts` takes part: while the order `slide` lasts and the body
stands at least `least` degrees across its way, the time counts. Then the stat `drive` is multiplied by `boost`. The event `drift` tells the seconds of the slide. -/
def slideBoost (levels : List (Float × Float) := [(1,0.3),(2,0.8),(3,1.5)]) (boost : Float := 1.8) (least : Float := 8) : Rule (List (Id × Float × Float)) :=
    .keep "slideBoost" (fun _ => []) fun w l => Id.run do
  let mut out := #[]
  let mut next := []
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.base "drifts" ≤ 0 then continue
    let (time,left) := ((l.find? (·.1 == i)).map (·.2)).getD (0,0)
    let u := t.frame.dirLocal t.velocity
    let on := (w.order? i "slide").any (0 < ·.amount) && 0 < w.stat i "wheels" && 5 < u.length && least < Angle.degrees (u.y.abs.atan2 u.x)
    let time' := if on then time + w.tick*w.pace i else 0
    let ends := !on && 0 < time
    let left := if ends then max left (levels.foldl (fun b (s,x) => if s ≤ time then x else b) 0) else left
    if ends then out := out.push (.event {kind := "drift",who := some i,at_ := t.at_,amount := time})
    if 0 < left then out := out.push (.mark {who := i,stat := "drive",times := boost})
    if 0 < time' || 0 < left then next := (i,time',max 0 (left - w.tick)) :: next
  return (out,next)

end Gamelib.World.Rules.Vehicles
