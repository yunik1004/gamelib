import Gamelib.Physics.Chassis.Car

/-! The motion of a car on four tires in small steps.

`Car.rig` prepares the numbers of a car and its tires once. `Rig.step` moves the car for one step: engine, clutch, gears, differential, brakes, tires, springs, air, fuel, heat and wear. The
caller gives the pedals and the ground below each wheel. The step does not know a road,
so it works on an open plane too.

The body moves ahead, to the side and around its vertical axis. It also rolls, pitches and sinks on its springs, and the load of each tire is the force of its spring, damper and roll bar. The
speed of a wheel uses an implicit step, so a stiff tire stays calm with steps of 0.01 seconds.

Limits: `Float` gives the same result for each run on one machine. `sin`, `cos`, `atan` and `sqrt` come from the system library and can differ in the last digits on another one. The slope and the
bank count as forces, and a crest does not make the car light.
An aid holds its slip exactly and pays a fixed part of the force for it. A real one swings around its target. -/

namespace Gamelib.Chassis

/-- Help of the car for the driver. `brake` lets a wheel slip up to this part of the best slip under the brake (anti-lock), and `gas` does the same under gas (traction control). Zero switches an
aid off. `waste` is the part of the force that both leave. `yaw` brakes the outer front wheel and cuts the gas
when the car turns more than the steering asks for (stability control), in Nm of brake for each degree in a second. `shift` changes the gears. -/
structure Aids where
  brake : Float := 0
  gas : Float := 0
  waste : Float := 0.96
  yaw : Float := 0
  shift : Bool := true
  deriving Repr, BEq, Inhabited

/-- One wheel: its speed in radians per second, the temperatures of the tire and of the brake, and the wear from zero to one. -/
structure Wheel where
  spin : Float := 0
  temp : Float := 70
  wear : Float := 0
  brake : Float := 200
  deriving Repr, BEq, Inhabited

/-- The four wheels in the order front left, front right, rear left and rear right. -/
structure Four (A : Type) where
  fl : A
  fr : A
  rl : A
  rr : A
  deriving Repr, BEq, Inhabited
/-- Use a function on each wheel. -/
@[inline] def Four.map {A B : Type} (x : Four A) (f : A → B) : Four B := ⟨f x.fl,f x.fr,f x.rl,f x.rr⟩
def Four.list {A : Type} (x : Four A) : List A := [x.fl,x.fr,x.rl,x.rr]
/-- The same value for all four wheels. -/
def Four.all {A : Type} (a : A) : Four A := ⟨a,a,a,a⟩
/-- One number for each wheel, in the order of `Four`. It keeps the numbers side by side, so a step is faster than with `Four Float`. -/
structure Quad where
  fl : Float := 0
  fr : Float := 0
  rl : Float := 0
  rr : Float := 0
  deriving Repr, BEq, Inhabited
/-- The mean of four wheels. -/
def Quad.mean (x : Quad) : Float := (x.fl+x.fr+x.rl+x.rr)/4
/-- The greatest value of four wheels. -/
@[inline] def Quad.most (x : Quad) : Float := max (max x.fl x.fr) (max x.rl x.rr)

/-- The state of a car. `u` is the speed ahead, `v` the speed to the left and `r` the turn to the left in radians per second. `sink`, `nose` and `lean` are the compression of the springs in
meters, the pitch with the nose down and the roll to the right in radians, each with its speed.
`turns` is the speed of the engine in radians per second, `gear` counts from zero, and `cut` is the rest of a gear change in seconds. `skin` and `arms` are the damage of the body and of the
suspension from zero to one. `along` and `side` are the last accelerations, and `load` and `slip` belong to the last step. A slip
of one uses all the grip of a tire. -/
structure State where
  u : Float := 0
  v : Float := 0
  r : Float := 0
  sink : Float := 0
  sinks : Float := 0
  nose : Float := 0
  noses : Float := 0
  lean : Float := 0
  leans : Float := 0
  wheels : Four Wheel := .all {}
  turns : Float := 150
  gear : Nat := 0
  cut : Float := 0
  fuel : Float := 30
  skin : Float := 0
  arms : Float := 0
  along : Float := 0
  side : Float := 0
  load : Quad := {}
  slip : Quad := {}
  time : Float := 0
  deriving Repr, Inhabited

/-- What the driver does. `steer` is the angle of the front wheels in radians, positive to the left. `gas` and `brake` lie between zero and one. `gear` asks for a gear, which only counts without
the aid `shift`. -/
structure Pedals where
  steer : Float := 0
  gas : Float := 0
  brake : Float := 0
  gear : Nat := 0
  deriving Repr, BEq, Inhabited

/-- The ground below one wheel. `grip` multiplies the friction, `water` lies between zero and one, `bump` is the height in meters, `rise` its change in m/s and `drag` is the rolling resistance on
top of that of the car. -/
structure Ground where
  grip : Float := 1
  water : Float := 0
  bump : Float := 0
  rise : Float := 0
  drag : Float := 0
  deriving Repr, BEq, Inhabited

/-- All around the car: the ground of the four wheels, the rise for each meter, the bank in radians with the right side up, the parts of drag and of downforce that are left behind another car,
and the temperature of the air. -/
structure Around where
  ground : Four Ground := .all {}
  slope : Float := 0
  bank : Float := 0
  tow : Float := 1
  wake : Float := 1
  air : Float := 22
  deriving Repr, Inhabited

/-- A car that is ready to drive: the numbers with a fast table of the torque for each 100 turns per minute. -/
structure Rig where
  car : Car
  tire : Compound
  aids : Aids
  table : FloatArray
  gears : FloatArray
  /-- The engine speed in turns per minute for each gear, above which the next gear pushes more. -/
  ups : FloatArray
  peak : Float
  under : Float
  deriving Inhabited

namespace Car
/-- The engine speed in turns per minute at which the next gear pushes more than the gear `i`. -/
def shiftUp (c : Car) (i : Nat) : Float :=
  match c.box.gears[i]?,c.box.gears[i+1]? with
  | some a,some b => ((List.range 200).map fun k => c.engine.limit*(0.4+0.59*k.real/199)).find? (fun n => c.engine.at_ n*a ≤ c.engine.at_ (n*b/a)*b) |>.getD (c.engine.limit*0.99)
  | _,_ => 1e9
/-- Prepare a car with its tires and aids. -/
def rig (c : Car) (tire : Compound) (aids : Aids := {}) : Rig where
  car := c
  tire := tire
  aids := aids
  table := ⟨((List.range 200).map fun i => c.engine.at_ (100*i.real)).toArray⟩
  gears := ⟨(c.box.gears.map (·*c.box.final)).toArray⟩
  ups := ⟨((List.range c.box.gears.length).map c.shiftUp).toArray⟩
  peak := tire.peak
  under := c.understeer tire*pi/180
end Car

namespace Rig
variable (g : Rig)

@[inline] private def clamp (a b x : Float) : Float := max a (min b x)
@[inline] private def sign (x : Float) : Float := if x < 0 then -1 else 1

/-- The torque at full gas for an engine speed in turns per minute. -/
@[inline] def torque (rpm : Float) : Float :=
  if g.car.engine.limit < rpm then 0 else
  let x := rpm/100
  let i := x.toUSize
  let t := x-i.toNat.real
  g.table.get! i.toNat*(1-t)+g.table.get! (i.toNat+1)*t

/-- The force for one unit of slip at the slip `r`, for the greatest force `n`. -/
@[inline] private def share (t : Compound) (n r : Float) : Float := if r < 1e-6 then 3*n else n*t.curve r/r
/-- The next speed of a wheel in search of the force that fits it. `spin` is the last guess, and `far` and `push` belong to `roll`. -/
@[inline] private def settle (c : Car) (t : Compound) (dt was along base ny n far push drive brake spin : Float) : Float :=
  let x := (spin*c.radius-along)/base/t.slip
  let one := share t n (x*x+ny*ny).sqrt
  let k := one/t.slip
  let f := (c.spin*was+dt*drive+push*k*along/base)/(c.spin+push*k*far)
  let d := dt*brake/(c.spin+push*one/t.slip*far)
  if f.abs ≤ d then 0 else f-sign f*d
/-- The slip that an aid leaves to a wheel, as a speed. -/
@[inline] private def room (t : Compound) (part ny base : Float) : Float := t.slip*part*(max 0.04 (1-ny*ny)).sqrt*base

/-- Tire, wheel and brake for one step. `load` is the load, `along` and `side` are the speeds of the contact point in the direction of the wheel, `drive` and `brake` are torques. The answer holds
the wheel, both forces and the slip. -/
@[inline] private def roll (dt : Float) (w : Wheel) (gr : Ground) (load along side drive brake cooling : Float) (tair : Float) : Wheel × Float × Float × Float :=
  let c := g.car
  let t := g.tire
  let base := max 3 along.abs
  let ny := -side/base/g.peak
  let n := t.friction load w.temp w.wear gr.water*gr.grip*load
  let far := c.radius/base
  let push := dt*c.radius*t.along
  -- The force changes with the speed of the wheel, so find both together.
  let s1 := settle c t dt w.spin along base ny n far push drive brake w.spin
  let s2 := settle c t dt w.spin along base ny n far push drive brake ((s1+w.spin)/2)
  let spin := settle c t dt w.spin along base ny n far push drive brake ((s2+s1)/2)
  -- The aids keep the slip inside of the shared limit.
  let (spin,waste) :=
    if 0 < g.aids.brake && 0 < brake && 3 < along then
      let low := (along-room t g.aids.brake ny base)/c.radius
      if spin < low then (low,g.aids.waste) else (spin,1)
    else if 0 < g.aids.gas && 0 < drive then
      let high := (along+room t g.aids.gas ny base)/c.radius
      if high < spin then (high,g.aids.waste) else (spin,1)
    else (spin,1)
  let x := (spin*c.radius-along)/base/t.slip
  let r := (x*x+ny*ny).sqrt
  let part := share t n r
  let fx := part*x*t.along*waste
  let fy := part*ny
  -- Sliding heats and wears the tire. The brake turns speed into heat.
  let work := ((fx*(spin*c.radius-along)).abs+(fy*side).abs)*dt
  let wind := cooling/28
  let temp := w.temp+t.heat*work/1000+t.flex*along.abs*dt/1000*(load/t.load)-t.cool*(0.3+0.7*wind+3*gr.water)*(w.temp-tair)*dt
  -- A tire that is too hot wears faster.
  let wear := w.wear+work/1e6/t.life*(1+2*max 0 ((w.temp-t.best)/t.range))
  let b := c.brakes
  let disc := w.brake+brake*spin.abs*dt/1000/b.heat-b.cool*(0.15+0.85*wind)*(w.brake-tair)*dt
  ({spin,temp,wear,brake := disc},fx,fy,r)

/-- What is left of the torque of a hot brake. -/
@[inline] def fading (temp : Float) : Float := let b := g.car.brakes; if temp < b.fade then 1 else 1/(1+(temp-b.fade)/b.gone)

/-- The state at rest or at a steady speed on flat ground, with the springs in balance, the right gear and wheels that roll without slip. -/
def still (speed : Float := 0) (fuel : Float := 30) (temp : Float := 70) : State :=
  let c := g.car
  let w := (c.mass+fuel)*gravity+air*c.aero.down*speed*speed
  let down := air*c.aero.down*speed*speed
  -- The springs carry the load of each axle.
  let front := ((c.mass+fuel)*gravity*c.front+down*c.aero.front)/2/c.fore.spring
  let rear := (w/2-((c.mass+fuel)*gravity*c.front+down*c.aero.front)/2)/c.rear.spring
  let nose := (front-rear)/c.base
  let spin := speed/c.radius
  let gear := ((List.range g.gears.size).find? fun i => spin*g.gears.get! i*30/pi < g.ups.get! i).getD (g.gears.size-1)
  {u := speed, sink := front-nose*c.nose, nose, fuel, gear, turns := max (c.engine.idle*pi/30) (spin*g.gears.get! gear), wheels := .all {spin,temp}
   load := ⟨front*c.fore.spring,front*c.fore.spring,rear*c.rear.spring,rear*c.rear.spring⟩}

/-- The mean speed of two wheels. -/
@[inline] private def axle (l r : Wheel) : Float := (l.spin+r.spin)/2
/-- The inertia of a wheel with the hold of its tire. -/
@[inline] private def firm (dt u n slip : Float) : Float :=
  g.car.spin+dt*g.car.radius*g.car.radius*g.tire.along*g.tire.grip*n*(let y := max 0 (1-slip); 3*y*y)/g.tire.slip/max 3 u.abs
/-- The torque that goes from the left wheel of an axle to the right one. `t` is the torque of the axle. -/
@[inline] private def moved (dt t firm : Float) (l r : Wheel) : Float :=
  let most := g.car.box.preload+g.car.box.lock*t.abs
  clamp (-most) most ((l.spin-r.spin)*firm/(2*dt))
/-- What the ground takes from the speed. -/
@[inline] private def slow (w : Ground) (n : Float) : Float := (g.car.rolling+w.drag)*n

/-- One step of `dt` seconds. Use 0.01 or less. -/
def step (dt : Float) (x : State) (p : Pedals) (o : Around) : State :=
  let c := g.car
  let e := c.engine
  let m := c.mass+x.fuel
  let (a,b) := (c.nose,c.tail)
  let (tf,tr) := (c.fore.track/2,c.rear.track/2)
  let q := air*x.u*x.u
  let down := q*c.aero.down*o.wake*(1-0.6*x.skin)
  let drag := q*c.aero.drag*o.tow*(1+0.4*x.skin)
  -- Springs, dampers and roll bars carry the car.
  let hf := x.sink+x.nose*a
  let hr := x.sink-x.nose*b
  let vf := x.sinks+x.noses*a
  let vr := x.sinks-x.noses*b
  let zfl := hf-x.lean*tf+o.ground.fl.bump
  let zfr := hf+x.lean*tf+o.ground.fr.bump
  let zrl := hr-x.lean*tr+o.ground.rl.bump
  let zrr := hr+x.lean*tr+o.ground.rr.bump
  let barF := c.fore.bar*(zfl-zfr)
  let barR := c.rear.bar*(zrl-zrr)
  let nfl := max 0 (c.fore.spring*zfl+c.fore.damper*(vf-x.leans*tf+o.ground.fl.rise)+barF)
  let nfr := max 0 (c.fore.spring*zfr+c.fore.damper*(vf+x.leans*tf+o.ground.fr.rise)-barF)
  let nrl := max 0 (c.rear.spring*zrl+c.rear.damper*(vr-x.leans*tr+o.ground.rl.rise)+barR)
  let nrr := max 0 (c.rear.spring*zrr+c.rear.damper*(vr+x.leans*tr+o.ground.rr.rise)-barR)
  -- The gear. A change cuts the drive, and the engine takes the speed of the new gear.
  let wf := axle x.wheels.fl x.wheels.fr
  let wr := axle x.wheels.rl x.wheels.rr
  let share := c.box.front
  let shaft := share*wf+(1-share)*wr
  let now := x.turns*30/pi
  -- Wheels that spin in place reach the speed of the change too early, and then the car would change up and down again and again. So the gearbox waits until the car itself is nearly fast
  -- enough.
  let gear :=
    if 0 < x.cut then x.gear
    else if !g.aids.shift then min p.gear (g.gears.size-1)
    else if g.ups.get! x.gear < now && x.gear+1 < g.gears.size && 0.2 < p.gas && 0.9*g.ups.get! x.gear < x.u/c.radius*g.gears.get! x.gear*30/pi then x.gear+1
    else if 0 < x.gear && shaft*g.gears.get! (x.gear-1)*30/pi < 0.86*g.ups.get! (x.gear-1) then x.gear-1
    else x.gear
  let cut := if gear == x.gear then max 0 (x.cut-dt) else c.box.shift
  let ratio := g.gears.get! gear
  -- The yaw that the steering asks for, and the aid against more than that.
  let ask := x.u*p.steer/(c.base+max 0 g.under*x.u*x.u)
  let most := g.tire.grip*gravity/max 5 x.u
  let over := if g.aids.yaw ≤ 0 || x.u < 5 then 0 else
    let want := clamp (-most) most ask
    let d := x.r-want
    if d.abs < 0.08 || d*x.r < 0 then 0 else d-0.08*sign d
  let gas := if over == 0 then p.gas else p.gas*max 0 (1-6*over.abs)
  -- The engine and the clutch. The clutch opens by itself near the idle speed.
  let pull := gas*g.torque now-(1-gas)*e.drag*now/e.limit
  let idle := e.idle*pi/30
  -- The tires hold the wheels, so a wheel moves as if it were heavier. `firm` is the inertia with this hold, which a sliding tire does not have.
  let (firmF,firmR) := (min (g.firm dt x.u nfl x.slip.fl) (g.firm dt x.u nfr x.slip.fr),min (g.firm dt x.u nrl x.slip.rl) (g.firm dt x.u nrr x.slip.rr))
  let spread := share*share/(2*firmF)+(1-share)*(1-share)/(2*firmR)
  let (clutch,turns) :=
    if 0 < cut then (0,x.turns+(shaft*ratio-x.turns)*min 1 (dt/0.04))
    else
      let bite := clamp 0 1 ((x.turns-idle)/(idle*0.8+1))*c.box.clutch
      let want := (x.turns+dt*pull/e.inertia-shaft*ratio)/(dt*(1/e.inertia+ratio*ratio*spread))
      let t := clamp (-bite) bite want
      (t,x.turns+dt*(pull-t)/e.inertia)
  let turns := max idle turns
  -- The differential moves torque from the fast wheel to the slow one.
  let drive := clutch*ratio
  let tF := share*drive
  let mF := if share ≤ 0 then 0 else g.moved dt tF firmF x.wheels.fl x.wheels.fr
  let tR := (1-share)*drive
  let mR := if 1-share ≤ 0 then 0 else g.moved dt tR firmR x.wheels.rl x.wheels.rr
  let (dfl,dfr) := if share ≤ 0 then (0,0) else (tF/2-mF,tF/2+mF)
  let (drl,drr) := if 1-share ≤ 0 then (0,0) else (tR/2-mR,tR/2+mR)
  let press := p.brake*c.brakes.torque/2
  let bf := press*c.brakes.front
  let br := press*(1-c.brakes.front)
  let aid := g.aids.yaw*over.abs*180/pi
  -- The front wheels point to the side, and damage of the suspension bends them.
  let steer := clamp (-c.lock*pi/180) (c.lock*pi/180) (p.steer+0.02*x.arms)
  let (cs,sn) := (steer.cos,steer.sin)
  let py := x.v+x.r*a
  let (pl,pr) := (x.u-x.r*tf,x.u-x.r*(-tf))
  let (alfl,sifl) := (pl*cs+py*sn,py*cs-pl*sn)
  let (alfr,sifr) := (pr*cs+py*sn,py*cs-pr*sn)
  let side := x.v-x.r*b
  let weak := 1-0.3*x.arms
  let (wfl,xfl,yfl,sfl) := g.roll dt x.wheels.fl o.ground.fl (nfl*weak) alfl sifl dfl (bf*g.fading x.wheels.fl.brake+(if over < 0 then aid else 0)) x.u.abs o.air
  let (wfr,xfr,yfr,sfr) := g.roll dt x.wheels.fr o.ground.fr (nfr*weak) alfr sifr dfr (bf*g.fading x.wheels.fr.brake+(if 0 < over then aid else 0)) x.u.abs o.air
  let (wrl,xrl,yrl,srl) := g.roll dt x.wheels.rl o.ground.rl nrl (x.u-x.r*tr) side drl (br*g.fading x.wheels.rl.brake) x.u.abs o.air
  let (wrr,xrr,yrr,srr) := g.roll dt x.wheels.rr o.ground.rr nrr (x.u+x.r*tr) side drr (br*g.fading x.wheels.rr.brake) x.u.abs o.air
  -- All forces on the body.
  let resist := (drag+g.slow o.ground.fl nfl+g.slow o.ground.fr nfr+g.slow o.ground.rl nrl+g.slow o.ground.rr nrr)*(if x.u < 0 then -1 else min 1 x.u)
  let fxl := xfl*cs-yfl*sn
  let fxr := xfr*cs-yfr*sn
  let fyl := yfl*cs+xfl*sn
  let fyr := yfr*cs+xfr*sn
  let tires := fxl+fxr+xrl+xrr
  let fy := fyl+fyr+yrl+yrr
  let along := (tires-resist)/m-gravity*o.slope
  let across := fy/m+gravity*o.bank
  let heavy := gravity*(1-o.bank*o.bank/2)+x.u*x.r*o.bank
  let moment := a*(fyl+fyr)-b*(yrl+yrr)+tf*(fxr-fxl)+tr*(xrr-xrl)
  let u := x.u+dt*(along+x.r*x.v)
  let v := x.v+dt*(across-x.r*x.u)
  let r := x.r+dt*moment/c.yaw
  let sinks := x.sinks+dt*(heavy+(down-nfl-nfr-nrl-nrr)/m)
  let noses := x.noses+dt*(-tires*c.height-(nfl+nfr)*a+(nrl+nrr)*b+down*(c.aero.front*a-(1-c.aero.front)*b))/c.pitch
  let leans := x.leans+dt*(fy*c.height+(nfl-nfr)*tf+(nrl-nrr)*tr)/c.roll
  let burnt := e.burn*(max 0 (gas*g.torque now*now*pi/30)+4000)*dt/1e6
  {x with
    u, v, r, sinks, noses, leans, turns, gear, cut
    sink := x.sink+dt*sinks, nose := x.nose+dt*noses, lean := x.lean+dt*leans
    wheels := ⟨wfl,wfr,wrl,wrr⟩, fuel := max 0 (x.fuel-burnt), along := along, side := across
    load := ⟨nfl,nfr,nrl,nrr⟩, slip := ⟨sfl,sfr,srl,srr⟩, time := x.time+dt}

/-- Hold the pedals on an open and even plane, and collect nothing on the way. -/
def hold (dt time : Float) (x : State) (p : Pedals) (o : Around := {}) : State := (List.range (time/dt+0.5).toUInt64.toNat).foldl (fun x _ => g.step dt x p o) x

/-- Drive straight on an even plane until `stop` holds: the state at the end and the meters. `time` limits the run. -/
def straight (dt : Float) (x : State) (p : Pedals) (stop : State → Bool) (o : Around := {}) (time : Float := 60) : State × Float := Id.run do
  let mut x := x
  let mut way := 0.0
  for _ in [0:(time/dt).toUInt64.toNat] do
    if stop x then break
    let before := x.u
    x := g.step dt x p o
    way := way+(before+x.u)/2*dt
  return (x,way)
end Rig
end Gamelib.Chassis
