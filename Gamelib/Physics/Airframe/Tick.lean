import Gamelib.Physics.Airframe.Air

/-! One step of a flight: forces and moments of all surfaces, engines and wheels, and the motion of a rigid body.

`Flight.step` moves the flight by one tick. Near the ground it takes four smaller steps, because the springs of the wheels are stiff. The slow parts, such as the density, the wind, the ground
below, the mass and the ice, change four times per second.

Limits: a stopped propeller makes no drag, and the parts of a propeller do not act as a gyroscope. The ground below the aircraft is a slope that is measured four times per second, so a sharp
cliff can be missed by a few meters. A strip is flat.
Wheels off a strip roll badly, and a wheel that is faster than `Rules.rough` there breaks. -/

namespace Gamelib.Airframe
open Blockout (Vec Frame)

/-- Why a flight ended before the engine stopped at its goal. -/
inductive Loss where
  /-- The aircraft hit the ground with a part that is no wheel, or sank too fast onto its wheels. -/
  | struck
  | hard
  /-- A wheel was too fast on ground that is no strip. -/
  | rough
  /-- The load factor or the speed broke the aircraft. -/
  | broke
  | flutter
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Numbers of the step that no aircraft owns. -/
structure Rules where
  tick : Float := 0.02
  /-- The seconds that the engine, the flaps and the wheels need for the full way. -/
  spool : Float := 1.5
  flapTime : Float := 6
  gearTime : Float := 6
  /-- The drag of rolling off a strip and the greatest speed there in m/s. -/
  mud : Float := 0.25
  rough : Float := 12
  /-- Each millimeter of ice lowers the stall angle by these degrees, adds this drag coefficient to the wing and this mass in kilograms to each square meter. -/
  iceStall : Float := 0.35
  iceDrag : Float := 0.0022
  iceMass : Float := 0.25
  /-- Ice in millimeters that closes a probe without heat. -/
  probeIce : Float := 1.5
  /-- Ice that melts in warm air in millimeters per second. -/
  melt : Float := 0.03
  deriving Repr, BEq, Inhabited

/-- One aircraft in one weather over one land. -/
structure Flight where
  craft : Airframe
  land : Land := {}
  weather : Weather := {}
  rules : Rules := {}
  load : Float := 0
  /-- The engine with this number stops at this time in seconds. -/
  fails : Option (Nat × Float) := none
  deriving Inhabited

/-- What changes slowly. -/
structure Slow where
  density : Float := seaDensity
  wind : Vec := {}
  /-- The height of the ground below, and its rise to the east and to the north for each meter. -/
  soil : Float := 0
  east : Float := 0
  north : Float := 0
  below : Vec := {}
  field : Option Nat := none
  mass : Mass := {}
  cloud : Bool := false
  deriving Repr, Inhabited

/-- The state of a flight. The place of `frame` is the center of mass. `velocity` belongs to the world and `spin` to the axes of the body, in radians per second. -/
structure State where
  frame : Frame := {}
  velocity : Vec := {}
  spin : Vec := {}
  fuel : Float := 0
  power : Float := 0
  /-- The speed that the propeller adds to the air in its disk. -/
  wash : Float := 0
  flaps : Float := 0
  gear : Float := 1
  ice : Float := 0
  probe : Float := 0
  /-- The pressure that a closed probe keeps, in Pa above the outer pressure at sea level. -/
  held : Option Float := none
  gust : Vec := {}
  twist : Float := 0
  seed : UInt64 := 0
  ticks : Nat := 0
  slow : Slow := {}
  dead : Option Nat := none
  /-- Results of the last step: the angle of attack and of sideslip in degrees, the load factor, the airspeed, the stalled part of the wing on the left and on the right and the thrust of all
  engines. -/
  attack : Float := 0
  slip : Float := 0
  gees : Float := 1
  speed : Float := 0
  left : Float := 0
  right : Float := 0
  thrust : Float := 0
  /-- A wheel touches the ground. -/
  rolls : Bool := false
  /-- The greatest sinking speed at a touch of the ground. -/
  touch : Float := 0
  loss : Option Loss := none
  deriving Repr, Inhabited

namespace State
variable (s : State)

/-- The place of the center of mass. -/
def at_ : Vec := s.frame.at_
/-- Bank to the right, pitch above the horizon and compass course of the nose, in degrees. -/
def bank : Float := s.frame.ey.z.atan2 s.frame.ez.z/rad
/-- The angle of the nose above the horizon in degrees. -/
def pitch : Float := (clamp (-1) 1 s.frame.ex.z).asin/rad
/-- The compass course of the nose. -/
def nose : Float := courseOf s.frame.ex
/-- The compass course of the way over the ground. -/
def track : Float := courseOf s.velocity
/-- The height over the ground in meters. -/
def over : Float := s.frame.at_.z - (s.slow.soil + s.slow.east*(s.frame.at_.x-s.slow.below.x) + s.slow.north*(s.frame.at_.y-s.slow.below.y))
/-- The airspeed that gives the same pressure at sea level. The formulas for lift and strength use it. -/
def even : Float := s.speed*(s.slow.density/seaDensity).sqrt
end State

/-- The speed that an ideal propeller adds in its disk, one step of Newton from `guess`. The thrust is then `2·ρ·A·v·(V+v)` for the speed `V`. -/
@[inline] def inflow (power rho disk v guess : Float) : Float :=
  let k := 2*rho*(0.7853981633974483*disk*disk)
  let x := max 0.5 guess
  let t := v+x
  -- The answer is never above the speed of the air in a standing propeller.
  clamp 0 (power/k).cbrt (x-(k*x*t*t-power)/(k*t*(t+2*x)))

namespace Flight
variable (f : Flight)

/-- The time of a state. -/
def seconds (s : State) : Float := s.ticks.real*f.rules.tick

/-- The height of the ground at a place, with the strip if the place is on one. -/
def soil (s : State) (p : Vec) : Float × Option Field := match s.slow.field.bind (f.land.fields[·]?) with
  | some x => if x.holds p then (x.at_.z,some x) else (s.slow.soil + s.slow.east*(p.x-s.slow.below.x) + s.slow.north*(p.y-s.slow.below.y),none)
  | none => (s.slow.soil + s.slow.east*(p.x-s.slow.below.x) + s.slow.north*(p.y-s.slow.below.y),none)

/-- Renew the slow parts for `dt` seconds. -/
def refresh (s : State) (dt : Float) (heat : Bool) : State :=
  let p := s.frame.at_
  let w := f.weather
  let h := f.land.height p.x p.y
  let east := (f.land.height (p.x+20) p.y-h)/20
  let north := (f.land.height p.x (p.y+20)-h)/20
  let wind := w.wind p.z
  let over := max 0 (p.z-h)
  let rise := if w.slopes == 0 then 0 else w.slopes*(wind.x*east+wind.y*north)*(-over/w.fade).exp
  let cold := w.freezes p.z
  let t := temperature p.z w.warm
  let grown := if cold then w.ice/60*dt else if 1 < t then -f.rules.melt*dt else 0
  let shed := if heat then f.craft.boots*dt else 0
  let ice := max 0 (s.ice+grown-shed)
  let probe := if heat && f.craft.probe then 0 else max 0 (s.probe+grown)
  let held := if f.rules.probeIce ≤ probe then s.held.or (some (pressure p.z-pressure 0+0.5*seaDensity*s.even*s.even)) else none
  let m := f.craft.massWith s.fuel f.load
  let m := if ice == 0 then m else {m with mass := m.mass+ice*f.rules.iceMass*f.craft.wingArea}
  let field := f.land.fields.findIdx? fun x => let q := p-x.at_; q.x*q.x+q.y*q.y < x.length*x.length
  {s with ice,probe,held,slow := {density := density p.z w.warm,wind := {wind with z := rise},soil := h,east,north,below := p,field,mass := m,cloud := w.foggy p.z}}

/-- The part of the power that an engine gives in air of this density. -/
def _root_.Gamelib.Airframe.Motor.breath (m : Motor) (rho : Float) : Float :=
  let full := if m.critical == 0 then seaDensity else density m.critical
  let part := min 1 (rho/full)
  max 0 (1.132*part-0.132)
/-- The part of the engine power that the propeller turns into thrust times the speed of the air in its disk. -/
def _root_.Gamelib.Airframe.Motor.use (m : Motor) (v : Float) : Float := let d := v/m.best-1; m.efficiency*max 0.3 (1-m.loss*d*d)

/-- One small step of `dt` seconds. -/
def small (stick : Stick) (dt : Float) (s : State) : State := Id.run do
  let a := f.craft
  let r := f.rules
  let g := s.frame
  let rho := s.slow.density
  let m := s.slow.mass
  let c := m.center
  let air := s.velocity-(s.slow.wind+s.gust)
  let u := g.dirLocal air
  let v := air.length
  let w := s.spin
  let over := s.over
  -- The engines share one speed, so one calculation gives the thrust of each.
  let mut thrust := 0
  let mut wash := s.wash
  let mut force : Vec := {}
  let mut turn : Vec := {}
  let mut jet := 0
  let mut burn := 0
  let ahead := max 0 u.x
  for h : i in [0:a.motors.size] do
    let e := a.motors[i]
    unless s.dead == some i || s.fuel ≤ 0 do
      let p := e.power*e.breath rho*s.power
      burn := burn + p*e.burn
      let used := p*e.use ahead
      wash := inflow used rho e.disk ahead (if i == 0 then s.wash else wash)
      let t := 2*rho*0.7853981633974483*e.disk*e.disk*wash*(ahead+wash)
      thrust := thrust+t
      jet := max jet (t/(0.7853981633974483*e.disk*e.disk))
      force := {force with x := force.x+t}
      let d := e.at_-c
      -- The propeller turns to the right, so the engine rolls the aircraft to the left.
      turn := ⟨turn.x-p/(e.rpm*0.10471975511965977),turn.y+d.z*t,turn.z-d.y*t⟩
  -- The surfaces. A gust that differs from tip to tip acts like a slow roll.
  let rolled : Vec := {w with x := w.x+s.twist/a.span}
  let near := if a.span*1.5 < over then 1 else let k := 16*max 0.05 (over/a.span); k*k/(1+k*k)
  let mut lifts := 0
  let mut areas := 0
  let mut left := 0
  let mut right := 0
  for x in a.surfaces do
    let d := x.at_-c
    let local_ := u+rolled.cross d
    let n := local_.dot x.normal
    -- The slipstream makes the air faster and does not change the flow across the surface.
    let q := local_.x*local_.x + (if x.washed == 0 || local_.x < 0 then 0 else x.washed*2*jet/rho)
    let fast := if local_.x < 0 then local_.x else q.sqrt
    let square := fast*fast+n*n
    if square < 0.01 then continue
    let (shift,early,extra) := x.moved {stick with flaps := s.flaps}
    let shift := if x.downwash == 0 || areas == 0 then shift else shift-x.downwash*lifts/areas
    -- The slipstream turns around the body and pushes the fin.
    let shift := if a.swirl == 0 || x.normal.y.abs < 0.9 then shift else shift - a.swirl*jet/(jet+0.5*rho*ahead*ahead+1)
    let angle := (-n).atan2 fast/rad
    let (l,k,part) := x.coefficients angle shift early (if x.wing then s.ice*r.iceStall else 0) near
    let k := k+extra+(if x.wing then s.ice*r.iceDrag else 0)
    if x.wing then
      lifts := lifts+l*x.area
      areas := areas+x.area
      if x.at_.y < 0 then right := max right part else left := max left part
    let size := 0.5*rho*x.area*square.sqrt
    -- Lift stands at a right angle to the flow, and drag goes with it.
    let along := size*(-n*l-fast*k)
    let across := size*(fast*l-n*k)
    let fx : Vec := ⟨along+across*x.normal.x,across*x.normal.y,across*x.normal.z⟩
    force := force+fx
    turn := turn+d.cross fx
  -- The body.
  let half := 0.5*rho*v
  let drag := a.body+a.legs*(if a.retracts then s.gear else 1)
  force := force-(⟨half*drag*u.x,half*a.flank*u.y,half*a.flank*u.z⟩ : Vec)
  let gees := force.z/(m.mass*gravity)
  -- The wheels.
  let mut loss := s.loss
  let mut rolls := false
  let mut touch := s.touch
  let mut world := g.dir force
  let mut held : Vec := {}
  if over < 12 then
    if 0.9 < s.gear then
      for x in a.wheels do
        let d := x.at_-c
        let p := g.toWorld d
        let (h,strip) := f.soil s p
        let deep := h-p.z
        if 0 < deep then
          let speed := s.velocity+g.dir (w.cross d)
          if !s.rolls then touch := max touch (-speed.z)
          if a.sturdy < -speed.z && !s.rolls then loss := loss.or (some .hard)
          let push := max 0 (x.spring*deep-x.damper*speed.z)
          rolls := true
          let ahead := g.ex.flat.unit
          let ahead := if x.steers then (ahead.scale 1 - (⟨-ahead.y,ahead.x,0⟩ : Vec).scale (0.35*stick.yaw/(1+0.05*v))).unit else ahead
          let side : Vec := ⟨-ahead.y,ahead.x,0⟩
          let along := speed.dot ahead
          let across := speed.dot side
          let (roll,grip) := match strip with | some x => (x.rolling,x.grip) | none => (r.mud,0.4)
          if strip.isNone && r.rough < speed.length then loss := loss.or (some .rough)
          let hold := roll+(if x.brakes then stick.brake*grip else 0)
          let k : Vec := ahead.scale (-push*hold*clamp (-1) 1 (along/0.3)) + side.scale (-push*(grip+0.2)*clamp (-1) 1 (across/0.6)) + ⟨0,0,push⟩
          world := world+k
          held := held+d.cross (g.dirLocal k)
    for p in a.frail do
      let q := g.toWorld (p-c)
      if q.z < (f.soil s q).1 then loss := loss.or (some .struck)
  if a.strength.1 < gees || gees < a.strength.2 then unless rolls do loss := loss.or (some .broke)
  if a.never*a.never*seaDensity < v*v*rho then loss := loss.or (some .flutter)
  -- The motion of the body. The new speed moves the place.
  let twisted := turn+held
  let i := m.inertia
  let gyro := w.cross ⟨i.x*w.x,i.y*w.y,i.z*w.z⟩
  let w : Vec := ⟨w.x+dt*(twisted.x-gyro.x)/i.x,w.y+dt*(twisted.y-gyro.y)/i.y,w.z+dt*(twisted.z-gyro.z)/i.z⟩
  let velocity := s.velocity+(world.scale (1/m.mass)-(⟨0,0,gravity⟩ : Vec)).scale dt
  -- Turn the axes by the exact rotation of this step.
  let rate := w.length
  let next : Frame := if rate < 1e-9 then g else
    let axis := (g.dir w).scale (1/rate)
    let (sin,cos) := ((rate*dt).sin,(rate*dt).cos)
    let turned (v : Vec) : Vec := v.scale cos+(axis.cross v).scale sin+axis.scale (axis.dot v*(1-cos))
    let ez := turned g.ez
    let ex := (turned g.ex)
    let ex := (ex-ez.scale (ex.dot ez)).unit
    let ez := ez.unit
    {at_ := g.at_,ex,ey := ez.cross ex,ez}
  return {s with
    frame := {next with at_ := g.at_+velocity.scale dt},velocity,spin := w,fuel := max 0 (s.fuel-burn*dt),wash,thrust,gees,loss,touch
    attack := if v < 1 then 0 else (-u.z).atan2 u.x/rad,slip := if v < 1 then 0 else (u.y/v).asin/rad,speed := v,left,right,rolls}

/-- Move a value toward a goal by at most `most`. -/
@[inline] def near (x goal most : Float) : Float := if x+most < goal then x+most else if goal < x-most then x-most else goal

/-- One tick. A lost flight does not move. -/
def step (stick : Stick) (s : State) : State :=
  if s.loss.isSome then s else
  let r := f.rules
  let w := f.weather
  let dt := r.tick
  let every := max 1 (0.25/dt).round.toUInt64.toNat
  let s := if s.ticks % every = 0 then f.refresh s (every.real*dt) stick.heat else s
  let (x,y,z,k,seed) := noise s.seed
  let over := s.over
  let size := w.rough+(if w.low == 0 || 300 ≤ over then 0 else w.low*(1-max 0 over/300)*s.slow.wind.length)
  let (gust,twist) := if size == 0 then (({} : Vec),0) else
    let keep := 1-dt/w.scale
    -- The mean square of `noise` is one third.
    let kick := size*(6*dt/w.scale).sqrt
    let calm := if over < 30 then max 0 over/30 else 1
    (⟨s.gust.x*keep+kick*x,s.gust.y*keep+kick*y,s.gust.z*keep+kick*z*0.7*calm⟩,s.twist*keep+kick*k*0.6*calm)
  let dead := match f.fails with | some (i,t) => if t ≤ f.seconds s then some i else s.dead | none => s.dead
  let s := {s with
    seed,gust,twist,dead,flaps := near s.flaps stick.flaps (dt/r.flapTime),gear := near s.gear (if stick.gear then 1 else 0) (dt/r.gearTime)
    power := near s.power (clamp 0 1 stick.throttle) (dt/r.spool)}
  let s := if over < 12 then f.small stick (dt/4) (f.small stick (dt/4) (f.small stick (dt/4) (f.small stick (dt/4) s))) else f.small stick dt s
  {s with ticks := s.ticks+1}

/-- Hold the stick for some ticks. -/
def hold (stick : Stick) (n : Nat) (s : State) : State := n.fold (fun _ _ s => f.step stick s) s

/-- A flight that begins in the air at `p` with an airspeed, a course, a pitch and an angle of the way over the horizon. -/
def aloft (p : Vec) (speed heading : Float) (climb : Float := 0) (pitch : Float := 0) (fuel : Float := 50) (seed : Nat := 1) : State :=
  let d := course heading
  let c := (pitch*rad).cos
  let ex : Vec := ⟨d.x*c,d.y*c,(pitch*rad).sin⟩
  let ey : Vec := ⟨-d.y,d.x,0⟩
  let wind := f.weather.wind p.z
  let v : Vec := (⟨d.x*(climb*rad).cos,d.y*(climb*rad).cos,(climb*rad).sin⟩ : Vec).scale speed
  let s : State := {frame := ⟨p,ex,ey,ex.cross ey⟩,velocity := v+wind,fuel,seed := Lab.scramble seed.toUInt64,speed,gear := if f.craft.retracts then 0 else 1}
  f.refresh s 0 false

/-- An aircraft that stands on a strip `along` meters from its middle, ready to start along `heading`, which is the course of the strip or its opposite. -/
def parked (field : Field) (heading along fuel : Float) (seed : Nat := 1) : State :=
  let m := f.craft.massWith fuel f.load
  let low := f.craft.wheels.foldl (fun h w => min h w.at_.z) 0
  let d := course heading
  let p := field.at_+d.scale along
  let s := {f.aloft {p with z := field.at_.z+m.center.z-low} 0 heading 0 0 fuel seed with velocity := {},gear := 1}
  f.hold {brake := 1} (2/f.rules.tick).toUInt64.toNat {s with speed := 0}

end Flight
end Gamelib.Airframe
