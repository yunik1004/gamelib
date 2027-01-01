import Gamelib.Physics.Chassis.Track

/-! Drivers for the cars of `Gamelib.Physics.Chassis.Motion`. A driver sees the line and the greatest speeds of a course and gives pedals and steering. Skill is a list of numbers: how much of the
grip the driver dares to use, how exact the hands and feet are and how often they brake too late.

`Track.laps` drives alone and gives the time of each round. With `mistake` one round has a late brake, so the difference is the price of it.

Limits: the drivers follow a plan and correct errors. They do not learn the course, look for grip or feel fear. The four examples are guesses and no measurement of people. -/

namespace Gamelib.Chassis

/-- `trust` is the part of the grip that the driver plans with. `share` is the part of the racing line, and zero is the middle of the road. `wobble` is the greatest error of the line in meters.
`lapse` is the chance in percent for each second that the driver brakes too late, and `late` the seconds
of it. `feel` tells how exactly the feet keep the best slip of the tires without aids: one is exact, and with zero the slip is wrong by up to one half. `react` is the time in seconds from the
first sight of a flag to the answer. `room` is
the time gap in seconds that the driver keeps to the car ahead, on top of the way to stop behind it. `bold` is the time gap in seconds below which the driver tries to pass. -/
structure Driver where
  name : String
  trust : Float := 0.95
  share : Float := 1
  wobble : Float := 0.2
  lapse : Nat := 1
  late : Float := 0.2
  feel : Float := 0.9
  react : Float := 0.3
  room : Float := 0.03
  bold : Float := 0.8
  deriving Repr, BEq, Inhabited

namespace Driver
/-- Four examples from weak to strong. -/
def novice : Driver := {name := "novice", trust := 0.7, share := 0.6, wobble := 0.9, lapse := 6, late := 0.35, feel := 0.35, react := 0.9, room := 0.09, bold := 0.3}
/-- A driver who knows the way and still makes mistakes. -/
def club : Driver := {name := "club", trust := 0.8, share := 0.85, wobble := 0.5, lapse := 3, late := 0.3, feel := 0.6, react := 0.6, room := 0.06, bold := 0.5}
/-- A fast driver with rare mistakes. -/
def quick : Driver := {name := "quick", trust := 0.89, wobble := 0.25, lapse := 1, late := 0.25, feel := 0.8, react := 0.4, room := 0.04, bold := 0.8}
/-- A driver without lapses, close to the limit. -/
def ace : Driver := {name := "ace", trust := 0.96, wobble := 0.12, lapse := 0, late := 0.2, feel := 0.95, react := 0.25, room := 0.025, bold := 1}
/-- The four drivers from slow to fast. -/
def ladder : List Driver := [novice,club,quick,ace]

/-- The errors of a driver. They change once in each second. `feet` is the error of the slip under gas and brake. -/
structure Slip where
  side : Float := 0
  feet : Float := 0
  late : Float := 0
  deriving Repr, Inhabited
/-- Draw the next mistake. -/
def slip (dr : Driver) (dice : Lab.Dice) : Slip × Lab.Dice :=
  let (a,dice) := dice.roll 2001
  let (b,dice) := dice.roll 2001
  let (late,dice) := dice.chance dr.lapse
  ({side := dr.wobble*(a.real/1000-1), feet := (1-dr.feel)*(b.real/1000-1)*0.5, late := if late then dr.late else 0},dice)

/-- Wishes from outside: meters to the left of the line, a limit of the speed in m/s, and the part of the planned speed. -/
structure Wish where
  aside : Float := 0
  limit : Float := 200
  part : Float := 1
  deriving Repr, Inhabited

/-- The part of a pedal that the feet keep at this slip. -/
@[inline] private def lift (want slip : Float) : Float := max 0 (min 1 (1-4*(slip-want)))
/-- What a driver does in one step. `grip` is the present friction divided by that of the plan. The speed of a corner grows with its root. -/
def act (dr : Driver) (t : Track) (g : Rig) (plan : Track.Pace) (x : Track.Ride) (e : Slip) (grip : Float) (o : Wish := {}) : Pedals :=
  let c := g.car
  let y := x.car
  let u := max 3 y.u
  let reach := 5+0.32*u
  let beta := if y.u < 3 then 0 else (y.v/y.u).atan
  -- The bend of the wished way, and the way back to it.
  let soon := t.fit (x.s+0.1*u)
  let half := max 0 (t.read t.width x.s/2-c.width/2)
  let aim := max (-half) (min half (t.blend t.line (t.fit (x.s+0.05*u))*dr.share+o.aside+e.side))
  let heading := t.blend t.slant soon*dr.share+((aim-x.d)/reach).atan*1.4
  let bend := t.blend t.curl soon*dr.share+t.blend t.bend soon*(1-dr.share)
  let error := heading-(x.turn+beta)
  let wish := u*(bend+1.6*error/reach)
  -- The wished side force gives the slip of the front tires. The wheels point this slip away from the direction in which the front axle moves, so the hands steer against a slide by themselves.
  let most := plan.friction*grip*(gravity+air*c.aero.down*u*u/(c.mass+y.fuel))
  let need := wish*u/most
  let part := min 0.985 need.abs
  let slip := g.peak*(1-(1-part).cbrt)*(if need < 0 then -1 else 1)
  -- If the rear slides, a good driver takes the front back until it holds again.
  let tail := ((y.v-y.r*c.tail)/u/g.peak).abs
  let slip := slip*(1-dr.feel*max 0 (min 1 (3*(tail-0.8))))
  let ref := part*most/u*(if need < 0 then -1 else 1)
  let steer := (y.v+y.r*c.nose)/u+slip+0.15*(ref-y.r)
  -- The speed of the plan here and a little later.
  let scale := (dr.trust*grip).sqrt*o.part
  let here := t.fit (x.s+u*(0.05-e.late))
  let plan0 := t.blend plan.most here*scale
  let plan1 := t.blend plan.most (t.fit (here+0.12*u))*scale
  -- A way that needs more than the grip asks for less speed.
  let v := min (min o.limit plan0) (if need.abs < 0.97 then 200 else u*(0.97/min 1.3 need.abs).sqrt)
  let slow := max 0 ((plan0*plan0-plan1*plan1)/(0.24*u))
  let slow := if o.limit < 0.94*plan0 then 0 else slow
  let over := y.u-v
  -- The feet keep the slip near the best one.
  let want := 0.88+e.feet
  let brakes := c.brakes.torque/c.radius/(c.mass+y.fuel)
  let brake := if over < -0.3 then 0 else max 0 (min 1 ((slow+4*(over+0.3)-air*c.aero.drag*u*u/(c.mass+y.fuel))/brakes))
  let brake := if 0 < g.aids.brake then brake else brake*(max 0.15 (lift want (max (max y.slip.fl y.slip.fr) (1.15*max y.slip.rl y.slip.rr))))
  let pushed := if c.box.front ≤ 0 then max y.slip.rl y.slip.rr else if 1 ≤ c.box.front then max y.slip.fl y.slip.fr else y.slip.most
  let gas := if 0 < brake then 0 else max 0 (min 1 (0.15-1.5*over))
  let gas := if 0 < g.aids.gas then gas else gas*(max 0.05 (lift want pushed))
  {steer, gas, brake}
end Driver

namespace Track
variable (t : Track)

/-- The friction that a driver expects here, divided by that of the plan: the temperature, the wear and the water of the tires on the line ahead. -/
def feelGrip (g : Rig) (plan : Pace) (w : Water) (x : Ride) (aside : Float := 0) : Float :=
  let c := g.tire
  let wheels := x.car.wheels
  let part (a : Wheel) : Float := c.warmth a.temp*c.tread a.wear
  -- The weaker axle decides.
  let state := min (part wheels.fl+part wheels.fr) (part wheels.rl+part wheels.rr)/2
  let wet (ahead : Float) : Float := let s := t.fit (x.s+ahead); w.get! (t.cell s (t.read t.line s+aside))
  let water := max (max (wet 2) (wet 30)) (wet (min 100 (2*x.car.u)))
  c.grip*c.laden ((g.car.mass+x.car.fuel)*gravity/4)*state*c.wade water*(1-0.15*x.car.arms)/plan.friction

/-- A run alone: the state of the car at the end, the seconds of each round and a trace with one entry for each tenth of a second if `trace` holds. -/
structure Run where
  last : Ride
  rounds : Array Float
  trace : Array Ride := #[]
  deriving Inhabited

/-- Drive rounds alone. The car starts on the line with nine tenths of the speed of the plan. `mistake` holds a place and a time: in round two, the driver brakes so many seconds too late in the
150 meters after this place. -/
def laps (g : Rig) (dr : Driver) (rounds : Nat) (seed : Nat := 1) (fuel : Float := 30) (water : Option Water := none) (mistake : Option (Float × Float) := none)
    (trace : Bool := false) (dt : Float := 0.01) (temp : Float := 80)
    (limit : Float := 240) : Run := Id.run do
  let plan := t.pace g fuel
  let w := water.getD (t.flood 0)
  let mut x : Ride := {d := t.read t.line 0*dr.share, car := g.still (plan.flow.get! 0*0.9) fuel temp}
  let mut dice := Lab.Dice.ofSeed seed
  let mut e : Driver.Slip := {}
  let mut out := #[]
  let mut seen := #[]
  let mut start := 0.0
  let beat := (1/dt).round.toUInt64.toNat
  let mut grip := 1.0
  let mut now := 0.0
  for i in [0:(limit*rounds.real/dt).toUInt64.toNat] do
    if i%beat == 0 then (e,dice) := dr.slip dice
    if i%5 == 0 then grip := t.feelGrip g plan w x
    let e' := match mistake with
      | some (place,late) => if x.round == 1 && place ≤ x.s && x.s < place+150 then {e with late} else e
      | none => e
    let round := x.round
    let before := x.s
    x := t.rescue g (t.move g dt w x (dr.act t g plan x e' grip))
    now := now+dt
    if trace && i%10 == 0 then seen := seen.push x
    if round < x.round then
      -- The line lies between two steps.
      let over := x.s/max 0.01 (x.s+t.length-before)*dt
      out := out.push (now-over-start)
      start := now-over
      if out.size == rounds then break
  return {last := x, rounds := out, trace := seen}
end Track
end Gamelib.Chassis
