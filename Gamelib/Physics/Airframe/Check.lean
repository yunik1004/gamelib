import Gamelib.Physics.Airframe.Pilot
import Gamelib.Verification.Balance.Lab

/-! Checks of a hangar and of flights: a flight test that compares the steps with the formulas, orders that no aircraft can fly, fuel that is too short, a crash without a sign and an assistance
that flies alone.

`refuses` uses the formulas of `Numbers`, so it answers at once and with a margin that you choose. It does not know the turbulence, the ice or the skill of the pilot. Fly the order with
`Pilot.fly` for these. -/

namespace Gamelib.Airframe
open Blockout (Vec Frame)

/-! ## A flight test -/

/-- The results of a steady flight. -/
structure Steady where
  speed : Float
  climb : Float
  /-- Degrees per second to the right, and the load factor. -/
  turning : Float
  gees : Float
  /-- Fuel in kilograms for each second, and the throttle. -/
  burning : Float
  throttle : Float
  state : State
  deriving Inhabited

/-- Fly with an ideal hand at an airspeed and a bank for `settle` seconds and then measure for 20 seconds. The throttle stays at `throttle`. Without a throttle, the hand finds the one for level
flight. -/
def Flight.steady (f : Flight) (height speed : Float) (throttle : Option Float := none) (bank : Float := 0) (fuel : Float := 50) (settle : Float := 90) : Steady := Id.run do
  let m := f.craft.massWith fuel f.load
  let (pitches,rolls) := f.craft.handling m speed
  let dt := f.rules.tick
  let mut s := f.aloft ⟨0,0,height⟩ speed 0 0 (f.craft.attackFor m.mass speed) fuel
  let mut gas := throttle.getD 0.5
  let mut hold := s.pitch
  let mut trim := 0
  let mut from_ := s
  let mut turned := 0
  let mut gees := 0
  let count := (20/dt).round.toUInt64.toNat
  let first := (settle/dt).round.toUInt64.toNat
  for k in [0:first+count] do
    if k == first then from_ := s
    let slow := speed-s.speed
    -- The pitch keeps the speed if the throttle is fixed, and else the height.
    let wish := if throttle.isSome then -slow*1.5 else clamp (-6) 6 ((height-s.at_.z)*0.3-s.velocity.z*1.5)
    hold := clamp (-25) 25 (hold+wish*dt*0.3)
    if throttle.isNone then gas := clamp 0 1 (gas+slow*0.03*dt)
    let error := (hold+wish-s.pitch)*rad
    trim := clamp (-0.9) 0.9 (trim+error*dt*2)
    let stick : Stick := {
      roll := clamp (-1) 1 (((bank-s.bank)*rad*2-0.4*s.spin.x)/rolls),pitch := clamp (-1) 1 ((error*6+3*s.spin.y)/pitches),yaw := clamp (-1) 1 (-0.12*s.slip)
      trim,throttle := if throttle.isSome then gas else clamp 0 1 (gas+slow*0.1),gear := !f.craft.retracts}
    let before := s.nose
    s := f.step stick s
    if first ≤ k then
      turned := turned+turnTo before s.nose
      gees := gees+s.gees
  let time := count.real*dt
  return {speed := (from_.speed+s.speed)/2,climb := (s.at_.z-from_.at_.z)/time,turning := turned/time,gees := gees/count.real,burning := (from_.fuel-s.fuel)/time,throttle := s.power,state := s}

/-- Pull the nose up slowly without power from level flight and give the least airspeed at which the wing still carried the weight. -/
def Flight.stallTest (f : Flight) (height : Float) (flaps : Float := 0) (fuel : Float := 50) : Float := Id.run do
  let m := (f.craft.massWith fuel f.load).mass
  let start := 1.4*f.craft.stallSpeed m (density height f.weather.warm) flaps
  let mut s := {f.aloft ⟨0,0,height⟩ start 0 0 (f.craft.attackFor m start flaps) fuel with flaps}
  let mut least := start
  let mut hold := s.pitch
  for _ in [0:(60/f.rules.tick).toUInt64.toNat] do
    -- Keep the height, so the load factor stays near one while the speed falls.
    hold := clamp (hold-1) (hold+1) (hold+(clamp (-3) 3 (-s.velocity.z))*f.rules.tick*3)
    let error := (hold-s.pitch)*rad
    s := f.step {pitch := clamp (-1) 1 (error*8+0.6*s.spin.y),trim := clamp (-1) 1 (0.05*(hold-s.pitch)+0.3),roll := clamp (-1) 1 (-0.03*s.bank-0.3*s.spin.x),yaw := -0.1*s.slip,flaps} s
    if 0.98 ≤ s.gees && s.speed < least then least := s.speed
    if 0.6 < max s.left s.right then break
  return least

/-- The seconds between two peaks of the speed after a push in a glide with a still stick, and the height of the second peak over the mean as a part of the first one. A part below one is a motion
that calms down. -/
def Flight.waves (f : Flight) (height speed : Float) (fuel : Float := 50) : Float × Float := Id.run do
  let t := f.steady height speed (some 0) 0 fuel
  let trim := clamp (-1) 1 (Id.run do
    -- The stick that keeps the pitch still, found by halves.
    let mut low : Float := -1
    let mut high : Float := 1
    for _ in [0:16] do
      let mid := (low+high)/2
      let s := f.hold {trim := mid,gear := !f.craft.retracts} (2/f.rules.tick).toUInt64.toNat {t.state with spin := {}}
      if s.pitch < t.state.pitch then low := mid else high := mid
    return (low+high)/2)
  let mut s := {t.state with velocity := t.state.velocity.scale 1.12}
  let mut peaks : Array (Float × Float) := #[]
  let mut last := s.speed
  let mut up := false
  for k in [0:(100/f.rules.tick).toUInt64.toNat] do
    s := f.step {trim,roll := clamp (-1) 1 (-0.03*s.bank-0.3*s.spin.x),yaw := -0.1*s.slip,gear := !f.craft.retracts} s
    if up && s.speed < last then peaks := peaks.push (k.real*f.rules.tick,last)
    if s.speed != last then up := last < s.speed
    last := s.speed
  let some (a,x) := peaks[0]? | return (0,0)
  let some (b,y) := peaks[1]? | return (0,0)
  let some (_,z) := peaks[2]? | return (b-a,0)
  -- Three peaks give the decay without the mean.
  return (b-a,if (x-y).abs < 1e-9 then 0 else (y-z)/(x-y))

/-- Knock the nose up by five degrees and give the part of this change of the angle of attack that remains after each half second. -/
def Flight.nods (f : Flight) (height speed : Float) (fuel : Float := 50) : List Float := Id.run do
  let t := f.steady height speed (some 0) 0 fuel
  let g := t.state.frame
  let s := t.state
  let hit := {s with frame := g.turn g.at_ g.ey (-5)}
  let some trim := (List.range 201).map (fun k => k.real/100-1) |>.find? fun x => (f.small {trim := x,gear := !f.craft.retracts} 0.02 s).spin.y ≤ s.spin.y | return []
  let half := (0.5/f.rules.tick).round.toUInt64.toNat
  let mut a := hit
  let mut b := s
  let mut out := []
  for _ in [0:6] do
    a := f.hold {trim,gear := !f.craft.retracts} half a
    b := f.hold {trim,gear := !f.craft.retracts} half b
    out := ((a.attack-b.attack)/5) :: out
  return out.reverse

/-! ## Orders and a hangar -/

/-- What an order asks of an aircraft. -/
structure Demand where
  name : String
  load : Float
  /-- The way over the ground in meters, the wind against it and the height that the route needs. -/
  distance : Float
  against : Float := 0
  over : Float := 1000
  start : Field
  goal : Field
  /-- The wind across the strips at the start and at the goal in m/s, the greater one. -/
  cross : Float := 0
  /-- Minutes of fuel that must remain, and the factor for the length of the strips and for the wind across them. -/
  reserve : Float := 30
  spare : Float := 1.4
  warm : Float := 0
  deriving Repr, Inhabited

/-- The fuel in kilograms for a demand at the speed of the longest range, but at most 90 percent of the top speed, with the reserve and with 10 percent for the climb. -/
def fuelFor (a : Airframe) (d : Demand) : Float :=
  let m := a.empty.mass+d.load+a.tank.mass*0.7
  let rho := density d.over d.warm
  let v := min (a.topSpeed m rho*0.9) (a.rangeSpeed m rho d.against)
  let time := d.distance/max 5 (v-d.against)
  (time*1.1+d.reserve*60)*a.burning m v rho

/-- The reasons why an aircraft cannot take an order. -/
def refuses (a : Airframe) (d : Demand) : List String :=
  let fuel := a.fuelFor d
  let m := a.massWith fuel d.load
  let bad (c : Bool) (s : String) := if c then [s] else []
  bad (a.hold.mass < d.load) "load" ++ bad (a.tank.mass < fuel) "fuel" ++ bad (a.heaviest < m.mass) "mass" ++
  bad (m.center.x < a.center.1 || a.center.2 < m.center.x) "balance" ++
  bad (a.ceiling m.mass d.warm < d.over) "height" ++
  bad (d.start.length < d.spare*a.startRoll m.mass d.start (density d.start.at_.z d.warm)) "start" ++
  bad (d.goal.length < d.spare*a.stopRoll m.mass d.goal (density d.goal.at_.z d.warm)) "landing" ++
  bad (a.crossWind (1.3*a.stallSpeed m.mass seaDensity 1) < d.spare*d.cross) "cross wind"

/-- Orders that no aircraft of the hangar can fly, with the reasons of each aircraft. -/
def orphans (hangar : List Airframe) (l : List Demand) : List (String × List (String × List String)) :=
  l.filterMap fun d => if hangar.any fun a => (a.refuses d).isEmpty then none else some (d.name,hangar.map fun a => (a.name,a.refuses d))
/-- Aircraft that can fly no order. -/
def grounded (hangar : List Airframe) (l : List Demand) : List String := (hangar.filter fun a => l.all fun d => !(a.refuses d).isEmpty).map (·.name)

/-- The least height in meters between the ground and the usual approach along `into`, from the gate to 300 meters before the strip. -/
def Land.approach (l : Land) (goal : Nat) (into : Float) : Float :=
  let f := l.fields[goal]!
  let d := course into
  (List.range 31).foldl (init := 1e6) fun low k =>
    let s := 300+100*k.real
    let p := f.at_-d.scale (f.length/2+s)
    min low (f.at_.z+200*s/3300-l.height p.x p.y)

/-! ## Flights -/

/-- A lost flight in which no sign warned the player: none began at least `seconds` before the end and still lasted in the last `memory` seconds. -/
def Log.blind (l : Log) (seconds : Float := 8) (memory : Float := 40) : Bool :=
  l.ending matches .lost _ && !l.signs.any fun (_,a,b) => a ≤ l.seconds-seconds && l.seconds-memory ≤ b
/-- The signs in the order in which they began, each one once. -/
def Log.chain (l : Log) : List Sign := (l.signs.map (·.1)).eraseDups
/-- The minutes that the fuel at the end would last. -/
def Log.minutes (l : Log) (b : Book) : Float := l.fuel/b.burning/60

/-- A pilot who sets only the throttle, the flaps, the wheels and the brakes. With this pilot, a flight shows what an assistance does alone. -/
def Pilot.still : Pilot := {name := "still",hands := 0,shake := 0,feet := 0,eye := 0,recovers := false}

end Gamelib.Airframe
