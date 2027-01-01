import Gamelib.Physics.Airframe.Numbers

/-! What a pilot reads and what the game does for a pilot.

`Gauges.read` turns the state of a flight into the needles of a panel with their errors. `Assist.apply` changes the stick before a step. Both use only the state of the flight, so a person and a
computer pilot get the same help.

Limits: the compass has a steady error and no error of a turn. The altimeter has no delay. An assistance reads the true state and not the panel, so a closed probe does not mislead it. -/

namespace Gamelib.Airframe
open Blockout (Vec Frame)

/-- The faults of a panel. -/
structure Gauges where
  /-- The airspeed needle shows this multiple of the right value. -/
  speed : Float := 1
  /-- The compass is wrong by this angle times the sine of the course. -/
  compass : Float := 0
  /-- The seconds until the needle of the climb follows. -/
  lag : Float := 2
  /-- A gyroscope shows bank and pitch in a cloud. Without it the panel shows both only while the pilot can see the ground. -/
  gyro : Bool := true
  deriving Repr, BEq, Inhabited

/-- The needles at one moment. -/
structure Panel where
  /-- The indicated airspeed in m/s, the height in meters and the climb in m/s. -/
  speed : Float := 0
  height : Float := 0
  climb : Float := 0
  bank : Float := 0
  pitch : Float := 0
  /-- `bank` and `pitch` are right. Without a horizon they keep their last values. -/
  level : Bool := true
  course : Float := 0
  /-- The ball of the slip. A positive number asks for the left foot. -/
  ball : Float := 0
  fuel : Float := 0
  /-- The pilot sees the ground. -/
  sees : Bool := true
  deriving Repr, BEq, Inhabited

/-- Read the panel `dt` seconds after the panel `last`. -/
def Gauges.read (g : Gauges) (f : Flight) (s : State) (last : Panel := {}) (dt : Float := 1e9) : Panel :=
  let z := s.frame.at_.z
  let sees := !s.slow.cloud
  let level := sees || g.gyro
  let speed := match s.held with | some p => (2*max 0 (p+pressure 0-pressure z)/seaDensity).sqrt | none => s.even
  {speed := g.speed*speed,height := z+f.weather.slack*0.0833,climb := last.climb+(s.velocity.z-last.climb)*min 1 (dt/max dt g.lag)
   bank := if level then s.bank else last.bank,pitch := if level then s.pitch else last.pitch,level,sees
   course := let c := s.nose+g.compass*(s.nose*rad).sin; if c < 0 then c+360 else if 360 ≤ c then c-360 else c
   ball := s.slip,fuel := s.fuel}

/-- What the game does for the player. Each part takes one task away. -/
structure Assist where
  name : String := "none"
  /-- The feet: the rudder keeps the ball in the middle in the air and the wheels on the middle line of a strip. -/
  feet : Bool := false
  /-- The trim follows the hand, so a long pull is not needed. -/
  trim : Bool := false
  /-- The nose does not rise above this angle of attack in degrees, and on the wheels not above eight degrees. -/
  guard : Option Float := none
  /-- The wings return to level when the hand is still. -/
  level : Bool := false
  /-- Near the ground the nose rises by itself if the aircraft sinks too fast for a soft touch. -/
  soft : Bool := false
  /-- The aircraft moves wheels and flaps for the speed. Above this indicated speed the flaps and the wheels go in.
  Below 80 percent of it and lower than 150 meters the wheels come out. -/
  crew : Option Float := none
  deriving Repr, BEq, Inhabited

/-- The stick after the assistance. `last` is the stick of the tick before. -/
def Assist.apply (a : Assist) (f : Flight) (s : State) (last stick : Stick) : Stick := Id.run do
  let mut t := stick
  if s.rolls then
    if a.trim then t := {t with trim := last.trim}
    if a.feet then if let some strip := s.slow.field.bind (f.land.fields[·]?) then
      -- Keep the nose on the middle line of the strip, in the direction in which the aircraft rolls.
      let way := if (turnTo s.nose strip.heading).abs < 90 then strip.heading else strip.heading+180
      let r := s.frame.at_-strip.at_
      let d := course way
      let aim := way-clamp (-12) 12 (1.5*(r.x*d.y-r.y*d.x))
      t := {t with yaw := clamp (-1) 1 (0.3*t.yaw+0.12*turnTo s.nose aim+1.4*s.spin.z)}
    -- The tail must not touch the ground.
    if a.guard.isSome then t := {t with pitch := min t.pitch (max (-0.4) (0.12*(8-s.pitch)+2*s.spin.y))}
    return t
  if a.feet then t := {t with yaw := clamp (-1) 1 (t.yaw*0.3-0.12*s.slip)}
  if a.trim then t := {t with trim := clamp (-0.8) 0.8 (last.trim+0.04*f.rules.tick*stick.pitch)}
  if a.level && stick.roll.abs < 0.05 then t := {t with roll := clamp (-0.5) 0.5 (-0.02*s.bank-0.3*s.spin.x)}
  if a.soft && s.over < 12 && s.velocity.z < 0 then
    -- The sinking speed that still becomes a soft touch at this height.
    let allowed := 0.6+0.3*max 0 (s.over-1)
    t := {t with pitch := max t.pitch (min 0.8 (0.5*(-s.velocity.z-allowed)+1.5*s.spin.y))}
  if let some most := a.guard then
    let past := s.attack-(most-3)
    -- The push is gentle, because a full push breaks the wing downward.
    if 0 < past then t := {t with pitch := min t.pitch (max (-0.4) (0.3-0.2*past)-t.trim)}
  if let some fast := a.crew then
    if fast < s.even then t := {t with flaps := 0,gear := false} else if s.even < fast*0.8 && s.over < 150 then t := {t with gear := true}
  return t

/-- The angle of attack at which the clean wing gives most lift. Use it for `Assist.guard` and for a warning. -/
def peak (a : Airframe) : Float := a.liftMost.2

/-- A sign that the player can see or hear. -/
inductive Sign where
  /-- The horn near the stall, ice on the wing, a dead needle of the airspeed, little fuel, a dead engine, too much speed, ground ahead, air that sinks, and a cloud here or twelve seconds ahead. -/
  | horn | ice | needle | fuel | engine | fast | ground | sink | cloud
  deriving Repr, BEq, DecidableEq, Inhabited, Hashable

/-- The signs of one moment. `peak` is the angle of the greatest lift. A sign for the ground needs a pilot who sees it. -/
def signs (f : Flight) (s : State) (peak : Float) (low : Float) : List Sign :=
  let on (c : Bool) (x : Sign) := if c then [x] else []
  let v := s.velocity
  let ahead := s.frame.at_+v.scale 12
  on (peak-2.5 < s.attack && !s.rolls) .horn ++ on (1 < s.ice) .ice ++ on s.held.isSome .needle ++ on (s.fuel < low) .fuel ++ on s.dead.isSome .engine ++ on (0.9*f.craft.never < s.even) .fast ++
  on (!s.slow.cloud && 150 < s.over && ahead.z < f.land.height ahead.x ahead.y+20) .ground ++ on (s.slow.wind.z < -2) .sink ++ on (s.slow.cloud || (100 < s.over && f.weather.foggy ahead.z)) .cloud

end Gamelib.Airframe
