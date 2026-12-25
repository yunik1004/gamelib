import Gamelib.Physics.BallisticLanding
import Gamelib.Time.UnitClock

/-! Split a moving platform into linear legs at the active time of launch. -/

namespace Gamelib.Motion
open UnitClock

/-- The center moves between two endpoints in equal travel times. The
platform starts at the first endpoint at active time `epoch`. -/
structure Shuttle where
  x : Rat
  y : Rat
  toX : Rat
  toY : Rat
  halfWidth : Rat
  duration : Seconds
  epoch : Seconds := ⟨0⟩
  positive : 0 < duration.value ∧ 0 < halfWidth := by decide +kernel

namespace Shuttle
variable (p : Shuttle)

/-- Return the signed motion on a leg, extrapolated back to the launch.
Clip its active interval to the requested flight horizon. -/
private def leg (elapsed horizon : Rat) (index : Nat) : MovingTop :=
  let forward := index % 2 == 0
  let beginAt := index*p.duration.value - elapsed
  let vx := (if forward then p.toX-p.x else p.x-p.toX) / p.duration.value
  let vy := (if forward then p.toY-p.y else p.y-p.toY) / p.duration.value
  { x := (if forward then p.x else p.toX) - vx*beginAt
    y := (if forward then p.y else p.toY) - vy*beginAt
    halfWidth := p.halfWidth, vx, vy
    start := max 0 beginAt, stop := min horizon (beginAt + p.duration.value)
    afterTurn := 0 < beginAt }

/-- Include all legs from launch through the deadline. Reject a negative
horizon or a launch before activation. Both legs include a shared turn,
and `afterTurn` leaves a contact at this moment to the first of them. At a turn exactly at launch use the departing leg. -/
def legs? (launch horizon : Seconds) : Option (List MovingTop) := do
  let t := launch.value - p.epoch.value
  guard (0 ≤ t && 0 ≤ horizon.value)
  let first := (t / p.duration.value).floor.toNat
  let last := ((t+horizon.value) / p.duration.value).floor.toNat
  return (List.range' first (last-first+1)).map (p.leg t horizon.value)

/-- Compute the first descending landing from the same active timestamp
used to release the jump. An invalid window and a miss both return none. -/
def landing? (jump : Flight) (launch horizon : Seconds) : Option LandingTime := do
  let legs ← p.legs? launch horizon
  return (← jump.first? (legs.map ((),·))).2

end Shuttle
end Gamelib.Motion
