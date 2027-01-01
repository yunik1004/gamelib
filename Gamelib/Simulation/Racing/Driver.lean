import Gamelib.Core.Decimal
import Gamelib.Core.LeastPath
import Gamelib.Simulation.Racing.Vehicle
import Gamelib.Verification.Balance.Lab

/-! The racing line, a plan of the speed and drivers with different skill for the vehicles of `Gamelib.Simulation.Racing.Vehicle`.

`Road.Lane.racing` finds the fastest of a finite set of lines with `LeastPath`. `Vehicle.plan` gives the greatest speed at each meter that still leaves enough way to brake. A `Driver` follows both with errors, and `drive` records each tick.
The line and the plan have one number for each meter of the road, and offsets are positive to the left.

Limits: the search knows some lanes and nodes and no line between them. It uses the grip only, and it ignores gas, brakes, slopes and slides. So it is a good line and not the best possible one. The drivers are a model for comparisons and not a measurement of people. -/

namespace Gamelib
open Blockout (Vec)

namespace Road.Lane
variable (l : Lane)

/-- The number of meter marks. -/
def meters : Nat := max 1 (l.length.round.toUInt64.toNat)
/-- The mark number `i`. A closed road goes on after its last mark, and an open one stops there. -/
def mark (i : Int) : Nat := let n : Int := l.meters; if l.road.closed then (i%n).toNat else (max 0 (min (n-1) i)).toNat
/-- Read a list with one number for each meter. -/
def read (a : Array Float) (s : Float) : Float := let i := if s < 0 then -(((-s).ceil.toUInt64.toNat : Nat) : Int) else (s.toUInt64.toNat : Int); a[l.mark i]?.getD 0

/-- The bend of a line at each meter in one per meter. It uses the circle through the points six meters before and after. -/
def bends (line : Array Float) (reach : Nat := 6) : Array Float :=
  let ps := (Array.range l.meters).map fun i => l.point i.real (line[i]?.getD 0)
  let get (i : Int) := ps[l.mark i]?.getD {}
  (Array.range l.meters).map fun (i : Nat) => bend3 (get ((i : Int)-reach)) (get i) (get ((i : Int)+reach))

/-- The fastest line through nodes that are `node` meters apart, as an offset for each meter. Each node has `2*half+1` lanes, and the line changes at most one lane between two nodes. `free` meters stay free at each side. A piece costs its time at the speed
that `grip` (in m/s²) allows, up to `most`. The result is smoothed over about 13 meters. The line starts in the middle of the road. On a closed road the end does not know the start, so the first and the last corner can be a little worse. -/
def racing (grip : Float := 20) (most : Float := 24) (free : Float := 1.5) (half : Nat := 2) (node : Nat := 8) : Array Float := Id.run do
  let node := max 1 node
  let n := l.meters/node
  if n < 3 then return Array.replicate l.meters 0
  let lanes : List Int := (List.range (2*half+1)).map fun (i : Nat) => (i : Int)-half
  let off (i : Nat) (lane : Int) : Float := max 0 ((l.at_ (i*node).real).width/2-free)*Float.ofInt lane/(max 1 half).real
  let wrap (i : Nat) := if l.road.closed then i%n else min i (n-1)
  let points := (Array.range (n+2)).map fun i => (lanes.map fun c => l.point (wrap i*node).real (off (wrap i) c)).toArray
  let get (i : Nat) (lane : Int) : Vec := (points[i]?.getD #[])[(lane+half).toNat]?.getD {}
  let cost (a b c : Vec) : Nat := ((b-c).flat.length/min most (grip/max 1e-4 (bend3 a b c).abs).sqrt*1000).toUInt64.toNat
  let moves : LeastPath.Moves (Int × Int) Nat Int := fun i (a,b) => (lanes.filter fun c => (c-b).natAbs ≤ 1).map fun c => (c,(b,c),cost (get i a) (get (i+1) b) (get (i+2) c))
  let picks := match LeastPath.best? moves (0,0) (List.range (if l.road.closed then n else n-2)) with | some (p,_) => (([0,0] : List Int) ++ p).toArray | none => #[]
  -- On a closed road the last two choices belong to the first two nodes.
  let at_ (i : Nat) : Float := if l.road.closed then off (i%n) (picks[if i%n < 2 then n+i%n else i%n]?.getD 0) else off (min i (n-1)) (picks[min i (n-1)]?.getD 0)
  let raw := (Array.range l.meters).map fun s =>
    let i := s/node
    let t := (s%node).real/node.real
    -- The rest after the last node belongs to the last node.
    if n ≤ i then at_ (if l.road.closed then 0 else n-1) else at_ i*(1-t)+at_ (i+1)*t
  let smooth (a : Array Float) : Array Float := (Array.range a.size).map fun (i : Nat) => ((List.range 13).map fun (j : Nat) => a[l.mark ((i : Int)+j-6)]?.getD 0).sum/13
  return smooth (smooth raw)

end Road.Lane

namespace Vehicle

/-- The greatest speed at each meter of a line, in m/s. A corner allows `cornering` with the part `use` of the grip, and the brake uses the part `brakes` of its force. With `sliding` the vehicle slides in each bend of the road. The plan looks over the start of a closed road. -/
def plan (v : Vehicle) (g : World) (l : Road.Lane) (line : Array Float) (sliding : Bool := false) (use : Float := 0.92) (brakes : Float := 0.8) : Array Float := Id.run do
  let n := l.meters
  let bends := l.bends line
  let mut out := (Array.range n).map fun i =>
    let p := l.at_ i.real
    v.cornering (max v.lock (1/max 1e-6 (bends[i]?.getD 0).abs)) (sliding && p.bend != 0) (use*(g.ground p (line[i]?.getD 0)).grip)
  for j in List.range (if l.road.closed then 2*n else n) do
    let i := (2*n-1-j)%n
    if i+1 < n || l.road.closed then
      let next := out[(i+1)%n]?.getD 0
      out := out.set! i (min (out[i]?.getD 0) (next*next+2*v.brake*brakes).sqrt)
  return out

/-- What a driver knows about a road: the line and the speed without and with a slide, one number for each meter. -/
structure Guide where
  line : Array Float
  calm : Array Float
  bold : Array Float
  deriving Inhabited

/-- `best` is the result of `Road.Lane.racing`, and `share` is the part of it that the driver uses. Zero is the middle of the road. -/
def guide (v : Vehicle) (g : World) (l : Road.Lane) (best : Array Float) (share : Float := 1) : Guide :=
  let line := best.map (·*share)
  let calm := v.plan g l line
  {line, calm, bold := if v.slide.isSome then v.plan g l line true else calm}

/-- `share` is the part of the best line. `slides` is the number of the level that the driver waits for in a slide, and zero means no slide. `wobble` is the greatest error of the line in meters. `lapse` is the chance in percent for each second that the driver brakes
too late. `trust` is the part of the possible speed that the driver dares. `react` is the time in seconds until the driver answers a surprise. A `careful` driver takes a shortcut only with a boost. -/
structure Driver where
  name : String
  share : Float := 1
  slides : Nat := 3
  wobble : Float := 0.5
  lapse : Nat := 3
  trust : Float := 1
  careful : Bool := true
  react : Float := 0.5
  deriving Repr, BEq, Inhabited

namespace Driver
/-- Four examples from weak to strong. The numbers are guesses and no measurement of players. -/
def novice : Driver := {name := "novice", share := 0.2, slides := 0, wobble := 1.8, lapse := 20, trust := 0.8, careful := false, react := 1.2}
def casual : Driver := {name := "casual", share := 0.3, slides := 1, wobble := 1.3, lapse := 12, trust := 0.83, react := 0.8}
def regular : Driver := {name := "regular", share := 0.9, slides := 2, wobble := 0.6, lapse := 5, trust := 0.95}
def ace : Driver := {name := "ace", slides := 2, wobble := 0.2, lapse := 0, react := 0.3}
def ladder : List Driver := [novice,casual,regular,ace]

/-- The errors of a driver change once in each second. `late` means that the driver brakes too late. -/
structure Slip where
  side : Float := 0
  late : Bool := false
  deriving Repr, Inhabited
def slip (dr : Driver) (dice : Lab.Dice) : Slip × Lab.Dice :=
  let (a,dice) := dice.roll 2001
  let (late,dice) := dice.chance dr.lapse
  ({side := dr.wobble*(a.real/1000-1), late},dice)

/-- The time of the last one of the first `n` levels, or `last` without one. -/
private def lastOf : Nat → List (Float × Float) → Float → Float
  | n+1,(t,_) :: l,_ => lastOf n l t
  | _,_,last => last

/-- The input of the driver for one step. `aside` moves the target to the left, for example around a trap. The driver starts a slide only in a corner that is long enough for the first level, and ends it with the wished level or with the corner. -/
def wheel (dr : Driver) (v : Vehicle) (l : Road.Lane) (plan : Guide) (r : Ride) (slip : Slip := {}) (aside : Float := 0) : Wheel :=
  let ahead := 4+0.4*r.v
  let here := l.at_ r.s
  let half := max 0 (here.width/2-1)
  let target := max (-half) (min half (l.read plan.line (r.s+ahead)+aside+slip.side))
  let soon := l.at_ (r.s+0.12*r.v)
  let yaw := soon.bend*r.v+3.2*(((target-r.d)/ahead).atan-r.turn)
  let slide := match v.slide with
    | none => false
    | some k =>
      if dr.slides == 0 then false else
      let level := lastOf dr.slides k.levels 0
      let first := k.levels.head?.elim 1e9 (·.1)
      let need := first*r.v*1.05
      let left := l.left (r.s+0.12*r.v)
      let into := if soon.bend < 0 then -yaw else yaw
      if r.side == 0 then left > need && k.loose*v.turning r.v true < into else
        -- With a full charge the driver lets go only if the rest of the corner is long enough for another slide.
        (left > 2 && soon.bend*r.side > 0 && (r.charge < level+0.05 || left < need)) || (r.charge < first && 0.7*first < r.charge && soon.bend*r.side ≥ 0)
  let pace := l.read (if slide || r.side != 0 then plan.bold else plan.calm) r.s*dr.trust*(if slip.late then 1.25 else 1)
  {yaw, slide, gas := if r.v ≤ max 7 pace then 1 else -1}
end Driver

/-- One vehicle alone on a road: the state after each tick. Item zero is `start`, and the run ends at the distance `goal` or after `time` seconds. `boosts` gives a boost at a distance: the meters and the seconds. The distance goes on over the start line of a closed road. -/
def drive (v : Vehicle) (g : World) (dr : Driver) (l : Road.Lane) (plan : Guide) (goal : Float) (seed : Nat := 1)
    (start : Ride := {}) (boosts : List (Float × Float) := []) (time : Float := 300) : Array Ride := Id.run do
  let mut dice := Lab.Dice.ofSeed seed
  let mut r := start
  let mut out := #[r]
  let mut slip : Driver.Slip := {}
  let beat := max 1 (1/g.tick).round.toUInt64.toNat
  for tick in List.range (time/g.tick).toUInt64.toNat do
    if goal ≤ r.s then break
    if tick%beat == 0 then (slip,dice) := dr.slip dice
    let before := r.s
    r := v.step g l r (dr.wheel v l plan r slip)
    for (s,b) in boosts do if before < s && s ≤ r.s then r := {r with boost := max r.boost b}
    out := out.push r
  return out

/-- The time at which a run passes a distance for the first time, between two ticks. -/
def passed (run : Array Ride) (s : Float) : Option Float := do
  let i ← run.findIdx? (s ≤ ·.s)
  let b ← run[i]?
  if i == 0 || b.s ≤ s then return b.time
  let a ← run[i-1]?
  return a.time+(b.time-a.time)*(s-a.s)/(b.s-a.s)

/-- The seconds between two distances of a run. -/
def between (run : Array Ride) (a b : Float) : Option Float := do return (← passed run b)-(← passed run a)

/-- The seconds of a flying round: the second one from rest. An open road gives the only one. -/
def lapTime (v : Vehicle) (g : World) (dr : Driver) (l : Road.Lane) (best : Array Float) (seed : Nat := 1) : Option Float :=
  let plan := v.guide g l best dr.share
  if l.road.closed then between (v.drive g dr l plan (2*l.length) seed) l.length (2*l.length) else passed (v.drive g dr l plan (l.length-0.5) seed) (l.length-0.5)

end Vehicle
end Gamelib
