import Gamelib.Core.Decimal
import Gamelib.Simulation.Racing.Driver

/-! A race course with other ways beside the main road, for example shortcuts with sand or a jump.

A way replaces some pieces of the main road. It is a whole road of its own from the start line to the end of the round, so the same drivers and the same checks work on it. `Course.detour` gives the price of a way in seconds.

Limits: ways leave from the main road and return to it. A way cannot fork again, and two ways next to each other do not know each other. -/

namespace Gamelib.Racing
open Vehicle Road

/-- Replace `count` pieces from the piece `first` on by `pieces`. The straight pieces with the positions `close` in `pieces` get new lengths, so that the way meets the main road again. -/
structure Swap where
  first : Nat
  count : Nat
  pieces : List Piece
  close : Nat × Nat
  deriving Repr, Inhabited

/-- Another way as a whole road. It leaves the main road at `fork` and returns at `join`, in meters on this way. It is `saves` meters shorter than the main road, and a longer way has a negative number. -/
structure Way where
  lane : Lane
  best : Array Float
  fork : Float
  join : Float
  saves : Float
  deriving Inhabited

/-- `best` is the racing line of the main road. The places of item boxes and of boost pads are meters on the main road. -/
structure Course where
  name : String
  main : Lane
  best : Array Float
  ways : Array Way := #[]
  boxes : List Float := []
  pads : List Float := []
  laps : Nat := 3
  deriving Inhabited

/-- Build a course from a closed road and the replaced pieces. The answer tells which part has a fault. `Road.Gap.short` in it gives the lengths that the two straight pieces would need. A way must leave at least 20 meters after the start line, because the drivers choose 15 meters before it. -/
def Course.of? (name : String) (road : Road) (swaps : List Swap := []) (boxes pads : List Float := []) (laps : Nat := 3) : Except String Course := do
  if !road.closed then throw s!"{name}: the road is not closed"
  if road.issues != [] then throw s!"{name}: {repr road.issues}"
  let main := road.lane
  let long (l : List Piece) := (l.map (·.length)).sum
  let ways ← swaps.mapM fun x => do
    if road.pieces.length < x.first+x.count then throw s!"{name}: the way at piece {x.first} replaces too many pieces"
    let fork := long (road.pieces.take x.first)
    if fork < 20 then throw s!"{name}: the way at piece {x.first} starts less than 20 meters after the start line"
    let raw := {road with pieces := road.pieces.take x.first ++ x.pieces ++ road.pieces.drop (x.first+x.count)}
    let r ← match raw.closing (x.first+x.close.1) (x.first+x.close.2) with
      | .ok r => pure r
      | .error e => throw s!"{name}: the way at piece {x.first} does not meet the road again: {repr e}"
    if r.issues != [] then throw s!"{name}: the way at piece {x.first} has {repr r.issues}"
    let lane := r.lane
    return {lane, best := lane.racing, fork, join := fork+long ((r.pieces.drop x.first).take x.pieces.length), saves := main.length-lane.length}
  return {name, main, best := main.racing, ways := ways.toArray, boxes, pads, laps}

/-- A driver at `s` with the speed `v` chooses a way here, about 15 meters before its fork. The place is longer than one tick of a fast vehicle, so nobody jumps over it. -/
def Way.chooses (w : Way) (s v tick : Float) : Bool := let half := max 1 (0.6*v*tick); w.fork-15-half ≤ s && s < w.fork-15+half

namespace Course
variable (c : Course)

/-- The road number `way`. Zero is the main road. -/
def lane (way : Nat) : Lane := if way == 0 then c.main else (c.ways[way-1]?.elim c.main (·.lane))
def line (way : Nat) : Array Float := if way == 0 then c.best else (c.ways[way-1]?.elim c.best (·.best))
/-- The meters on the main road for a place on a way. Between fork and join they grow evenly, so nobody jumps in the order. -/
def along (way : Nat) (s : Float) : Float :=
  if way == 0 then s else match c.ways[way-1]? with
  | none => s
  | some w => if s < w.fork then s else if s < w.join then w.fork+(s-w.fork)*(w.join-w.fork+w.saves)/(w.join-w.fork) else s+w.saves

/-- A vehicle that drives from `before` to `after` on the main road passes the place `b`. At the end of a round `after` can be more than the length of the road. -/
def meets (before after b : Float) : Bool := (before < b && b ≤ after) || (before < b+c.main.length && b+c.main.length ≤ after)

/-- The place `s` of the main road, also for a number just before the start line. -/
def wrap (s : Float) : Float := if s < 0 then s+c.main.length else s

/-- Meters between two places of one way. On the main road the start line can lie between them. -/
def apart (way : Nat) (s t : Float) : Float := let long := (s-t).abs; if way == 0 then min long (c.main.length-long).abs else long

/-- Seconds from 40 meters before the fork to 40 meters after the join, first on the main road and then on the way. The vehicle has its top speed at the start and gets `boost` seconds of boost 12 meters before the fork. -/
def detour (w : Way) (v : Vehicle) (g : World) (dr : Driver) (boost : Float := 0) : Option (Float × Float) := do
  let time (l : Lane) (best : Array Float) (goal : Float) : Option Float :=
    passed (v.drive g {dr with wobble := 0, lapse := 0} l (v.guide g l best dr.share) goal 1 {s := w.fork-40, v := v.top} (if boost ≤ 0 then [] else [(w.fork-12,boost)]) 60) goal
  return (← time c.main c.best (w.join+w.saves+40),← time w.lane w.best (w.join+40))

/-- How different a course feels, as parts between zero and about one: long straights, wide corners, tight corners, height and length. Compare two courses with `unlike`. -/
def traits (wide : Float := 28) (tight : Float := 20) (long : Float := 50) : List Float :=
  let l := c.main.road.pieces
  let part (test : Piece → Float → Bool) := (l.filter fun q => test q (if q.turn == 0 then 1e9 else q.length/(Angle.radians q.turn).abs)).foldl (fun n q => n+q.length) 0/max 1 c.main.length
  let heights := (c.main.marks 5).map fun s => (c.main.at_ s).at_.z
  [part fun q _ => q.turn == 0 && long ≤ q.length,part fun q r => q.turn != 0 && wide ≤ r,part fun q r => q.turn != 0 && r < tight,
    (heights.foldl max (-1e9)-heights.foldl min 1e9)/8,c.main.length/900,c.ways.size.real/2]
/-- The sum of all differences of the traits. -/
def unlike (a b : Course) : Float := ((a.traits.zip b.traits).map fun (x,y) => (x-y).abs).sum
end Course
end Gamelib.Racing
