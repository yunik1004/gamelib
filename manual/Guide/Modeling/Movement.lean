import VersoManual
import Gamelib.Physics.Capsule
import Gamelib.Physics.Contact
import Gamelib.Physics.Sweep.Basic
import Gamelib.Physics.Drag.Auto
import Gamelib.Interaction.CommandInput
import Gamelib.Simulation.Bout.Combo
import Gamelib.Simulation.Bout.Pilot
import Gamelib.Simulation.Racing.Race
import Gamelib.Space.CameraRoute
import Gamelib.Space.Crossing
import Gamelib.Space.Crossing.Gate
import Gamelib.Space.Crossing.Path
import Gamelib.Space.Passage
import Gamelib.Space.PhasePlan
import Gamelib.Space.Rows
import Gamelib.Space.Traffic
import Gamelib.Time.TickGrid
import Gamelib.Time.TimeTrial.Step

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Routes, race checkpoints and collisions" =>

# Route a camera around a panel
%%%
tag := "modeling-route-a-camera-around-a-panel"
%%%

The direct pan crosses a panel. Generate candidate shots around its corners and search for the fewest transitions that keep the subject visible.

Import `Gamelib.Space.CameraRoute`.

```lean
namespace ModelingExamples.RouteACameraAroundAPanel
open Gamelib Gamelib.CameraRig

def rig : CameraRig := ⟨⟨0,0,20,10⟩,(10,6)⟩
def marker : Target Nat := ⟨0,⟨8,4,1,1⟩,rig.screen⟩
def panel : Rect := ⟨4,1,1,3⟩
def shot (x y : Nat) : Shot := ⟨{value := 1},(x,y)⟩
def start := shot 0 2
def finish := shot 8 2
def via := rig.detours [marker] [panel] [start.zoom]
def route := rig.cameraRoute [marker] [panel] {} start finish

def safe := rig.checkPath [marker] [panel] {} start finish
#guard !safe [finish]
#guard safe [shot 3 0,shot 5 0,finish]

#guard route [] 3 == .unreachable
#guard route via 2 == .cutoff
#guard route via 3 == .found [shot 3 0,shot 5 0,finish]
end ModelingExamples.RouteACameraAroundAPanel
```

For a path you already have, import `Gamelib.Space.CameraRoute.Check` and call
{name Gamelib.CameraRig.checkPath}`checkPath`. The direct pan fails because the marker
passes behind the panel. The two intermediate shots avoid it.
{name Gamelib.CameraRig.checkPath_iff}`checkPath_iff` relates this check to
{name Gamelib.CameraRig.SafePath}`SafePath`.

The returned list from `cameraRoute` contains each arrival, including the destination. Starting at a valid destination takes zero transitions. Invalid endpoints give `.unreachable` at any depth.

`CameraLimits.pan` caps the Manhattan distance in world units per transition. `zoomChange` caps the absolute change in pixels per world unit. Both limits are inclusive and default to unrestricted. `checkLeg` checks these limits and runs `checkTransition` for a single pair of shots.

`detours` proposes valid shots just outside the corners of each blocked region at the supplied scales. Compiled code expands each distinct zoom level once and keeps the first occurrence of each shot. Repeating a zoom level leaves route priority unchanged. Add your own shots to bridge long gaps or follow a particular route. A tight pan limit can require extra intermediate shots along a straight line.

`cameraRoute_spec` proves that a found path uses the fewest transitions among the supplied choices. Each leg respects the limits and keeps the subject clear of the HUD under linear screen interpolation. A cutoff excludes paths through the given depth. An unreachable result excludes all paths using these choices. Other camera positions may still work. An invalid certificate gives no conclusion.

# Search every valid camera origin
%%%
tag := "modeling-search-every-valid-camera-origin"
%%%

A four-unit pan limit prevents the camera from reaching any of the corner shots in one step. Searching every legal origin finds a route through two other points.

Import `Gamelib.Space.CameraRoute`.

```lean
namespace ModelingExamples.SearchEveryValidCameraOrigin
open Gamelib Gamelib.CameraRig

def rig : CameraRig := ⟨⟨0,0,20,10⟩,(10,6)⟩
def marker : Target Nat := ⟨0,⟨8,4,1,1⟩,rig.screen⟩
def panel : Rect := ⟨4,1,1,3⟩
def shot (x y : Nat) : Shot := ⟨{value := 1},(x,y)⟩
def levels := [(shot 0 2).zoom]
def limits : CameraLimits := {pan := some 4}
def via := rig.detours [marker] [panel] levels

#guard rig.cameraRoute [marker] [panel] limits (shot 0 2) (shot 8 2) via 3 == .unreachable
#guard rig.gridRoute [marker] [panel] limits (shot 0 2) (shot 8 2) levels 3 ==
  .found [shot 2 0,shot 6 0,shot 8 2]
end ModelingExamples.SearchEveryValidCameraOrigin
```

`gridRoute_spec` covers every origin on the specified intermediate zoom grids. The start and destination can use other scales. An empty scale list permits a direct transition or staying at the destination. A cutoff rules out all paths within the transition limit. The search checks direct travel before expanding the grid.

Use `frameBox` for the rectangle of origins satisfying map and window constraints at unit scale. `clearRegions` removes the origins blocked by overlays. `Rect.uncovered` performs this subtraction without visiting individual points. `gridShots` applies the same calculation at each requested scale and lists every surviving shot. `mem_gridShots` proves that membership is equivalent to a listed scale and a valid shot.

With a pan limit, `gridRoute` keeps the valid regions as rectangles. At each shot it skips scales beyond the zoom limit and clips each remaining rectangle to the square within the pan limit on both axes. It rounds the lower edges up and the upper edges down on each destination grid. The final Manhattan distance and HUD checks remove invalid steps. The destination is always considered separately.

For example, a one-unit pan at unit scale requires at most nine grid positions around each visited origin, regardless of map size. Without a pan limit, the search expands every valid position at the listed scales and can check a quadratic number of transitions. Use `cameraRoute` when you only need to compare selected positions.

# Test a doorway with different footprints
%%%
tag := "modeling-test-a-doorway-with-different-footprints"
%%%

The wall at x = 2 leaves one open row at y = 1. Both actors fit at the start and destination. Only the shorter one can cross.

Import `Gamelib.Space.Passage`.

```lean
namespace ModelingExamples.TestADoorwayWithDifferentFootprints
open Gamelib

def room : FloorPlan := ⟨⟨0,0,5,3⟩, [⟨2,0,1,1⟩, ⟨2,2,1,1⟩]⟩

#guard room.route (1,1) (0,1) (4,1) GridMove.unitSteps 4 ==
  .found (List.replicate 4 (.east 1))
#guard room.route (1,2) (0,1) (4,1) GridMove.unitSteps 9 == .unreachable
#guard room.follow (1,1) (0,0) [.east 4] == none
#guard room.follow (1,1) (0,1) [.east 4] == some (4,1)
end ModelingExamples.TestADoorwayWithDifferentFootprints
```

Pass the footprint as `(width,height)` and positions as the top-left corner. Coordinates increase to the right and down. Walls can touch the footprint along an edge. Each move sweeps the entire rectangle along one axis. A zero-length move checks the current placement. Moving past coordinate zero fails.

Use `follow` to test a proposed path. Use `route` to minimize the number of moves from the supplied list. For example, `.east 4` costs one move and checks the three intermediate positions too. The model keeps the footprint fixed and the walls stationary.

`route_sound` proves shortest length for a found route. A `cutoff` excludes routes through the given move count. An `unreachable` result excludes routes of any length, including when either endpoint fails the fit check. Treat `invalidCertificate` as inconclusive. With the same anchors and moves, `unreachable_larger` extends an impossibility result for a positive footprint to any footprint at least as wide and tall.

# Score race checkpoints before a collision
%%%
tag := "modeling-checkpoint-crossings"
%%%

A car moves from position 0 to 12 in one step. For each gate, subtract its position from the car's position at each endpoint. These signed distances must vary linearly during the step. Gate A at position 3 has distances −3 and 9, so the car reaches it a quarter of the way through the step.

At gate B, record the checkpoint before awarding the bonus or playing the chime. Lower priority numbers run first. {name Gamelib.Crossing.ranked_ties}`ranked_ties` proves that hits with the same time and priority keep their input order, including duplicates.

Import `Gamelib.Space.Crossing`.

```lean
namespace ModelingExamples.CheckpointCrossings
open Gamelib

def gates : List (Crossing.Trigger String) :=
  [⟨"finish", -9, 3, 0⟩, ⟨"bonus", -6, 6, 1⟩, ⟨"gate A", -3, 9, 0⟩,
   ⟨"gate B", -6, 6, 0⟩, ⟨"chime", -6, 6, 1⟩]

#guard Crossing.reach.sweep gates ==
  [⟨1/4, "gate A"⟩, ⟨1/2, "gate B"⟩, ⟨1/2, "bonus"⟩, ⟨1/2, "chime"⟩, ⟨3/4, "finish"⟩]
#guard Crossing.reach.sweep gates (some (1/2)) == [⟨1/4, "gate A"⟩]

#guard Crossing.reach.fraction? (-3) 0 == some 1
#guard (Crossing.reach.fraction? 0 3).isNone
#guard (Crossing.exceed.fraction? (-3) 0).isNone
#guard Crossing.exceed.fraction? 0 3 == some 0
#guard (Crossing.reach.fraction? 3 (-3)).isNone

end ModelingExamples.CheckpointCrossings
```

Supply the collision time as a fraction of the step. A crash halfway through leaves only gate A. {name Gamelib.Crossing.sweep_cutoff}`sweep_cutoff` proves that applying the cutoff gives the same list as filtering the full sweep to events strictly before the collision.

If one step ends on a gate and the next continues forward, `reach` counts the arrival and `exceed` counts the departure. Both ignore backward travel. For nondecreasing signed distances, {name Gamelib.Crossing.fraction?_split}`fraction?_split` proves that splitting a step preserves the number of crossings. A hit falls in exactly one of the two parts.

# Limit a checkpoint to one lane
%%%
tag := "modeling-finite-gates"
%%%

Two lanes share the checkpoint line at `x = 3`. Track the car as a point moving in a straight line. At `y = 1` it crosses the lower gate and misses the upper one. At `y = 2` it hits their shared endpoint, so both gates count.

Import `Gamelib.Space.Crossing.Gate`.

```lean
namespace ModelingExamples.FiniteGates
open Gamelib

def lower : Crossing.Gate String := ⟨"lower", (3, 2), (3, 0), 0⟩
def upper : Crossing.Gate String := ⟨"upper", (3, 4), (3, 2), 0⟩

#guard (upper.trigger? .reach (0, 1) (12, 1)).isNone
#guard Crossing.reach.sweepGates (0, 1) (12, 1) [lower, upper] == [⟨1/4, "lower"⟩]
#guard Crossing.reach.sweepGates (0, 2) (12, 2) [lower, upper] ==
  [⟨1/4, "lower"⟩, ⟨1/4, "upper"⟩]
#guard (Crossing.reach.sweepGates (12, 1) (0, 1) [lower, upper]).isEmpty

end ModelingExamples.FiniteGates
```

Orient each gate from `a` to `b`. Forward travel crosses from its right side to its left. Both gates point down here, so increasing `x` counts. If only one lane may score at a shared endpoint, choose which event to keep before awarding points.

# Time checkpoints between uneven samples
%%%
tag := "modeling-checkpoint-path"
%%%

Record the car at times 10, 12 and 17. Assume linear motion between consecutive samples. The car reaches gate A at the shared sample and gate B, the finish line, halfway through the five-second leg. Use absolute times for both the results and the collision cutoff. The car finishes at `12 + 5/2 = 29/2` seconds.

Import `Gamelib.Space.Crossing.Path`, `Gamelib.Time.TickGrid`, `Gamelib.Time.TimeTrial.Step`.

```lean
namespace ModelingExamples.CheckpointPath
open Gamelib

def start : Crossing.Sample := ⟨10, (0, 1)⟩
def rest : List Crossing.Sample := [⟨12, (3, 1)⟩, ⟨17, (9, 1)⟩]
def gates : List (Crossing.Gate (TimeTrial.Mark String)) :=
  [⟨.gate "A", (3, 2), (3, 0), 0⟩, ⟨.finish, (6, 2), (6, 0), 0⟩]
def hits : Timeline Rat (TimeTrial.Mark String) := [⟨12, .gate "A"⟩, ⟨29/2, .finish⟩]

#guard Crossing.reach.sweepPath start rest gates == some hits
#guard Crossing.exceed.sweepPath start rest gates == some hits
#guard Crossing.reach.sweepPath start rest gates (some (29/2)) == some [⟨12, .gate "A"⟩]
#guard (Crossing.reach.sweepPath start (rest ++ [⟨16, (10, 1)⟩]) gates (some (29/2))).isNone

end ModelingExamples.CheckpointPath
```

Both modes count gate A once. `reach` assigns it to the first leg and `exceed` to the second. A crash at gate B excludes that hit. Sample times must still increase throughout the path. Appending a sample at 16 after 17 invalidates the whole recording, even though both times follow the crash.

Set the {ref "modeling-tick-grid"}[tick grid] origin to the start time. At two ticks per second, the seven-second recording spans 14 ticks. Gate A falls on tick 4 and the finish on tick 9. At one tick per second, the finish falls between ticks and `frame?` rejects the recording.

Continue in the same file.

```lean
namespace ModelingExamples.CheckpointPath
open Gamelib

def race : TimeTrial String := { gates := ["A"] }
def clock : TickGrid := { origin := start.atTime, rate := 2 }
def result : Option (TimeTrial.State String) := do
  let events ← Crossing.reach.sweepPath start rest gates
  let (duration, marks) ← clock.frame? 17 events
  race.start.advance duration marks

#guard clock.frame? 17 hits == some (14, [⟨4, .gate "A"⟩, ⟨9, .finish⟩])
#guard (({ origin := start.atTime, rate := 1 } : TickGrid).frame? 17 hits).isNone
#guard result.map (·.lapTimes) == some [9]

end ModelingExamples.CheckpointPath
```

# Stop the race clock at the finish line
%%%
tag := "modeling-time-trial-step"
%%%

Use the same positions as in {ref "modeling-checkpoint-crossings"}[the checkpoint example]. The frame lasts 12 ticks. This clock rounds each crossing down to a whole tick from the start of the frame. The car finishes at tick 9, so the last three ticks and the next empty frame add nothing to the lap.

Import `Gamelib.Time.TimeTrial.Step`.

```lean
namespace ModelingExamples.TrialStep
open Gamelib

def race : TimeTrial String := { gates := ["A", "B"] }
def marks : List (Crossing.Trigger (TimeTrial.Mark String)) :=
  [⟨.finish, -9, 3, 0⟩, ⟨.gate "A", -3, 9, 0⟩, ⟨.gate "B", -6, 6, 0⟩]
def toTick (fraction : Rat) := (12 * fraction).floor.toNat

def finished := race.start.sweep 12 toTick .reach marks
#guard finished.map (·.lapTimes) == some [9]
#guard (finished.bind (·.advance 4 [])) == finished

def interrupted := race.start.sweep 12 toTick .reach marks (some (1/2))
#guard interrupted.map (·.next) == some (some (.gate "B"))
#guard (interrupted.bind (·.advance 4 [])).map (·.elapsed) == some 16
#guard (race.start.advance 12 [⟨6, .gate "B"⟩, ⟨3, .gate "A"⟩]).isNone
#guard (race.start.advance 12 [⟨13, .gate "A"⟩]).isNone

#guard race.start.sweepFinish? .reach marks == some (3/4)
#guard race.start.sweepFinish? .reach marks (some (3/4)) == none
#guard race.start.finishAt? (Crossing.reach.sweep marks) == some (3/4)

end ModelingExamples.TrialStep
```

If two racers finish in the same tick, compare their exact fractions of the frame.
Use {name Gamelib.TimeTrial.State.sweepFinish?}`TimeTrial.State.sweepFinish?` before rounding.
For events in travel order, use {name Gamelib.TimeTrial.State.finishAt?}`TimeTrial.State.finishAt?`.
A racer who finished in an earlier frame has no new finish.

The collision cutoff filters crossings. The clock still charges all 12 active ticks when the car misses gate B, then four more in the empty frame. Supply the active duration separately if a crash pauses the clock. `advance` rejects decreasing offsets and offsets past the frame duration. It processes ties in list order.

# Wait for a timed door
%%%
tag := "modeling-wait-for-a-timed-door"
%%%

The middle tile closes on turn 0 of a three-turn cycle. Starting on turn 0, the actor can wait once, enter the doorway on turn 1 and leave on turn 2.

Import `Gamelib.Space.PhasePlan`.

```lean
namespace ModelingExamples.WaitForATimedDoor
open Gamelib

def doors := PhasePlan.periodic fun phase : Fin 3 =>
  ⟨⟨0,0,3,1⟩, if phase == 0 then [⟨1,0,1,1⟩] else []⟩

#guard doors.route (1,1) (0,0,0) (2,0) [.east 1,.wait] 3 ==
  .found [.wait,.east 1,.east 1]
#guard doors.route (1,1) (0,0,0) (2,0) [.east 1] 3 == .unreachable
#guard doors.follow (1,1) (2,0,0) [.east 1] == none
#guard doors.follow (1,1) (2,1,0) [.east 1] == some (0,2,0)
end ModelingExamples.WaitForATimedDoor
```

The starting state contains the phase, x and y. Each move takes one turn. Include `GridMove.wait` (an alias for `.east 0`) to let the actor stay put for a turn. The actor must clear the whole move under the current layout and fit at the destination under the next layout. On turn 2 the actor can leave the doorway before it closes. Entering it on that turn fails. Walls switch between turns without traveling through intervening space.

Use `PhasePlan.route` to find a shortest path to the target in any phase. The search distinguishes visits to the same tile in different phases. `route_sound` uses the same {ref "planning-find-a-reachable-goal"}[result guarantees] as `System.findRoute`. With `periodic`, `periodic_arrival` proves the final phase equals the starting phase plus the path length modulo the period.

For a pressure plate, supply a custom `PhasePlan.update` that records whether the actor stepped on the plate. It receives the prior phase, departure point, move and arrival point. Use `turn_on_path` to recover the clearance checks and phase change for any step of a successful path.

# Route past moving obstacles
%%%
tag := "modeling-route-past-moving-obstacles"
%%%

A cart and the player exchange positions in a single turn. Both endpoints are free when the player occupies them. The two actors overlap between one quarter and three quarters of the turn.

Import `Gamelib.Space.Traffic`.

```lean
namespace ModelingExamples.RoutePastMovingObstacles
open Gamelib

def aisle : Traffic (Fin 2) String where
  plan := PhasePlan.periodic fun _ => ⟨⟨0,0,3,2⟩,[]⟩
  obstacles := ["cart"]
  extent _ := (1,1)
  anchor phase _ := if phase == 0 then (2,1) else (0,1)

#guard aisle.conflicts (1,1) (0,0,1) (1,2,1) == [("cart",1/4,3/4)]
#guard aisle.advance (1,1) (0,0,1) (.east 2) == none
#guard aisle.route (1,1) (0,0,1) (2,1) [.east 2,.wait] 2 == .unreachable
#guard aisle.route (1,1) (0,0,0) (2,0) [.east 2,.wait] 2 == .found [.east 2]
end ModelingExamples.RoutePastMovingObstacles
```

List moving obstacles separately from the walls in `plan.layout`. Each obstacle keeps its dimensions and travels in a straight line between its two phase anchors at constant speed. The player follows the same timing, even when a move covers multiple cells. Waiting can cause a collision. Touching edges alone is safe.

Pass two states to `conflicts` to inspect a proposed translation. It reports obstacle IDs and time bounds in list order. It checks moving obstacles only. Use `advance` to check the underlying phase update and walls too. `route_sound` gives the shortest-path guarantees for `route`. For any step in a successful replay, `turn_on_path` proves that the phase plan accepts the move. No listed obstacle overlaps the player at any rational time strictly inside the turn.

# Check a moving body
%%%
tag := "modeling-check-a-moving-body"
%%%

`Motion.Frame` uses integer positions and quarter turns. `Body.sweep` returns rational bounds for positive-area overlap during a linear step from time 0 to 1. The boxes keep their axis alignment. Touching alone gives no hit. For rational times strictly between 0 and 1, `Body.sweep_interior` proves that a time falls strictly inside the returned interval exactly when the boxes overlap. `Body.sweep_iff` proves that the check returns an interval exactly when such a time exists.

Build a `SpatialIndex` with a positive cell width. A query returns each overlapping identifier once. Use `region` to explore translations against static obstacles. It rejects empty or obstructed starting boxes and checks the full path of each move. Supply boundary obstacles to enclose a map.

# Resolve contact and bound damping
%%%
tag := "modeling-resolve-contact-and-bound-damping"
%%%

Import `Gamelib.Physics.Capsule`, `Gamelib.Physics.Contact`, `Gamelib.Physics.Drag.Auto`.

```lean
namespace ModelingExamples.ResolveContactAndBoundDamping
open Gamelib.Motion

def player : Body := ⟨⟨2,2⟩,(0,0)⟩
def wall : Body := ⟨⟨2,2⟩,(3,0)⟩
#guard (player.separate wall 1).center == (-2,0)

def mover : Capsule := ⟨⟨0,0,0⟩,⟨0,4,0⟩,1⟩
def obstacle : Capsule := ⟨⟨5,2,-2⟩,⟨5,2,2⟩,1⟩
private def checkResult1 : Bool :=
  (mover.sweep ⟨10,0,0⟩ obstacle ⟨0,0,0⟩ 12).any fun (lo,hi) =>
    lo ≤ 3/10 && 3/10 ≤ hi && hi-lo ≤ 1/4096
#guard checkResult1
#guard (damp 10 1 1 (1/1000000) 10).isSome
#guard dampAuto (-44) 1 1 (3/44) == some (1, -19)
#guard (dampAuto 1 1 1 (1/10^12)).map Prod.fst == some 13
end ModelingExamples.ResolveContactAndBoundDamping
```

For positive-area 2D box overlap, `contact` gives the minimum axial displacement of the first box away from the second. Equal depths favor x. Equal centers on the chosen axis favor the positive direction. `Body.separated` proves separation for any nonnegative margin against that box. Check other obstacles again after moving.

Capsules use integer endpoints and radii in one fixed-point unit. Endpoints may coincide to form a sphere. Both capsules translate at constant velocities with fixed orientations. Supply each displacement over the full step. The sweep minimizes squared centerline distance over both segments and the time interval using rational arithmetic. It includes tangency. An initial contact returns `(0,0)`. Bisection brackets the first contact within 2 to the power of minus the requested bit count, as a fraction of the step.

Use `enters` to exclude grazing. At existing contact it checks inward motion. The static `normal` points from the second centerline toward the first without normalization. Coincident closest points give no direction.

For drag, use reciprocal time units for the rate and matching units for elapsed time. `dragBounds x n` bounds the multiplier for nonnegative exposure `x = rate × elapsed`. It splits the exposure into equal parts of at most one and sums the positive exponential series through order `n`. It bounds the remaining terms by a geometric series and raises each reciprocal to the number of pieces. `damp` uses the midpoint and rejects negative parameters other than velocity or a bracket wider than twice the multiplier tolerance. Large exposures can produce large rational denominators.

Use {name Gamelib.Motion.dampAuto}`dampAuto` to find the first order that passes. It tries orders from zero and returns the order and velocity together. At unit exposure and tolerance `3/44`, order zero fails and order one maps velocity `-44` to `-19`. A positive tolerance suffices for every nonnegative rate and duration. With zero tolerance, automatic selection requires zero rate or zero duration. At positive exposure, {name Gamelib.Motion.damp_zero_tolerance}`damp_zero_tolerance` proves that every finite order fails this check.

{name Gamelib.Motion.dragBounds_refines}`dragBounds_refines` proves that each higher order stays inside the previous interval. Once an order passes, {name Gamelib.Motion.damp_refines}`damp_refines` guarantees that all higher orders pass, though their midpoints may differ. For `k` equal pieces and order `n`, {name Gamelib.Motion.dragBounds_width}`dragBounds_width` bounds the interval width by `2k / (n + 1)`. The search stops at the first success, so the example with tolerance `1/10^12` checks only orders zero through thirteen.

{name Gamelib.Motion.dragBounds_spec}`dragBounds_spec` proves that every returned pair satisfies `0 < lo ≤ hi ≤ 1`. By {name Gamelib.Motion.damp_contraction}`damp_contraction`, every accepted step multiplies the velocity by a positive factor at most one. This preserves direction and never increases speed.

With nonzero rate and duration, `Motion.damp_iff` gives the exact acceptance test for a computed interval. {name Gamelib.Motion.damp_error_bound}`damp_error_bound` proves that for any multiplier in that interval the velocity error is at most the magnitude of the input velocity times the tolerance. The optional mathlib project in `proofs/` establishes interval membership for the real exponential. Import `GamelibProofs.Drag` there to use `Gamelib.Motion.dragBounds_real`, `Gamelib.Motion.damp_error_real` and `Gamelib.Motion.dampAuto_error_real`. For the example above, the absolute difference between `-19` and `-44 × exp(-1)` is at most `44 × (3/44) = 3`.

# Clear full rows on a sparse board
%%%
tag := "modeling-clear-full-rows"
%%%

Give each occupied cell a column, a row and a value.
Count from zero at the bottom left.
In this example, rows 0 and 2 fill both columns.
The top cell drops two rows. The cell between them drops one row.

Import `Gamelib.Space.Rows`.

```lean
namespace ModelingExamples.ClearRows
open Gamelib.Rows

def board : List (Cell String) :=
  [⟨1,3,"top"⟩,⟨0,2,"a"⟩,⟨0,0,"b"⟩,⟨0,1,"middle"⟩,⟨1,0,"c"⟩,⟨1,2,"d"⟩]

#guard clear? 2 4 board == some ⟨[0,2],[⟨1,1,"top"⟩,⟨0,0,"middle"⟩]⟩
#guard clear? 2 4 (⟨1,3,"extra"⟩ :: board) == none

end ModelingExamples.ClearRows
```

Supply the width, height and occupied cells to {name Gamelib.Rows.clear?}`clear?`.
A zero dimension, a repeated position or a cell outside the board gives `none`.
Read the original row numbers in ascending order. The remaining cells keep their input order.
Empty rows keep their space.
Use {name Gamelib.Rows.mem_cleared}`mem_cleared` to relate each removed row to the number of cells it contained.

# Reflect a moving box
%%%
tag := "modeling-reflect-box"
%%%

Both boxes have a half width and a half height of one unit.
The first box starts five units to the left and five units above the second box.

Import `Gamelib.Physics.Sweep.Basic`.

```lean
open Gamelib.Motion
namespace ModelingExamples.Reflect
def square : Box := ⟨1,1⟩
#guard square.sweepEntry square (-5,5) (10,-10) 0 1 == some (3/10,.corner)
#guard EntryAxis.corner.reflect (10,-10) == (-10,10)
#guard square.sweepEntry square (-5,5) (10,-10) 0 (3/10) == none
#guard square.sweepClosed square (-5,5) (10,-10) 0 (3/10) == some (3/10,3/10)
end ModelingExamples.Reflect
```

{name Gamelib.Motion.Box.sweepEntry}`Box.sweepEntry` needs a positive interval of overlap.
Use {name Gamelib.Motion.Box.sweepClosed}`Box.sweepClosed` to count a touch at the last instant.
A corner reverses both components.
{name Gamelib.Motion.EntryAxis.reflect}`EntryAxis.reflect` leaves the velocity unchanged for an initial overlap.

# Test the numbers of a racing vehicle
%%%
tag := "modeling-racing"
%%%

A kart has a top speed of 22 meters per second. It slides through corners to earn a boost. Players must not win time with slides on a straight road.

Import `Gamelib.Simulation.Racing.Race`.

```lean
namespace ModelingExamples.KartRace
open Gamelib Vehicle Road Racing

def kart : Vehicle := {name := "kart", top := 22, pull := 15, slide := some {}}
#guard kart.issues.isEmpty
-- The kart stops from its top speed within eleven meters.
#guard kart.stopping 22 ≤ 11
-- It clears a gap of 19 meters only with a boost.
def ramp : World := {gravity := 18, over := true}
#guard leap ramp.gravity 22 ramp.ramp < 19 && 19 < leap ramp.gravity 27.5 ramp.ramp

/-- Slides from side to side for half a second to three and a half seconds. -/
def gain (v : Vehicle) : Float :=
  ((List.range 61).map fun i => v.snake (0.5+i.toFloat*0.05)).foldl max (-1000)
#guard gain kart < 0
def strong : Slide := {levels := [(1,0.35),(1.8,0.8),(2.8,1.4)]}
#guard 10 < gain {kart with slide := some strong}

/-- Two straights and two half circles. The road closes, and the inner side has room. -/
def oval : Road := {closed := true, pieces := [go 80 12,arc 25 180 12,go 80 12,arc 25 180 12]}
#guard oval.issues.isEmpty && (oval.hard kart 18).isEmpty
def ring : Course := match Course.of? "ring" oval with | .ok c => c | .error _ => default

/-- Two drivers of each kind race twelve times. -/
def seats : Array Seat := #[.novice,.regular,.novice,.regular].map fun d => {vehicle := kart, driver := d}
def runs : List Record := races {world := ramp} #[ring] seats 12
#guard runs.all (·.heat.complete)
#guard (Lab.firsts (table runs (·.driver.name)) "regular").1 == 12
end ModelingExamples.KartRace
```

1. Write the numbers of the vehicle as {name Gamelib.Vehicle}`Vehicle`. Use the formulas first, for example {name Gamelib.Vehicle.stopping}`Vehicle.stopping` and {name Gamelib.Vehicle.leap}`Vehicle.leap`.
2. Test many beats with {name Gamelib.Vehicle.snake}`Vehicle.snake`. A gain above zero means that players slide on each straight.
3. Lay the road with {name Gamelib.Road.arc}`Road.arc`. {name Gamelib.Road.hard}`Road.hard` lists the bends that a vehicle cannot hold at a speed.
4. Build the course with {name Gamelib.Racing.Course.of?}`Course.of?`. Give shortcuts as swaps, and read their price with {name Gamelib.Racing.Course.detour}`Course.detour`.
5. Compare drivers, vehicles and rules with {name Gamelib.Racing.races}`races`. Test each claim again with seeds that you did not use for tuning.

The vehicle is a point, and the drivers follow simple rules. The results compare versions of a design. They do not show how a kart feels, and they do not predict real players.
[Dynamo Post](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Maps/DynamoPost.lean) applies all steps to four courses with tools, a cup and a split screen.

# Check the frame data, combos and commands of a fighting game
%%%
tag := "modeling-fighting-game"
%%%

Describe the moves once. Then read the frame data and the combos from the engine. This cook has a fast ladle and a slow pan. The ladle can go into the pan.

Import `Gamelib.Simulation.Bout.Combo`.

```lean
namespace ModelingExamples.FightingGame
open Gamelib Bout

def ladle : Move := {
  name := "Ladle", act := act 4 3 7 (some 4), area := ⟨0,95,90,120⟩, into := [1]
  blow := {damage := 50, hit := 15, guard := 11, push := 20}}
def pan : Move := {
  name := "Pan", act := act 10 4 18, area := ⟨0,135,70,120⟩
  blow := {damage := 100, hit := 24, guard := 14, push := 45}}
def cook : Profile := {
  name := "Cook", width := 60, tall := 180, low := 110, walk := 4, back := 3, moves := #[ladle,pan]}
def rules : Rules := {
  cast := #[cook], health := 800, wall := some 500, scale := #[100,80,60], decay := 3}
def near : Scene := opening 0 0 70

#guard (rules.frame near 0).guard == some 1
#guard (rules.frame near 1).guard == some (-8)
#guard (rules.frame near 1).punish == [0]
#guard (rules.frame (opening 0 0 110) 1).punish == []

def links : List Link := [{move := 0},{move := 1}]
#guard (rules.chain near links).any (·.b.harm == 130)
#guard rules.slack near links == some [3]
def hits : RunResult Link → Option Nat | .longest _ run => some run.length | _ => none
#guard hits (rules.endless near links) == some 4

def slip : Rules := {rules with
  decay := 0, cast := #[{cook with moves := #[{ladle with blow := {ladle.blow with push := 0}},pan]}]}
def goesOn : RunResult Link → Bool | .unbounded .. => true | _ => false
#guard goesOn (slip.endless near links)
end ModelingExamples.FightingGame
```

At 70 units the rival can punish the pan with the ladle. At 110 units the push makes the pan safe. {name Gamelib.Bout.Rules.slack}`slack` gives the ticks by which the second input can come later. If the ladle does not push and the stun does not fall, {name Gamelib.Bout.Rules.endless}`endless` finds a combo without an end. The search knows only the links of your list.

Find commands that hide each other. The directions are the numbers of a keypad.

Import `Gamelib.Interaction.CommandInput`.

```lean
namespace ModelingExamples.FightingCommands
open Gamelib CommandInput

def strokes (l : List Nat) : List (Stroke Nat) := l.map fun d => {any := [d]}
def wave : Command Nat Char String := {move := "wave", path := strokes [2,3,6], button := 'P'}
def rise : Command Nat Char String := {move := "rise", path := strokes [6,2,3], button := 'P'}
def short : Command Nat Char String := {rise with tail := 1}
def walk : List (Nat × Nat) := [(6,20)]

#guard mistaken [rise,wave] 3 == []
#guard mistaken [rise,wave] 3 walk == [("wave",some "rise")]
#guard mistaken [short,wave] 3 walk == []
end ModelingExamples.FightingCommands
```

After a walk forward, the wave becomes a rise. A shorter `tail` repairs it, because the last direction must then lie in the tick of the button. {name Gamelib.CommandInput.found_iff}`found_iff` proves that the recognizer finds each input that fits.

Use {name Gamelib.Bout.Pilot}`Bout.Pilot` for win rates. Play it against players who know only one idea before you trust a rate. {name Gamelib.Bout.step_swap}`step_swap` proves that no side has an advantage. The rates hold for these players and not for people.
