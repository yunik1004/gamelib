import VersoManual
import Gamelib.Physics.BallisticLanding
import Gamelib.Physics.ContactTime
import Gamelib.Physics.OrbitContact
import Gamelib.Physics.UnitDynamics
import Gamelib.Presentation.FreeIK
import Gamelib.Presentation.GuidedIK
import Gamelib.Space.Passage.Dash
import Gamelib.Space.Passage.Heading

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Dashes, landings and joints" =>
%%%
tag := "motion"
%%%

* Dashes and pushes: {ref "planning-grid-dash"}[a dash before a wall] and {ref "planning-unit-dynamics"}[a push in clip frames].
* Contact: {ref "planning-contact-window"}[a landing between ticks], {ref "verification-ballistic-landing"}[a moving platform] and {ref "planning-orbit-contact"}[a rotating sphere].
* Arms: {ref "planning-guided-ik"}[a pinned arm] and {ref "planning-free-ik"}[a free arm].

For jumps through a level, see {ref "platforming"}[platforming].

# Stop a dash before a wall
%%%
tag := "planning-grid-dash"
%%%

A two-cell-wide actor tries to dash nine cells east. The destination is clear, but a wall at column 6 blocks the path. Use `advance` when the move must cover the full distance. Use {name Gamelib.FloorPlan.dash}`FloorPlan.dash` to stop with the actor covering columns 4 and 5.

Import `Gamelib.Space.Passage.Dash`.

```lean
namespace PlanningExamples.GridDash
open Gamelib

def hall : FloorPlan := ⟨⟨0,0,12,3⟩,[⟨6,1,1,2⟩]⟩
def size : Point2 := (2,1)

#guard hall.fits size (9,1)
#guard hall.advance size (0,1) (.east 9) == none
#guard hall.dash size (0,1) (.east 9) == some ((4,1),4)
#guard hall.dash size (4,1) (.east 9) == some ((4,1),0)
#guard hall.dash size (5,1) (.east 9) == none
#guard hall.dash size (0,0) (.east 20) == some ((10,0),10)

end PlanningExamples.GridDash
```

Read the result as the final top-left cell and the distance traveled. Starting against the wall gives a distance of zero. Starting across the wall gives `none` because the actor already overlaps it. In row 0 the actor reaches the map edge.

{name Gamelib.FloorPlan.dash_spec}`dash_spec` proves that every distance up to the returned length works and every longer distance through the request fails. {name Gamelib.FloorPlan.dash_full_iff}`dash_full_iff` relates a full dash to `advance`. The existing {ref "modeling-test-a-doorway-with-different-footprints"}[route search] still requires each move to cover its full distance.

Use {name Gamelib.FloorPlan.dashHeading}`FloorPlan.dashHeading` for eight directions.
North decreases the row number. A diagonal step changes both coordinates by one.
The wall east of the actor blocks the first step unless you allow corner cuts.

Import `Gamelib.Space.Passage.Heading`.

```lean
namespace PlanningExamples.Corner
open Gamelib

def room : FloorPlan := ⟨⟨0,0,5,5⟩,[⟨3,2,1,1⟩]⟩
#guard room.dashHeading (1,1) (2,2) .northEast 2 false == some ((2,2),0)
#guard room.dashHeading (1,1) (2,2) .northEast 2 true == some ((4,0),2)

end PlanningExamples.Corner
```

Set `allowCornerCut` to `false` to check both adjacent cells on each diagonal step.
With either setting, the full footprint must fit at each landing.

# Time a push and a crossfade in clip frames
%%%
tag := "planning-unit-dynamics"
%%%

A 24 fps clip starts 125 milliseconds into a 60 Hz simulation. Its first frame falls between simulation ticks. For a duration, {name Gamelib.UnitClock.convertSpan?}`convertSpan?` ignores both clock origins. Twelve frames last exactly 30 ticks.

Import `Gamelib.Physics.UnitDynamics`.

```lean
namespace PlanningExamples.TimedPush
open Gamelib Gamelib.Motion Gamelib.UnitClock

inductive Meter
inductive Kilogram
def clip : UnitClock Frame := {rate := ⟨24⟩, origin := seconds ⟨125⟩}
def sim : UnitClock Tick := {rate := ⟨60⟩}
#guard clip.convert? sim ⟨0⟩ == none
#guard clip.convertSpan? sim ⟨12⟩ == some ⟨30⟩

def crate : UnitBody Meter Kilogram := {inverseMass := ⟨1/2⟩}
def push : Quantity (UnitBody.Force Meter Kilogram) Vector3 := ⟨⟨8,0,0⟩⟩
def moved := crate.advanceSamples clip ⟨12⟩ push crate.position
#guard moved.velocity.x.value == 2
#guard moved.position.value.x == 1

def fade := Animation.Transition.fromFrames? clip sim "slide" (fun _ : Unit => true)
#guard (fade ⟨2⟩ ⟨4⟩).map (fun r => (r.minimumAge,r.duration)) == some (5,10)
#guard (fade ⟨2⟩ ⟨1⟩).isNone

end PlanningExamples.TimedPush
```

{name Gamelib.Motion.UnitBody.advanceSamples}`advanceSamples` takes one semi-implicit step. The eight-newton push accelerates the two-kilogram crate to two meters per second. The integrator uses that final velocity for the full half second. Splitting the push into 30 steps changes the displacement.

{name Gamelib.Animation.Transition.fromFrames?}`fromFrames?` requires a whole tick count for both the minimum age and the fade. A one-frame fade lasts five halves of a tick, so the conversion fails.

# Bound a landing time between ticks
%%%
tag := "planning-contact-window"
%%%

A falling crate starts two units above the floor. Its gap at time `t` is `2 − t²`. The crate touches the floor at √2 ticks. Use {name}`Gamelib.Quadratic.firstNonpositive` for the first whole tick by which it has landed. For a tighter bound, pass a deadline and a bit count to {name}`Gamelib.Quadratic.contactWindow`.

Import `Gamelib.Physics.ContactTime`.

```lean
namespace PlanningExamples.Crate
open Gamelib

def gap : Quadratic := ⟨-1,0,2⟩
def low : Rat := 181/128
def high : Rat := 2897/2048

#guard gap.firstNonpositive 2 == some (2,2)
#guard gap.contactWindow 2 12 == some (low,high)
#guard low*low < 2 && 2 < high*high
#guard high - low == 1/2048
#guard gap.contactWindow low 12 == none

example {lo hi : Rat} (bits : Nat) (found : gap.contactWindow 2 bits = some (lo,hi)) :
    (hi-lo) * 2^bits ≤ 2 :=
  (gap.contactWindow_spec found).2.2.2.2.2

end PlanningExamples.Crate
```

With a deadline of two ticks, twelve refinements give a window at most `1/2048` tick wide. The squared endpoints above put √2 inside that window.

{name}`Gamelib.Quadratic.contactWindow_spec` quantifies over rational times. It guarantees a nonpositive gap at the upper endpoint and positive gaps at all nonnegative rational times before the lower endpoint. For a nonnegative deadline, {name}`Gamelib.Quadratic.contactWindow_none_iff` rules out contact at any rational time through that deadline. A negative deadline also returns `none`.

# Pin a five-link arm at three points
%%%
tag := "planning-guided-ik"
%%%

A crane has two folding sections joined by a rigid spacer. Pin the first section at (2, 0, 0), the spacer at (2, 0, 1) and the hook at (4, 0, 1). Each {name}`Gamelib.Animation.GuidedIK.Span.pair` takes its link lengths from a straight reference pose. The poles put the two free joints on opposite sides of the arm.

Import `Gamelib.Presentation.GuidedIK`.

```lean
namespace PlanningExamples.Crane
open Gamelib Gamelib.Animation Gamelib.Animation.GuidedIK

def base : Vector3 := ⟨0,0,0⟩
def straight (n : Rat) : TwoBone := ⟨base,⟨n,0,0⟩,⟨2*n,0,0⟩⟩
def crane (spacerSq : Rat) : List Span :=
  [.pair ⟨2,0,0⟩ (straight 2) ⟨0,1,0⟩,
   .single ⟨2,0,1⟩ spacerSq,
   .pair ⟨4,0,1⟩ (straight 3) ⟨2,-1,1⟩]

def heights (joints : List (Option Joint)) :=
  joints.map fun joint => joint.map fun j => (j.box.y.first,j.box.y.last)
#guard (solve? 100 base (crane 1)).map heights ==
  some [some (173/100,174/100),none,some (-283/100,-282/100)]
#guard (solve? 100 base (crane 4)).isNone
end PlanningExamples.Crane
```

{name}`Gamelib.Animation.GuidedIK.solve?` encloses the two joint heights √3 and −√8 separately. The middle row is empty because {name}`Gamelib.Animation.GuidedIK.Span.single` has no free joint. Changing the spacer’s squared length to four makes its pins incompatible, so the whole solve fails.

# Reach a target without intermediate pins
%%%
tag := "planning-free-ik"
%%%

A three-link arm can fold back to its base if all three links have length one. Replace the middle link with a six-unit beam and the tip stays at least four units from the base. Give {name}`Gamelib.Animation.FreeIK.solve?` the link lengths in order and the target distance. The initial axis points toward the target.

Import `Gamelib.Presentation.FreeIK`.

```lean
namespace PlanningExamples.FoldingArm
open Gamelib.Animation.FreeIK

#guard (solve? [1,1,1] 0).any fun p =>
  p.error == 0 && p.steps == [⟨1,0⟩,⟨1/2,3/4⟩,⟨1,0⟩]
#guard (solve? [1,6,1] 2).any fun p => p.reach == 4 && p.error == 2
#guard (solve? [1,6,1] 9).any fun p => p.reach == 8 && p.error == 1
#guard (solve? [1,-1,1] 2).isNone
end PlanningExamples.FoldingArm
```

Each {name}`Gamelib.Animation.FreeIK.Step` stores the forward offset and the square of the transverse offset. For the middle step of the folded arm the transverse offset is √3/2. Use {name}`Gamelib.Animation.FreeIK.Step.bounds?` for a rational enclosure. Reorient the local frame toward the selected tip after each link. The nearest-tip guarantee assumes free joints with no obstacles or angle limits.

# Bracket a rotating sphere’s first contact
%%%
tag := "planning-orbit-contact"
%%%

A sphere center moves on a circle of radius five. Set the half-angle tangent to time squared. The center passes through (3,4,0) only at √(1/2) of the frame. Use zero contact distance to test this single instant.

Import `Gamelib.Physics.OrbitContact`.

```lean
namespace PlanningExamples.Orbit
open Gamelib.Motion

def pass : OrbitContact :=
  {arm := 5, target := ⟨3,4,0⟩, distance := 0, power := 1}

#guard pass.first? 10 == some (724/1024,725/1024)
#guard pass.clearThrough (724/1024) && !pass.clearThrough (725/1024)
#guard {pass with target := ⟨3,4,1⟩}.first? 10 == none
end PlanningExamples.Orbit
```

{name}`Gamelib.Motion.OrbitContact.clearThrough` checks the frame through the given time. A negative deadline gives an empty prefix. Deadlines past one cover only the unit frame. The upper endpoint returned by {name}`Gamelib.Motion.OrbitContact.first?` can lie after separation. For spheres with positive radii, use their sum as the contact distance. The second center stays fixed in the orbit frame.

# Find the first moving platform under a jump
%%%
tag := "verification-ballistic-landing"
%%%

A foot launches from the origin at horizontal speed one and vertical speed four. Gravity reduces vertical speed by two per second. A lift rises at one unit per second and tracks the foot horizontally.

Import `Gamelib.Physics.BallisticLanding`.

```lean
namespace VerificationExamples.Lift
open Gamelib.Motion

def jump : Flight := ⟨0,0,1,4,2,1/2⟩
def floorTop : MovingTop := {x := 4,y := 0,halfWidth := 1/2,stop := 4}
def lift := {floorTop with x := 0,vx := 1,vy := 1}
def first := jump.first? [("floor",floorTop),("lift",lift)]

#guard first.map Prod.fst == some "lift"
#guard (first.bind fun hit => hit.2.bounds? 100) == some (3,3)
#guard (jump.crossing? {lift with stop := 2}).isNone
end VerificationExamples.Lift
```

{name Gamelib.Motion.Flight.first?}`Flight.first?` compares exact crossing times and keeps the first listed surface on a tie. Use {name Gamelib.Motion.LandingTime.bounds?}`LandingTime.bounds?` to display the result. A foot must descend relative to the world and the surface. Touching only the edge does not count. Split a reversing lift at each turn and express every segment’s position relative to launch time.
