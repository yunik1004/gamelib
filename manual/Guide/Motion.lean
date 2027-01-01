import VersoManual
import Gamelib.Physics.BodyDynamics
import Gamelib.Physics.ContactTime
import Gamelib.Physics.RotationSearch
import Gamelib.Physics.TensorDynamics
import Gamelib.Presentation.Puppet
import Gamelib.Presentation.SpellEffect
import Gamelib.Space.Passage.Dash
import Gamelib.Space.Passage.Heading
import Gamelib.Time.CycleIndices
import Gamelib.Time.PausePlan
import Gamelib.Time.PlaybackRate
import Gamelib.Time.WindowPeak
import Gamelib.World.Basic

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Dashes, contact and clips" =>
%%%
tag := "motion"
%%%

These checks look at one movement or one clip at a time. To move bodies under laws, {ref "world-matter"}[build a world].

* Dashes: {ref "planning-grid-dash"}[a dash before a wall].
* Contact: {ref "planning-contact-window"}[a landing between ticks], {ref "assets-moving-contact"}[a moving contact] and {ref "assets-coupled-hinge"}[a hinge].
* Clips: {ref "assets-switch-speeds-during-playback"}[a change of speed] and {ref "assets-pause-selected-tracks-on-a-shared-timeline"}[a pause].
* Figures and effects: {ref "assets-check-a-flat-figure"}[a flat figure] and {ref "assets-check-the-picture-of-a-skill"}[the picture of a skill].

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

# Find contact during a turn and apply a force
%%%
tag := "assets-moving-contact"
%%%

The blade tip turns through half a circle. It passes through a point
that the start, midpoint and end samples all miss.

Import `Gamelib.Physics.RotationSearch`, `Gamelib.Physics.BodyDynamics`.

```lean
namespace AssetsExamples.MovingContact
open Gamelib Gamelib.Motion

def swing : RigidSweep := ⟨{},{rotation := {q := ⟨0,0,0,1⟩}}⟩
def point (x y : Rat) : Sphere Unit := {id := (),center := ⟨x,y,0⟩,radius := 0}
def search (b : Sphere Unit) := RotationSearch.search swing ⟨{},{}⟩ (point 2 0) b

#guard search (point (8/5) (6/5)) 0 == .unresolved 0 1
#guard search (point (8/5) (6/5)) 1 == .hit (1/4)
#guard search (point 0 3) 4 == .clear

def shield : DynamicBody := {}
def moved := shield.advance 1 ⟨0,2,0⟩ ⟨1,0,0⟩
#guard moved.pose.position == ⟨0,2,0⟩
#guard moved.pose.rotation.rotate ⟨1,0,0⟩ == ⟨0,1,0⟩

def strap : Pin Bool := {a := false,b := true,u := ⟨0,0,0⟩,v := ⟨0,0,0⟩}
def bodies (held : Bool) := if held then moved else shield
#guard (Pin.solve? [strap] bodies 0).isNone
#guard (Pin.solve? [strap] bodies 1).isSome
end AssetsExamples.MovingContact
```

{name Gamelib.Motion.RotationSearch.search}`RotationSearch.search` reports
one exact contact time. An earlier contact may exist. A clear result rules
out contact at every rational fraction of the frame. An unresolved result
gives the first interval that the search could not exclude at this depth.

The example chooses the force and its point of application.
{name Gamelib.Motion.DynamicBody.advance}`DynamicBody.advance` uses a
first-order angular step with isotropic inertia.
{name Gamelib.Motion.Pin.solve?}`Pin.solve?` translates the bodies to align
their anchors and preserves velocities. It returns a pose only if every
pin holds after the requested passes.

# Constrain a hinged rotor
%%%
tag := "assets-coupled-hinge"
%%%

Fix the rotor center to its base and allow spin around the z axis. Three rows constrain the center velocity. Two more constrain spin around x and y. The rotor starts with angular momentum on all three axes.

Import `Gamelib.Physics.TensorDynamics`.

```lean
namespace AssetExamples.Rotor
open Gamelib Gamelib.Motion

def tensor : InverseTensor := {xx := 2,yy := 3,zz := 4,xy := 1}
def bodies (base : Bool) : TensorBody :=
  if base then {inverseMass := 0,inertia := none}
  else {inertia := some tensor,velocity := ⟨1,2,3⟩,momentum := ⟨1,2,3⟩}
def x : AxisJoint Bool :=
  {a := false,b := true,u := ⟨0,0,0⟩,v := ⟨0,0,0⟩,axis := ⟨1,0,0⟩}
def y := {x with axis := ⟨0,1,0⟩}
def z := {x with axis := ⟨0,0,1⟩}
def hinge := [x,y,z,{x with angular := true},{y with angular := true}]

#guard (bodies false).spin == ⟨4,7,12⟩
#guard (AxisJoint.solve? hinge bodies).any fun out =>
  (out false).velocity == ⟨0,0,0⟩ && (out false).spin == ⟨0,0,12⟩
#guard (AxisJoint.solve? ({z with angular := true,target := 3} :: hinge) bodies).any
  fun out => (out false).spin == ⟨0,0,3⟩
#guard (AxisJoint.solve? (x :: hinge) bodies).isNone

def release (ticks : Nat) : Option TensorBody := do
  let mut rotor := bodies false
  for _ in [:ticks] do
    rotor ← rotor.advanceRounded? 65536 (1/60) ⟨0,0,0⟩ ⟨0,0,0⟩
  return rotor
#guard (release 60).any fun out =>
  out.momentum == ⟨1,2,3⟩ && out.pose.rotation.q.w.den ≤ 65536
end AssetExamples.Rotor
```

{name Gamelib.Motion.TensorBody}`TensorBody` stores world angular momentum. The off-diagonal entry in {name Gamelib.Motion.InverseTensor}`InverseTensor` couples x and y. A motor row changes the free spin from 12 to 3. Duplicating a row makes the system singular, so {name Gamelib.Motion.AxisJoint.solve?}`AxisJoint.solve?` fails. {name Gamelib.Motion.AxisJoint.solve?_spec}`AxisJoint.solve?_spec` guarantees each requested velocity on success. The solver leaves positions unchanged.

The last check releases the rotor for one second without external forces. Exact rational rotations can develop large denominators. {name Gamelib.Motion.TensorBody.advanceRounded?}`TensorBody.advanceRounded?` rounds unlocked coordinates to multiples of 1/65536 in this example. It rejects zero precision and nonpositive time steps. {name Gamelib.Motion.TensorBody.advanceRounded?_rotation}`TensorBody.advanceRounded?_rotation` bounds each quaternion component error by 1/131072 after scaling the largest absolute component to one. This bound compares one step with its unrounded result. Errors can accumulate across steps.

# Switch speeds during playback
%%%
tag := "assets-switch-speeds-during-playback"
%%%

Start at half speed. At playback tick 1 the clip has advanced half a source tick. Switching to 1.5× carries that half tick forward, so the next update reaches source tick 2 and delivers both markers.

Import `Gamelib.Time.PlaybackRate`.

```lean
namespace AssetsExamples.SwitchSpeedsDuringPlayback
open Gamelib

def slow : PlaybackRate := .mk 1 2
def clock := slow.clock.change 1 (.mk 3 2)
def cues (a b : Nat) : Timeline Nat String :=
  let xs : Timeline Nat String := [⟨0,"start"⟩,⟨1,"step"⟩,⟨2,"dust"⟩]
  xs.filter fun e => a ≤ e.atTime && e.atTime < b

#guard clock.position 1 == 1/2
#guard clock.sourceAt 2 == 2
#guard clock.events cues 0 2 == [⟨0,"start"⟩]
#guard clock.events cues 2 3 == [⟨2,"step"⟩,⟨2,"dust"⟩]
end AssetsExamples.SwitchSpeedsDuringPlayback
```

`clock.change b rate` keeps the old schedule through tick `b` and replaces all later speed changes. Apply changes in time order to keep each segment. A second change at the same tick replaces the first. The clock stores the exact rational position at each switch. Looking up earlier ticks can traverse later changes, without scanning the intervening ticks.

For a window ending at or before `b + 1`, `PlaybackClock.events_before` proves that the switch leaves the event list unchanged.

# Pause selected tracks on a shared timeline
%%%
tag := "assets-pause-selected-tracks-on-a-shared-timeline"
%%%

Use `PausePlan` to hold a character pose while the music and interface keep running. The two pauses below overlap. Together they stop five steps, from wall tick 1 through the step ending at tick 6.

Import `Gamelib.Time.PausePlan`.

```lean
namespace AssetsExamples.PauseSelectedTracksOnASharedTimeline
open Gamelib

def pauses := PausePlan.prepare [⟨3,6,by decide⟩,⟨1,4,by decide⟩]
def slow : PlaybackRate := .mk 1 2
def character := pauses.apply (slow.clock.change 2 (.mk 3 2))

#guard (List.range 9).map pauses.elapsed == [0,1,1,1,1,1,1,2,3]
#guard character.position 6 == 1/2
#guard character.due 1 == 7
#guard character.position 8 == 5/2
end AssetsExamples.PauseSelectedTracksOnASharedTimeline
```

A window `[a,b)` blocks each step from `t` to `t+1` for `a ≤ t < b`. Markers due at `a` still fire. The pose stays fixed through `b`, so the next marker can fire at `b+1` at the earliest. `PausePlan.events_hold` proves that the event window `[a+1,b+1)` is empty whenever the pauses cover every step.

Prepare the windows once in any order. Overlaps and duplicates count once. Apply the plan to each affected clock after scheduling its speed changes in playback ticks. Read poses and events from the resulting clock in wall ticks. In the example the switch at playback tick 2 moves to wall tick 7. Unaffected tracks keep their original clocks.

`elapsed_step` relates the interval calculation to advancing one tick at a time. `due_le_iff` identifies the first wall tick that reaches each playback tick. Both lookups scan windows up to the requested time and skip gaps by arithmetic.

# Find the next marker after a pause
%%%
tag := "assets-find-the-next-marker-after-a-pause"
%%%

A clip has five markers at source ticks 0, 2, 4, 6 and 8. Playback starts at half speed. After two playback ticks it advances four source ticks per step. A pause freezes the step from wall tick 1 and playback resumes at wall tick 6.

Import `Gamelib.Time.CycleIndices`, `Gamelib.Time.PausePlan`.

```lean
namespace AssetsExamples.NextMarker
open Gamelib

def pulse : Cycle := ⟨0,2,by decide⟩
def clock := (PlaybackRate.mk 1 2).clock.change 2 (.mk 4 1)
def pauses := (PausePlan.prepare [⟨1,6,by decide⟩]).index
def markers := pulse.toEventGrid.through (pauses.apply clock).toEventGrid

#guard (List.range 5).map markers.due == [0,8,8,9,9]
#guard markers.nextIndex? 5 6 == some 1
#guard markers.clipIndices 5 8 9 == [1,2]
#guard markers.clipIndices 5 9 10 == [3,4]
#guard markers.nextIndex? 5 10 == none
end AssetsExamples.NextMarker
```

Pass the event count as the first argument to `nextIndex?` and `clipIndices`. At tick 8 two markers fire together. The lookup returns the first pending index, and the buffer includes both in source order. After tick 9 the clip has no remaining markers. The underlying grid continues indefinitely.

`EventGrid.clipIndices_append` proves that splitting a buffer preserves the list of indices. `PausePlan.clipIndices_hold` rules out repeated markers during a pause. For fixed speed without pauses, use `rate.toEventGrid` directly.

# Reuse a pause schedule across frames
%%%
tag := "assets-reuse-a-pause-schedule-across-frames"
%%%

Build one index per plan when many tracks or frames share the same pauses. The index stores one entry per input window. Building it takes a single pass over the prepared plan. Each lookup uses binary search, including when windows overlap or share an endpoint.

Import `Gamelib.Time.PausePlan`.

```lean
namespace AssetsExamples.ReuseAPauseScheduleAcrossFrames
open Gamelib

def plan := PausePlan.prepare [⟨2,5,by decide⟩,⟨4,7,by decide⟩]
def idx := plan.index
def track := idx.apply (PlaybackRate.mk 1 1).clock

#guard idx.paused 6 && !idx.paused 7
#guard idx.elapsed 7 == 2
#guard idx.nextFree 4 == 7
#guard track.due 2 == 2
#guard track.due 3 == 8
example (c : PlaybackClock) : idx.apply c = plan.apply c := idx.apply_eq c
end AssetsExamples.ReuseAPauseScheduleAcrossFrames
```

`idx.nextFree t` returns the first unpaused tick at or after `t`. The step from that tick to the next advances playback. Here the pose reaches source tick 2 just as the pause starts. Its marker fires at wall tick 2. The clock holds that pose through wall tick 7 and reaches source tick 3 at wall tick 8. Use `Index.apply_eq` to transfer a proof about the original clock to the indexed one.

# Check a flat figure that bends
%%%
tag := "assets-check-a-flat-figure"
%%%

Bend a drawn face with two parameters. Give a form for each pair of keys. If the form for a corner is missing, the check names it.

Import `Gamelib.Presentation.Puppet`.

```lean
namespace AssetsExamples.Head
open Gamelib Puppet

def face : Shape := .oval ⟨0,0⟩ 100 130
def turned (turn nod : Float) : Array Pt :=
  face.points.map fun (p : Pt) =>
    let round := 1-(p.x/110)*(p.x/110)
    ⟨p.x*(1-0.15*turn.abs)+30*turn*round,p.y+20*nod*round-8*turn*nod*p.x/100⟩
def head : Keyed := .across "turn" [-1,0,1] "nod" [-1,0,1] turned

#guard head.issues face 0.5 1.5 == []
#guard (head.without 2 2).issues face 0.5 1.5 == [.corner 1 1]
end AssetsExamples.Head
```

{name Gamelib.Puppet.Keyed.issues}`Keyed.issues` also checks each blend between the forms of one layer. A triangle must keep half of its area here, and no edge may become more than half as long again. The search divides each blend until its bounds decide the case, and reports a case that stays undecided. It computes the bounds with exact fractions of the given numbers. {name Gamelib.Puppet.Model.audit}`Model.audit` checks a complete portrait with parents and gaps, but only in the poses that it samples. Random poses seldom reach a corner of many parameters, so add the corners yourself.

Let a foot move back while it carries the body. The walk of the game must have the same speed.

Continue in the same file.

```lean
namespace AssetsExamples.Steps
open Gamelib Puppet

def leg : Skeleton where
  bones := [{name := "foot", joint := ⟨0,10⟩, tip := ⟨20,0⟩}]
  slots := [⟨"foot","foot",some "boot"⟩]
  skins := [⟨"plain",[{slot := "foot", name := "boot", shape := .grid ⟨-10,0⟩ ⟨20,15⟩}]⟩]

def walk (speed : Float) : Motion where
  clip := {
    name := "walk", length := 24, loops := true, events := [⟨12,"step"⟩]
    tracks := [(⟨"foot",.x⟩,[⟨0,-30,.line⟩,⟨12,30,.line⟩,⟨24,-30,.line⟩])]}
  stances := [⟨"foot",⟨0,0⟩,12,24⟩]
  speed

def slides (speed : Float) : Bool :=
  !((walk speed).issues leg "plain" {kink := 1000}).isEmpty
#guard !slides 150
#guard slides 200
#guard ((walk 150).clip.fired 0 24).length == 1
end AssetsExamples.Steps
```

The foot moves 60 pixels in 12 ticks, which is 150 pixels in a second. {name Gamelib.Puppet.Motion.issues}`Motion.issues` finds the slide if the game moves the figure at 200 pixels in a second. It also checks the seam of the loop, the limits of joints, targets out of reach and bones that a skin lacks. {name Gamelib.Puppet.Motion.allMixes}`Motion.allMixes` looks for snaps between clips, and {name Gamelib.Puppet.Attack.issues}`Attack.issues` compares a strike with the rules of the game.

These checks compare numbers. They cannot tell whether a face is appealing or whether a motion has weight. Show the figure to an artist and to players. The model is not the exact math of any animation product, so test the final figure in your engine too.

# Find a peak and the first tick over budget
%%%
tag := "assets-window-peak"
%%%

An effect adds one light every three ticks until twelve lights are on. The scene has room for eight. Tick 27 needs the ninth light. The load reaches twelve at tick 36 and stays there.

Import `Gamelib.Time.WindowPeak`.

```lean
namespace AssetsExamples.WindowPeak
open Gamelib

def lights (t : Nat) := min 12 (t / 3)
def cap (_ b : Nat) := lights (b-1)

theorem covers (a b t : Nat) (_ : a ≤ t) (hi : t < b) : lights t ≤ cap a b := by
  unfold cap lights
  omega

def scene : Window := ⟨0,120,by decide⟩
#guard scene.peakBy lights cap covers == (36,12)
#guard scene.firstAbove lights cap covers 8 == some 27
#guard scene.firstAbove lights cap covers 12 == none
end AssetsExamples.WindowPeak
```

Supply a score at each tick and an upper bound for each half-open interval. Here the load never drops, so the final included tick gives a valid bound. For a load that rises and falls, the final tick can miss a spike. Lean checks the bound proof in both calls.

The search skips a range when its bound cannot beat the best score so far. A loose bound can require a full scan. `Window.peakBy_eq` and `Window.firstAbove_eq` prove that changing the bound preserves the result when both bounds cover every interval.

# Check the picture of a skill
%%%
tag := "assets-check-the-picture-of-a-skill"
%%%

A bomb hits a circle of three meters after one second. Its ring must show this circle early enough, and the blast must
fade soon. The check compares the plan of the picture with the rules of the skill.

Import `Gamelib.Presentation.SpellEffect`.

```lean
namespace AssetsExamples.SkillPicture
open Gamelib SpellEffect

def demands : Demands := { grounds := [⟨60,84,48⟩,⟨92,90,96⟩], react := 0.5 }
def ring (radius : Float) : Layer :=
  { name := "ring", area := .disc 6 0 radius, color := ⟨250,205,80⟩, opacity := 0.9
    start := 0, full := 0.1, fade := 1, stop := 1.2 }
def blast : Layer :=
  { name := "blast", area := .disc 6 0 3, color := ⟨250,205,80⟩
    start := 1, full := 1, fade := 1.1, stop := 1.5 }
def bomb (radius : Float) : Skill :=
  { name := "bomb", rank := 2, strikes := [⟨1,1.1,.disc 6 0 3⟩], layers := [ring radius,blast] }

def hides : Issue → Bool
  | .hidden .. => true
  | _ => false
def overstates : Issue → Bool
  | .overstates .. => true
  | _ => false

#guard (bomb 3).issues demands == []
-- A small ring hides a part of the danger. A large ring shows danger where nothing happens.
#guard (bomb 2).issues demands |>.any hides
#guard (bomb 4).issues demands |>.any overstates
end AssetsExamples.SkillPicture
```

{name Gamelib.SpellEffect.upstaged}`SpellEffect.upstaged` finds a plain attack that looks stronger than an ultimate. {name Gamelib.SpellEffect.covered}`SpellEffect.covered` finds a warning
that disappears under the pictures of other skills. The checks read the plan. Look at the finished effect in the camera of
the game too.
