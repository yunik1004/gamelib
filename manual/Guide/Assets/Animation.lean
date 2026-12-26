import VersoManual
import Gamelib.Presentation.BlendMachine
import Gamelib.Presentation.Animation
import Gamelib.Presentation.Markers.Layer
import Gamelib.Presentation.Markers.Loop
import Gamelib.Presentation.Markers.Seek
import Gamelib.Presentation.Markers.Track
import Gamelib.Presentation.Placement.Contact
import Gamelib.Presentation.Placement.Paths
import Gamelib.Presentation.Placement.Slide
import Gamelib.Presentation.Placement.Ticks
import Gamelib.Presentation.Puppet
import Gamelib.Space.Rotation
import Gamelib.Time.CycleIndices
import Gamelib.Time.PausePlan
import Gamelib.Time.PlaybackRate

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Layer a landing over a walk cycle" =>
%%%
tag := "assets-layer-a-landing-over-a-walk-cycle"
%%%

Keep the walk cycle running while a landing lowers the hips. A jump at tick 3 cancels the landing. The arm continues to follow the walk throughout.

Import `Gamelib.Presentation.Animation`.

```lean
namespace AssetsExamples.LayerALandingOverAWalkCycle
open Gamelib Gamelib.Animation

inductive Channel where
  | hips | arm
  deriving DecidableEq

def pose (height angle : Rat) : Channel → Rat
  | .hips => height
  | .arm => angle

def walk : Animation Nat (Channel → Rat) :=
  ⟨[⟨0,pose 10 0⟩,⟨2,pose 12 20⟩,⟨3,pose 11 10⟩]⟩
def landing : Animation Nat (Channel → Rat) :=
  ⟨[⟨0,pose 0 0⟩,⟨1,pose (-3) 5⟩,⟨3,pose 0 0⟩]⟩

def trace : Option (List (Rat × Rat)) := do
  let cycle ← walk.prepare 4
  let impact ← landing.prepare 4
  let base : Layer Channel :=
    {clip := cycle, slot := ⟨0,12,by decide⟩, looping := true, mode := .override}
  let lower : Layer Channel :=
    {clip := impact, slot := ⟨1,5,by decide⟩, mode := .additive,
     mask := (· == .hips), cut := some 3}
  let playback := prepareLayers [base,lower]
  return (List.range 5).map fun t =>
    let p := playback.poseAt (pose 0 0) t
    (p .hips,p .arm)

#guard trace == some [(10,0),(11,10),(9,20),(11,10),(10,0)]
end AssetsExamples.LayerALandingOverAWalkCycle
```

At tick 2 the walk sets the hips to 12 and the arm to 20. The landing adds −3 to the hips. The mask excludes its arm offset of 5. At tick 3 the cut removes the landing immediately. The walk reaches its last key and wraps at tick 4.

`Animation.prepare` accepts exactly the clips that pass `Animation.fits` for their actual frame count. Use strictly increasing local key times starting at zero and ending before the duration. Preparation returns `none` for malformed clips. `Clip.sample` accepts a local tick within the clip. It preserves every key and holds the final pose until the end. Choose `.linear` for scalar interpolation or `.hold` for stepped changes. A loop jumps back to the first key without interpolating across the seam.

`poseAt` applies layers in list order. An override moves the current value toward the key value. An additive layer adds an offset. Both scale the change by the layer weight times its scheduled fade gain. Each mask selects channels independently. Choose a consistent unit per channel.

For repeated playback, call `prepareLayers` once and reuse `playback.poseAt` with the current base pose and global tick. Each layer stores an array of keys. Binary search locates its active segment even when ticks arrive out of order. The playback evaluates the segment and fade once per active layer for each pose. Bind the returned `Pose` before reading several channels. Call it as a function or pass `p.read` where a channel function is required. `prepareLayers_poseAt` proves equality with `poseAt` for every channel. Rebuild the playback when the layer list or its settings change.

The slot and optional cut use global ticks with exclusive ends. A one-shot also ends when the clip runs out. A loop repeats inside its slot. The fade spans the scheduled slot and keeps its timing when a cut interrupts playback. `Layer.before_cut` proves that setting a future cut preserves earlier poses. `poseAt_masked` proves that a stack leaves any channel excluded by every mask unchanged.

# Emit footsteps across playback updates
%%%
tag := "assets-emit-footsteps-across-playback-updates"
%%%

Use local markers for sounds or effects tied to a clip. The walk below repeats every four ticks starting at global tick 10. An update from tick 11 to tick 17 crosses a loop boundary. A cut at tick 16 cancels the second right step.

Import `Gamelib.Presentation.Markers.Layer`.

```lean
namespace AssetsExamples.EmitFootstepsAcrossPlaybackUpdates
open Gamelib Gamelib.Animation

def walk : Animation Nat (Unit → Rat) := ⟨[⟨0,fun _ => 0⟩,⟨2,fun _ => 1⟩]⟩

def steps : Option (Timeline Nat String) := do
  let clip ← walk.prepare 4
  let markers ← (clip.markers [⟨2,"right"⟩,⟨0,"left"⟩,⟨2,"dust"⟩]).toOption
  let layer : Layer Unit := {
    clip, slot := ⟨10,30,by decide⟩, looping := true, mode := .override, cut := some 16 }
  guard (layer.eventCount markers 10 17 == 4)
  return layer.events markers 10 11 ++ layer.events markers 11 17

#guard steps == some [⟨10,"left"⟩,⟨12,"right"⟩,⟨12,"dust"⟩,⟨14,"left"⟩]
end AssetsExamples.EmitFootstepsAcrossPlaybackUpdates
```

`Clip.markers` accepts local ticks from zero up to the exclusive clip duration. Markers can fall between pose keys. On failure the error contains every invalid entry in input order. Prepare the markers once and reuse them with the layer. The example converts the error to `none` for brevity.

`Layer.events markers start stop` includes the start tick and excludes the stop tick. Equal or reversed endpoints yield an empty list. Pass the same endpoint twice while paused. To resume, use the previous stop as the next start. `events_append` proves that adjacent updates give the same list as a single update. The function calculates the first relevant repetition by division and sorts emitted events by global tick. Ties preserve declaration order, including duplicates.

`Layer.markerCount` counts visits to one local tick. `Layer.eventCount` sums those counts over the marker list without building a timeline. The two entries at tick 2 each contribute one event. `Layer.events_length` proves that the total equals the length of the emitted list. `Layer.eventCount_add` lets you split the count at any tick in the interval, including either endpoint.

The slot, loop setting, clip duration and cut determine which ticks play. `events_at` relates every returned tick to `localTick`. Masks, fades and zero pose weight leave markers active.

# Seek an event or read a slice of a looping clip
%%%
tag := "assets-seek-emission"
%%%

Each four-tick cycle emits a step and a puff of dust at the same tick. Use `eventAt?` to jump to one event or `eventSlice` to read several without building the preceding timeline.

Import `Gamelib.Presentation.Markers.Seek`.

```lean
namespace AssetsExamples.Emission
open Gamelib Gamelib.Animation

def cycles : Nat := 10^12

def checkSlice : Bool := Id.run do
  let walk : Animation Nat (Unit → Rat) := ⟨[⟨0,fun _ => 0⟩]⟩
  let some clip := walk.prepare 4 | return false
  let .ok cues := clip.markers [⟨2,"step"⟩,⟨2,"dust"⟩] | return false
  let layer : Layer Unit := {
    clip, slot := ⟨0,4*cycles,by decide⟩, looping := true, mode := .override }
  let seek := layer.eventAt? cues 0 (4*cycles)
  let slice := layer.eventSlice cues 0 (4*cycles)
  return seek (2*cycles-1) == some ⟨4*cycles-2,"dust"⟩ &&
    seek (2*cycles) == none &&
    slice 1 2 == [⟨2,"dust"⟩,⟨6,"step"⟩] &&
    slice (2*cycles-1) 3 == [⟨4*cycles-2,"dust"⟩]

#guard checkSlice
end AssetsExamples.Emission
```

Count events from zero within the window, including the start tick and excluding the stop tick. With `slice 1 2`, skip the first step and read its dust cue followed by the next cycle’s step. Ask for three events from the final dust cue and you get just that cue.

`Layer.eventAt?_eq` proves that seeking agrees with indexing `Layer.events`. By `Layer.eventSlice_eq`, a slice gives the same result as applying `drop offset` and then `take limit` to that list. Both operations preserve declaration order at a shared tick.

# Repeat markers after an intro
%%%
tag := "assets-repeat-markers-after-an-intro"
%%%

The opening cue plays once. The rhythm repeats ticks 2 through 4, so the two markers at tick 2 return together at ticks 5 and 8. A marker at the exclusive stop never plays.

Import `Gamelib.Presentation.Markers.Loop`.

```lean
namespace AssetsExamples.RepeatMarkersAfterAnIntro
open Gamelib

def rhythm : Window := ⟨2,5,by decide⟩
def cues : Timeline Nat String :=
  [⟨4,"clap"⟩,⟨2,"beat"⟩,⟨0,"opening"⟩,⟨5,"outro"⟩,⟨2,"flash"⟩]

#guard rhythm.loopEvents cues 0 5 ==
  [⟨0,"opening"⟩,⟨2,"beat"⟩,⟨2,"flash"⟩,⟨4,"clap"⟩]
#guard rhythm.loopEvents cues 5 9 ==
  [⟨5,"beat"⟩,⟨5,"flash"⟩,⟨7,"clap"⟩,⟨8,"beat"⟩,⟨8,"flash"⟩]

#guard rhythm.loopCount 2 5 9 == 2
#guard rhythm.loopEventCount cues 5 9 == 5
#guard rhythm.loopCount 0 0 9 == 1
#guard rhythm.loopCount 5 0 9 == 0
end AssetsExamples.RepeatMarkersAfterAnIntro
```

Pass elapsed local ticks to `Window.loopEvents`. Wrapping the query endpoints with `loopTick` would discard the number of repeats. The query includes its start and excludes its stop. Empty and reversed ranges return no events. The reader skips earlier repetitions by division and keeps declaration order for ties, including duplicates.

Use `rhythm.loopCount k a b` to count visits to local tick `k` in `[a,b)` without building a timeline. The clip visits tick 2 twice in `[5,9)`. Both the beat and flash fire on each visit. The clap fires once, so `rhythm.loopEventCount cues 5 9` gives five events. `loopEventCount_eq` proves that this count equals the event list length. `loopEventCount_add` proves that counts add across adjacent updates, even across the end of the intro.

`loopEvents_at` proves that the events at each elapsed tick match the markers at its {ref "audio-play-an-intro-once"}[clip position]. `loopEvents_append` proves that splitting a query preserves the complete event list. Pass `rhythm.loopEvents cues` to `PlaybackRate.events` or `PlaybackClock.events` to account for speed changes and pauses.

# Change playback speed
%%%
tag := "assets-change-playback-speed"
%%%

At 1.5× speed, playback tick 2 reaches source tick 3. The pose skips tick 2, but the step at tick 2 still plays before the dust effect at tick 3.

Import `Gamelib.Presentation.Markers.Layer`, `Gamelib.Time.PlaybackRate`.

```lean
namespace AssetsExamples.ChangePlaybackSpeed
open Gamelib Gamelib.Animation

def rate : PlaybackRate := .mk 3 2
#guard (List.range 5).map rate.sourceAt == [0,1,3,4,6]

def cues : Option (Timeline Nat String) := do
  let walk : Animation Nat (Unit → Rat) := ⟨[⟨0,fun _ => 0⟩]⟩
  let clip ← walk.prepare 4
  let markers ← (clip.markers [⟨3,"dust"⟩,⟨2,"step"⟩]).toOption
  let layer : Layer Unit := { clip, slot := ⟨0,4,by decide⟩, mode := .override }
  return rate.events (layer.events markers) 2 3

#guard cues == some [⟨2,"step"⟩,⟨2,"dust"⟩]
end AssetsExamples.ChangePlaybackSpeed
```

Pass `rate.sourceAt t` to `Playback.poseAt` and keep slots, cuts and fades in source ticks. Use absolute playback ticks from zero so fractional progress carries across updates. For runtime input, `PlaybackRate.ofTicks?` rejects a zero numerator or denominator. Pause by holding the playback clock still.

`rate.events` takes a half-open playback interval and queries only the corresponding source interval. It also accepts `MarkerTrack.events tracks`. A marker fires on the first tick that reaches or passes it, even if the pose has already left the slot. Holding a pose for several ticks never repeats its markers. `due_le_iff` proves the timing rule. `events_append` and `events_ordered` preserve the source reader’s guarantees about splitting updates and event order.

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

Use `clock.events (layer.events markers)` or `clock.events (MarkerTrack.events tracks)` with the same playback windows as before. For a window ending at or before `b + 1`, `PlaybackClock.events_before` proves that the switch leaves the event list unchanged. Supply `Layer.events_inside` or `MarkerTrack.events_inside` to establish that the reader respects its window.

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

# Choose one footstep track during a crossfade
%%%
tag := "assets-choose-one-footstep-track-during-a-crossfade"
%%%

Group the walk and run footsteps so that only the stronger layer supplies them. Keep independent effects such as dust on their own timeline.

Import `Gamelib.Presentation.Markers.Track`.

```lean
namespace AssetsExamples.ChooseOneFootstepTrackDuringACrossfade
open Gamelib Gamelib.Animation

def motion : Animation Nat (Unit → Rat) := ⟨[⟨0,fun _ => 0⟩]⟩

def transition : Option (Timeline Nat String × Timeline Nat String) := do
  let c ← motion.prepare 2
  let steps ← (c.markers [⟨0,"step"⟩]).toOption
  let strides ← (c.markers [⟨0,"stride"⟩]).toOption
  let dust ← (c.markers [⟨1,"dust"⟩]).toOption
  let walk : Layer Unit := {
    clip := c, slot := ⟨0,8,by decide⟩, mode := .override, looping := true, fade := ⟨0,4⟩ }
  let run : Layer Unit := {
    clip := c, slot := ⟨4,12,by decide⟩, mode := .override, looping := true, fade := ⟨4,0⟩ }
  let tracks : List (MarkerTrack Unit String) := [⟨walk,steps⟩,⟨run,strides⟩]
  return (MarkerTrack.events tracks 4 10,run.events dust 4 10)

#guard transition == some ([⟨4,"step"⟩,⟨6,"step"⟩,⟨8,"stride"⟩],
                           [⟨5,"dust"⟩,⟨7,"dust"⟩,⟨9,"dust"⟩])
end AssetsExamples.ChooseOneFootstepTrackDuringACrossfade
```

At tick 6 both layers have half weight. The walk wins because it appears first. By tick 8 only the run is active. Dust starts at tick 5 even while the walk supplies footsteps.

`MarkerTrack.leader` returns the zero-based index of the first track with the highest positive strength. Strength is the layer weight times its fade gain during playback and zero outside playback. A cut removes the track at the cut tick. Masks and blend modes do not affect selection. If all strengths are zero, the result is `none`.

`MarkerTrack.events` keeps every marker from the leader in declaration order. If the leader has no marker on a tick, the group emits nothing on that tick. Selection happens independently at each tick, so a change of leader can still produce steps on consecutive ticks. Use `leader_spec`, `events_at` and `events_append` to reason about ties, emitted markers and adjacent updates.

For groups with multiple tracks, each query stores one selection per distinct candidate tick and sorts only the events it keeps. The scan stops at the first track with strength one. The cache lasts for one query. Split a long recording into adjacent updates to bound its memory use.

# Rotate across zero or keep full turns
%%%
tag := "assets-rotate-across-zero-or-keep-full-turns"
%%%

Set `Layer.circular` for each absolute channel that should take the shortest path. A heading in degrees has period 360. A phase measured in turns has period 1. Leave the channel at `none` to preserve the number of turns in the keys.

Import `Gamelib.Presentation.Animation`.

```lean
namespace AssetsExamples.RotateAcrossZeroOrKeepFullTurns
open Gamelib Gamelib.Animation

def degrees : Circular := {period := 360}
def heading : Animation Nat (Unit → Rat) :=
  ⟨[⟨0,fun _ => 350⟩,⟨4,fun _ => 10⟩]⟩

def headings : Option (List Rat) := do
  let clip ← heading.prepare 5
  let layer : Layer Unit := {
    clip, slot := ⟨0,5,by decide⟩, mode := .override
    circular := fun _ => some degrees }
  return (List.range 5).map fun t =>
    degrees.wrap (layer.apply t (fun _ => 350) ())

#guard headings == some [350,355,0,5,10]
#guard degrees.delta 10 350 == -20
#guard degrees.delta 0 180 == -180
#guard [350,10].map (degrees.advance · 20) == [10,30]
example (a b offset : Rat) :
    degrees.delta (degrees.advance a offset) (degrees.advance b offset) =
      degrees.delta a b := degrees.delta_advance a b offset
end AssetsExamples.RotateAcrossZeroOrKeepFullTurns
```

Move both markers by 20 degrees with {name}`Gamelib.Circular.advance`. The first marker crosses zero. The signed gap stays at 20 degrees. {name}`Gamelib.Circular.delta_advance` proves this for any common offset.

Linear sampling takes the shortest arc between successive keys. A weighted override also takes the shortest arc from the current pose to the sampled target. At exactly half a turn, `Circular.delta` chooses the negative direction. `Circular.shortest` compares the displacement with every whole-turn shift of the target.

The output stays relative to the base pose, so the last sample in the example is 370 before wrapping. Use `Circular.wrap` for display or equality checks. A zero weight preserves the original value. At full weight, `Layer.circular_override` proves that the wrapped result equals the wrapped target.

Additive layers ignore `Layer.circular`. With offsets of 0 and 720 degrees, `.linear` gives two full spins. With `.hold`, the offset stays at 0 until the second key. Wrap the result after applying the layers.

# Rotate a model and its attachment points
%%%
tag := "assets-rotate-a-model-and-its-attachment-points"
%%%

Sample a quaternion clip once per tick. Apply that rotation to the model axes and to each offset from the pivot. This example turns the forward axis from positive Z to negative Z around positive Y. The roof stays upright.

Import `Gamelib.Space.Rotation`, `Gamelib.Presentation.Animation`.

```lean
namespace AssetsExamples.RotateAModelAndItsAttachmentPoints
open Gamelib

def forward : Vector3 := ⟨0,0,1⟩
def roof : Vector3 := ⟨0,1,0⟩
def socket := (Vec3.mk 0 2 3).toVector

def axes : Option (List (Vector3 × Vector3 × Vector3)) := do
  let finish ← Rotation3.ofUnit ⟨0,0,-1,0⟩
  let keys : Animation Nat Rotation3 := ⟨[⟨0,Rotation3.identity⟩,⟨4,finish⟩]⟩
  let clip ← keys.prepare 5
  let idx := clip.index
  return (List.finRange idx.duration).map fun t =>
    let r := idx.sample Rotation3.mix t
    (r.rotate forward,r.rotate roof,r.rotate socket)

#guard axes.bind (fun xs => xs[2]?) == some (⟨1,0,0⟩,roof,⟨3,2,0⟩)
#guard axes.bind (fun xs => xs[4]?) == some (⟨0,0,-1⟩,roof,⟨0,2,-3⟩)
end AssetsExamples.RotateAModelAndItsAttachmentPoints
```

For single clips, `clip.index` builds the same search structure independently of the interpolation function. Construction takes linear time and space in the key count. Each lookup uses logarithmically many key comparisons. `Clip.index_sample` proves that indexed and sequential sampling agree for any interpolation function and every valid local tick.

Use scalar-first Hamilton components `(w,x,y,z)`. `Rotation3.ofUnit` checks for squared length exactly one. Rounded export values can fail this check. `Rotation3.ofQuaternion` accepts any nonzero quaternion. Rotation divides out its squared length and returns rational coordinates. Structural equality compares stored components, so opposite signs compare unequal even though they rotate vectors identically.

`Rotation3.mix` aligns signs and linearly interpolates the components. With equal-length keys the resulting rotation follows normalized linear interpolation. Unequal lengths give the larger key more influence. Angular speed can vary. At a half turn the first nonzero component of each key is made positive to resolve the tie. Reversing the sign of either key preserves every rotated vector. Use intermediate keys to specify a longer path.

`a.compose b` applies `b` first. `compose_rotate`, `inverse_rotate` and `rotate_norm` prove the order, the inverse operation and preservation of squared length. A rotation acts on offsets about the origin. Use `Rigid3.point` to include translation.

# Place a nested attachment in world space
%%%
tag := "assets-place-a-nested-attachment-in-world-space"
%%%

A rover carries a mast with a lamp at its tip. The lamp model has its origin one unit below its mounting point. The rover faces positive X, so the four-unit offset along local Z moves the lamp along world X.

Import `Gamelib.Presentation.Placement.Paths`.

```lean
namespace AssetsExamples.PlaceANestedAttachmentInWorldSpace
open Gamelib

def parts : Assembly String String Unit :=
  [⟨⟨"rover","",()⟩,[⟨"top","mast"⟩]⟩,
   ⟨⟨"mast","",()⟩,[⟨"tip","lamp"⟩]⟩,
   ⟨⟨"lamp","",()⟩,[]⟩]

def joint : String → String → String → Option Joint3
  | "rover","top","mast" => some {socket := {position := ⟨0,2,0⟩}}
  | "mast","tip","lamp" => some {
      socket := {position := ⟨0,0,4⟩}, pivot := {position := ⟨0,1,0⟩} }
  | _,_,_ => none

def rover : Rigid3 := {position := ⟨10,0,0⟩, rotation := {q := ⟨1,0,1,0⟩}}
def lamp := parts.placeAt joint "rover" rover ["top","tip"]

private def checkResult1 : Bool :=
  lamp.toOption.any fun (asset,pose) =>
    asset.id == "lamp" && pose.position == ⟨14,1,0⟩ &&
      pose.point ⟨0,1,0⟩ == ⟨14,2,0⟩
#guard checkResult1

def plan := parts.preparePlacements "rover" [["top"],["top","tip"],["unknown"]]
def positions (world : Rigid3) :=
  (plan.run joint world).map fun r => r.toOption.map (·.2.position)

#guard positions rover == [some ⟨10,2,0⟩,some ⟨14,1,0⟩,none]
#guard positions {} == [some ⟨0,2,0⟩,some ⟨0,1,4⟩,none]
end AssetsExamples.PlaceANestedAttachmentInWorldSpace
```

A joint specifies a socket in the parent model and a pivot in the child model. Both can have a position and a rotation. The pivot defaults to the child's origin and identity orientation. `Rigid3.attach` aligns the frames by composing the parent pose, the socket and the inverse pivot. `Assembly.placeAt_child` proves that every point expressed in the pivot frame lands at the corresponding socket point.

`Assembly.placeAt` checks the entire assembly for structural issues before walking the requested path. It distinguishes a missing root, a missing slot and a missing joint. Only traversed edges need joint data. Two slots can reference the same asset and give it different world poses. `placeAt_sound` ties the result to `Assembly.resolve`. Use the returned asset ID and pose to continue along a longer path. `placeAt_append` proves this gives the same result as walking from the original root.

Changing the root pose moves every resolved point by the same rigid transform (`placeAt_rebase`). If placement fails, `placeAt_error_iff` proves that the new root pose produces the same diagnostic.

For repeated queries, call `preparePlacements` once per assembly, root and list of paths. Slot keys need a `Hashable` instance. The plan checks the structure once and groups paths by shared prefixes. Each call to `plan.run` takes the current joint frames and root pose. In the example both successful queries share the transform for `"top"`. The third result carries a `missingSlot` error, which the example converts to `none` for display.

`preparePlacements_run` proves that the list of results equals individual `placeAt` calls in request order, including duplicates and errors. An empty list of paths yields an empty list of results. To inspect structural errors independently of the requested paths, use `parts.issues`.

Use `world.relativeTo parent` to move an object under a new parent while keeping its world pose. Use `pose.rotation.rotate` for directions and `pose.point` for positions. Rigid transforms preserve distance and exclude scaling. Existing translation-only placements convert with `Attachment3.rigid`.

# Find the first frame where a hand leaves a handle
%%%
tag := "assets-hand-contact"
%%%

A character carries a crate in both hands. The crate follows the left hand. Its other handle sits two units along the crate's local X axis. The right palm may drift up to 1/8 unit from that handle.

Import `Gamelib.Presentation.Placement.Contact`.

```lean
namespace AssetsExamples.CarryCrate
open Gamelib

def parts : Assembly String String Unit :=
  [⟨⟨"body","",()⟩,[⟨"left","hand"⟩,⟨"right","palm"⟩]⟩,
   ⟨⟨"hand","",()⟩,[⟨"grip","crate"⟩]⟩,
   ⟨⟨"crate","",()⟩,[]⟩,⟨⟨"palm","",()⟩,[]⟩]

def frames (tick : Nat) : String → String → String → Option Joint3
  | "body","left","hand" => some {socket := {position := ⟨-1,0,0⟩}}
  | "hand","grip","crate" => some {socket := {}}
  | "body","right","palm" => some {socket := {position := ⟨1,tick/8,0⟩}}
  | _,_,_ => none

def grip : MountContact String :=
  ⟨["left","grip"],⟨2,0,0⟩,["right"],⟨0,0,0⟩,1/8⟩

#guard parts.contactIssue "body" grip (frames 1) == none
#guard parts.firstContactIssue "body" grip frames [0,1,2,3] == some (2,.separated (1/16))
end AssetsExamples.CarryCrate
```

{name Gamelib.MountContact}`MountContact` pairs two slot paths with a point in each model. Supply the maximum gap in length units. {name Gamelib.Assembly.contactIssue}`Assembly.contactIssue` accepts equality. At tick 2 the gap is 1/4 unit, so the reported squared distance is 1/16. A negative limit takes priority over a placement error on the left path, then the right path.

{name Gamelib.Assembly.firstContactIssue}`Assembly.firstContactIssue` prepares both paths once and checks samples in list order. {name Gamelib.Assembly.firstContactIssue_first}`firstContactIssue_first` proves every earlier sample passes for any root pose. This covers the supplied samples only. An empty list returns `none` even if a path is missing.

# Prove contact between keyframes
%%%
tag := "assets-slide-contact"
%%%

A carriage slides across a rail. A marker follows the tip of the carriage along a straight line. Both translations use the same fraction of the segment.

Import `Gamelib.Presentation.Placement.Slide`.

```lean
namespace AssetsExamples.Rail
open Gamelib

def parts : Assembly String String Unit :=
  [⟨⟨"rail","",()⟩,[⟨"slider","carriage"⟩,⟨"guide","marker"⟩]⟩,
   ⟨⟨"carriage","",()⟩,[]⟩,⟨⟨"marker","",()⟩,[]⟩]

def slides : String → String → String → Option JointSlide
  | "rail","slider","carriage" => some {
      start := {socket := {}}, socketEnd := ⟨-2,0,0⟩ }
  | "rail","guide","marker" => some {
      start := {socket := {position := ⟨1,0,0⟩}}, socketEnd := ⟨-1,0,0⟩ }
  | _,_,_ => none

def tip : MountContact String :=
  ⟨["slider"],⟨1,0,0⟩,["guide"],⟨0,0,0⟩,0⟩
def frames := Assembly.slideFrames slides

example (t : Rat) (lo : 0 ≤ t) (hi : t ≤ 1) (world : Rigid3) :
    parts.MeetsContact "rail" tip (frames t) world := by
  apply (parts.slideContact_iff "rail" tip slides).mp _ t lo hi world
  rw [Assembly.firstContactIssue_eq]
  decide +kernel

-- Replace the sliding carriage with a rotating one.
def turn (t : Rat) (parent slot child : String) : Option Joint3 :=
  if slot == "slider" then
    some {socket := {rotation := Rotation3.identity.mix {q := ⟨0,0,0,1⟩} t}}
  else frames t parent slot child

#guard parts.firstContactIssue "rail" tip turn [0,1] == none
#guard parts.contactIssue "rail" tip (turn (1/2)) == some (.separated 1)
end AssetsExamples.Rail
```

{name Gamelib.JointSlide}`JointSlide` keeps each local rotation fixed. Supply an end position for the socket, the pivot or both. Omitted positions stay fixed. {name Gamelib.Assembly.slideFrames}`Assembly.slideFrames` evaluates all joints at the same fraction. Values outside the unit interval extrapolate.

{name Gamelib.Assembly.slideContact_iff}`Assembly.slideContact_iff` proves that passing both endpoint checks covers every rational fraction from zero through one, including nested mounts. The root may move and rotate freely. In the rotating example the tip follows an arc while the marker follows a straight line. Their endpoints coincide, but they are one unit apart halfway through the turn.

# Find the closest approach between keyframes
%%%
tag := "assets-closest-slide"
%%%

A trolley passes a sensor on a rail. The sensor activates when its center is within 1/4 unit of the trolley's center. Both keyframes are out of range. Does the sensor activate during the slide?

Import `Gamelib.Presentation.Placement.Slide`.

```lean
namespace AssetsExamples.Sensor
open Gamelib

def rail : Assembly String String Unit :=
  [⟨⟨"rail","",()⟩,[⟨"track","trolley"⟩,⟨"fixed","sensor"⟩]⟩,
   ⟨⟨"trolley","",()⟩,[]⟩,⟨⟨"sensor","",()⟩,[]⟩]

def motion : String → String → String → Option JointSlide
  | "rail","track","trolley" => some {
      start := {socket := {position := ⟨-1,0,0⟩}}, socketEnd := ⟨2,0,0⟩ }
  | "rail","fixed","sensor" => some {
      start := {socket := {position := ⟨0,1/4,0⟩}} }
  | _,_,_ => none

def sensor : MountContact String :=
  ⟨["track"],⟨0,0,0⟩,["fixed"],⟨0,0,0⟩,1/4⟩
def frames := Assembly.slideFrames motion

#guard (rail.contactIssue "rail" sensor (frames 0)).isSome
#guard (rail.contactIssue "rail" sensor (frames 1)).isSome
#guard (rail.closestSlide "rail" sensor motion).toOption == some ⟨1/3,1/16⟩
#guard rail.contactIssue "rail" sensor (frames (1/3)) == none
end AssetsExamples.Sensor
```

The sensor activates at exactly 1/3 of the slide. {name Gamelib.Assembly.closestSlide}`Assembly.closestSlide` returns the minimizing fraction and the squared distance. Compare the latter with the squared activation radius. The minimizing fraction can differ from the first time the trolley enters a larger radius. Constant relative positions return fraction zero.

{name Gamelib.Assembly.closestSlide_contact_iff}`closestSlide_contact_iff` proves that a nonnegative limit covers the measured minimum exactly when the points come within range at least once. The measurement ignores the limit and reports placement errors separately. The proof uses the {ref "assets-slide-contact"}[same linear motion assumptions] as the check for contact throughout a segment. For spherical bounds, use the sum of the radii as the limit.

# Find the first and last contact ticks
%%%
tag := "assets-contact-ticks"
%%%

A platform moves from X = -1 to X = 2 over twelve ticks. A beacon at the origin lights up when the platform comes within 1/2 unit. Its light turns on at tick 2, stays on through tick 6 and turns off at tick 7.

Import `Gamelib.Presentation.Placement.Ticks`.

```lean
namespace AssetsExamples.Beacon
open Gamelib

def parts : Assembly String String Unit :=
  [⟨⟨"beacon","",()⟩,[⟨"rail","platform"⟩]⟩,⟨⟨"platform","",()⟩,[]⟩]

def motion : String → String → String → Option JointSlide
  | "beacon","rail","platform" => some {
      start := {socket := {position := ⟨-1,0,0⟩}}, socketEnd := ⟨2,0,0⟩ }
  | _,_,_ => none

def light (radius : Rat) : MountContact String :=
  ⟨["rail"],⟨0,0,0⟩,[],⟨0,0,0⟩,radius⟩

def lit (radius : Rat) (ticks : Nat) :=
  parts.slideContactTicks "beacon" (light radius) motion ticks

#guard (lit (1/2) 12).toOption == some (some (2,6))
#guard (lit 0 12).toOption == some (some (4,4))
#guard (lit 0 10).toOption == some none
end AssetsExamples.Beacon
```

{name Gamelib.Assembly.slideContactTicks}`Assembly.slideContactTicks` includes both endpoints and uses two binary searches. A zero-duration slide checks only the starting pose. A negative radius returns an error before either path is resolved. A valid slide with no contact tick returns `.ok none`.

With a zero radius the platform touches the beacon exactly one third of the way through. Over ten ticks that instant falls between samples. Use {ref "assets-closest-slide"}[closest approach] to detect contact between ticks. {name Gamelib.Assembly.slideContactTicks_spec}`slideContactTicks_spec` characterizes the sampled interval for every root pose.

# Trigger an event for contact between ticks
%%%
tag := "assets-swept-contact"
%%%

A cart moves from X = -1 to X = 2 in ten ticks. A gate at the origin triggers as the cart passes. The crossing falls between ticks 3 and 4. Sampling only at tick boundaries misses it.

Import `Gamelib.Presentation.Placement.Ticks`.

```lean
namespace AssetsExamples.Gate
open Gamelib

def track : Assembly String String Unit :=
  [⟨⟨"gate","",()⟩,[⟨"rail","cart"⟩]⟩,⟨⟨"cart","",()⟩,[]⟩]

def slide : String → String → String → Option JointSlide
  | "gate","rail","cart" => some {
      start := {socket := {position := ⟨-1,0,0⟩}}, socketEnd := ⟨2,0,0⟩ }
  | _,_,_ => none

def gate (radius : Rat) : MountContact String :=
  ⟨["rail"],⟨0,0,0⟩,[],⟨0,0,0⟩,radius⟩

#guard (track.slideContactTicks "gate" (gate 0) slide 10).toOption == some none
#guard (track.firstSlideContact "gate" (gate 0) slide 10).toOption == some (some (4,1/3))
#guard (track.firstSlideContact "gate" (gate 0) slide 12).toOption == some (some (4,1/3))
#guard (track.firstSlideContact "gate" (gate (1/2)) slide 10).toOption == some (some (2,1/5))
end AssetsExamples.Gate
```

{name Gamelib.Assembly.firstSlideContact}`Assembly.firstSlideContact` returns the earliest tick by which contact has occurred and a fraction of the full slide when the points were in range. With radius 1/2 the cart enters at 1/6. The returned fraction 1/5 confirms contact at the end of tick 2. Use {ref "assets-contact-ticks"}[sampled contact ticks] to check which tick boundaries were in range.

Initial contact belongs to tick zero. Each later tick excludes its starting boundary and includes its ending boundary. A zero-duration slide checks only the starting pose. {name Gamelib.Assembly.firstSlideContact_boundary}`firstSlideContact_boundary` proves the fraction belongs to the reported tick. {name Gamelib.Assembly.firstSlideContact_spec}`firstSlideContact_spec` rules out earlier contact. The search uses the {ref "assets-slide-contact"}[linear joint model] and reports negative limits before placement errors.

# Check anchor motion at a clip change
%%%
tag := "assets-blend-audit"
%%%

Rotate a bone by half a turn. Check the origin and a point two units from the origin. Set the displacement limit to two units.

Import `Gamelib.Presentation.BlendMachine`.

```lean
namespace AssetsExamples.AnchorJump
open Gamelib Gamelib.Animation

def turn : BlendMachine Bool Unit Nat where
  initial := false
  routes _ := [{target := true, accepts := fun _ => true}]
  pose s _ _ := if s then {rotation := {q := ⟨0,0,0,1⟩}} else {}

def grip : BlendMachine.Probe Nat := {bone := 0,point := ⟨0,0,0⟩,limit := 2}
def tip := {grip with point := ⟨2,0,0⟩}
#guard (turn.firstJump? turn.start () [grip] 0).isNone
#guard (turn.firstJump? turn.start () [grip,tip] 0).any fun j =>
  j.tick == 0 && j.after == ⟨-2,0,0⟩
#guard (turn.checkTransition turn.start () [tip] (fun _ b => b == 0)).toOption.any Option.isSome
end AssetsExamples.AnchorJump
```

{name Gamelib.Animation.BlendMachine.firstJump?}`BlendMachine.firstJump?` compares the poses before and after the trigger at tick zero. For a fade, set the last tick to the fade duration. The check compares each subsequent sample with the previous tick in the parent frame. It permits displacement equal to the limit. It cannot detect motion between samples.

Use {name Gamelib.Animation.BlendMachine.checkTransition}`checkTransition` to require a matching route. Supply the bone inventory for each state. The check rejects an empty probe list, a fade in progress or a missing bone. It includes the last tick of the fade.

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
