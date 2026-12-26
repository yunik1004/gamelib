import VersoManual
import Gamelib.Space.CameraShake
import Gamelib.Space.CameraShake.Offsets
import Gamelib.Space.Framing
import Gamelib.Space.Interpolation.Camera
import Gamelib.Space.Interpolation.Collisions
import Gamelib.Space.Interpolation.Timed
import Gamelib.Space.Occlusion
import Gamelib.Space.ShakeReview.Basic
import Gamelib.Space.ShakeTransition
import Gamelib.Space.Viewpoint
import Gamelib.Space.Zoom
import Gamelib.Time.TickGrid
import Gamelib.Time.TickGrid.Rate

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Movement and collision" =>
%%%
tag := "modeling-movement-and-collision"
%%%

# Follow a subject inside map bounds
%%%
tag := "modeling-follow-a-subject-inside-map-bounds"
%%%

A camera shows 40 by 30 world units. The map begins at (10, 20). Put the player at screen coordinate (20, 15) where possible. Near the map's right and bottom edges, the camera stops and the player moves toward the corner.

Import `Gamelib.Space.Framing`.

```lean
namespace ModelingExamples.FollowASubjectInsideMapBounds
open Gamelib

def rig : CameraRig := ⟨⟨10,20,100,60⟩,(40,30)⟩

#guard (rig.follow (72,54) (20,15)).toOption == some (52,39)
#guard (rig.follow (109,79) (20,15)).toOption == some (70,50)
#guard (rig.camera (70,50)).projection.apply (109,79) == some (39,29)
#guard (rig.camera (70,50)).projection.apply (110,79) == none
end ModelingExamples.FollowASubjectInsideMapBounds
```

The result is the top-left world coordinate of the viewport. Use integer coordinates at one fixed scale. `follow_spec` proves that the viewport stays in bounds and minimizes the sum of horizontal and vertical distances between the subject and the anchor. A zero dimension or a viewport larger than the map makes placement impossible. A point outside the map can still guide the camera. `project_iff` characterizes the points that have screen coordinates. The right and bottom edges are excluded.

# Check overlapping camera shake
%%%
tag := "modeling-check-overlapping-camera-shake"
%%%

A hit moves the world layer for 120 milliseconds. The HUD stays fixed. Each pair gives a hold time in milliseconds and a signed screen offset in pixels. The offset replaces the previous one at each boundary. Separate hits add together.

Import `Gamelib.Space.CameraShake.Offsets`.

```lean
namespace ModelingExamples.CheckOverlappingCameraShake
open Gamelib.CameraShake

def hit (start : Nat) :=
  play "main" start [(30,(2,0)),(30,(-1,1)),(30,(1,0)),(30,(-1,0))]

def enabledByDefault := false
#guard project "main" (hit 0) enabledByDefault true 0 (8,4) == (8,4)
#guard project "main" (hit 0) true true 0 (8,4) == (10,4)
#guard project "main" (hit 0) true false 0 (8,4) == (8,4)
#guard offset "main" (hit 0) 120 == (0,0)
#guard firstExcess? "main" (hit 0) 2 == none

def pair := hit 0 ++ hit 60
#guard firstExcess? "main" pair 2 == some 60
#guard offset "main" pair 60 == (3,0)

open Gamelib
def withinBudget (offsets : List Motion.Point) := decide (squared (mix offsets) ≤ 4)
#guard Capacity.firstFailureDuring? "main" pair withinBudget ⟨0,60,by decide⟩ == none
#guard Capacity.firstFailureDuring? "main" pair withinBudget ⟨65,80,by decide⟩ == some 65
#guard Capacity.firstFailureAfter? "main" pair withinBudget 90 == some 90
#guard Capacity.firstFailureAfter? "main" pair withinBudget 120 == none
end ModelingExamples.CheckOverlappingCameraShake
```

At 60 milliseconds the first hit contributes one pixel and the second contributes two. `offset_append` proves that combining two schedules adds their signed offsets at the same tick. Opposite offsets cancel before the radius check. `firstExcess?` checks the combined distance from the unshaken position with shake enabled. It leaves the offsets unchanged. `firstExcess_spec` proves that the reported tick is the earliest violation and that `none` covers all ticks. `peakTick` returns the earliest maximum, including tick zero for an idle camera.

For other rules on active bookings, pass a predicate to `Capacity.firstFailure?`. It checks from tick zero. A stop matters because one offset can cancel another until it expires.

Use `Capacity.firstFailureDuring?` to restrict the check to a half-open window. The window `[0,60)` excludes the first violation. The camera still exceeds its budget when `[65,80)` begins, so the answer is 65. Use `Capacity.firstFailureAfter?` to check from a cut onward, including the cut itself. At tick 90, the offsets add to `(-2,1)`, which exceeds the two-pixel radius. From tick 120 onward only the second hit remains within its budget. Both queries return absolute ticks. Import `Gamelib.Time.Capacity.Audit` to use them with other types of bookings.

# Keep subjects visible during shake
%%%
tag := "modeling-keep-subjects-visible-during-shake"
%%%

A one-pixel shift can hide a subject even when the shake stays within budget. At zoom `3/2`, the subject below spans horizontal pixels from 1 to `5/2`. Moving it one pixel right puts half a pixel behind the panel at x = 3.

Import `Gamelib.Space.CameraShake`.

```lean
namespace ModelingExamples.KeepSubjectsVisibleDuringShake
open Gamelib Gamelib.CameraRig Gamelib.CameraShake

def view : Shot := ⟨{value := 3/2},(1,0)⟩
def actor : Target String := ⟨"runner",⟨1,0,1,2⟩,⟨0,0,5,3⟩⟩
def panel : Rect := ⟨3,0,2,2⟩
def shake := play 0 5 [(4,(-1,0)),(3,(1,0))]

#guard firstExcess? 0 shake 1 == none
#guard firstIssue? 0 shake view [actor] [panel] == some 9
#guard !isClear view [actor] [panel] (offset 0 shake 9)
#guard issues view [actor] [panel] (offset 0 shake 9) == [.covered actor panel]
#guard firstIssue? 0 shake view [actor] [{panel with x := 4}] == none

def opening := play 0 0 [(4,(-1,0))]
def badge : Rect := ⟨2,0,1,2⟩

#guard firstIssue? 0 opening view [actor] [badge] == some 4
#guard firstSettingIssue? 0 opening view [actor] [badge] == some 0
#guard firstSettingIssue? 0 opening view [actor] [panel] == none

example (deadline : Nat) :
    (firstIssue? 0 shake view [actor] [panel]).any (· ≤ deadline) ↔
      ∃ t ≤ deadline, ¬Clear view [actor] [panel] (offset 0 shake t) :=
  (firstIssue_first 0 shake view [actor] [panel]).by_deadline deadline
end ModelingExamples.KeepSubjectsVisibleDuringShake
```

Use `Shot.check` first to validate the base shot, map bounds and assigned windows. `firstIssue?` holds the shot and subjects still while the enabled shake moves their projected boxes. It keeps the windows and HUD panels fixed. Use the full screen as a subject's window to detect clipping at the screen edges.

The opening shake moves the runner left, clear of the badge until tick 4. A player who disables shake sees the badge cover the runner at tick 0. Use {name}`Gamelib.CameraShake.firstSettingIssue?` to find the earliest tick when any sequence of on/off settings can cause a visibility failure. {name}`Gamelib.CameraShake.firstSettingIssue_first` proves that all earlier ticks are clear under every such schedule. Moving the panel to x = 3 gives `none`. By {name}`Gamelib.CameraShake.firstSettingIssue_none_iff`, the runner stays clear at every tick for both initial settings and every finite sequence of changes.

For a single displacement, import `Gamelib.Space.CameraShake.Visibility`. `isClear` stops at the first violation. `isClear_eq` proves that the check succeeds exactly when `issues` returns an empty list.

`firstIssue_spec` proves that every earlier tick is clear, or every tick if the result is `none`. At the reported displacement, `issues` lists each subject's window violation followed by every overlapping panel in input order. Empty subjects fail the window check. Touching a panel edge is safe. The check uses exact edges before pixel rounding.

# Keep several subjects inside screen windows
%%%
tag := "modeling-keep-several-subjects-inside-screen-windows"
%%%

Reserve space around the edges for the HUD. The player and the exit must fit entirely inside the remaining window. Pass the previous camera origin to minimize movement. While the current view meets all constraints, the camera stays still.

Import `Gamelib.Space.Framing`.

```lean
namespace ModelingExamples.KeepSeveralSubjectsInsideScreenWindows
open Gamelib CameraRig

def rig : CameraRig := ⟨⟨10,20,100,60⟩,(40,30)⟩
def safe : Rect := ⟨5,4,30,22⟩
def player : Target String := ⟨"player",⟨41,32,4,4⟩,safe⟩
def exitZone : Target String := ⟨"exit",⟨68,51,3,3⟩,safe⟩

#guard (rig.frame [player] (22,23)).toOption == some (22,23)
#guard (rig.frame [player,exitZone] (22,23)).toOption == some (36,28)
private def checkResult1 : Bool :=
  match rig.frame [player,{exitZone with world.x := 69}] (22,23) with
    | .error ⟨.horizontal,.target a,.target b⟩ => a.id == "exit" && b.id == "player"
    | _ => false
#guard checkResult1
end ModelingExamples.KeepSeveralSubjectsInsideScreenWindows
```

Moving the exit one unit right requires an origin of at least 37 on the horizontal axis. Keeping the player inside the window requires an origin of at most 36. The error identifies the axis and two incompatible constraints. A constraint can conflict with itself. `.bounds` represents the map limit. Each subject can use its own screen window, including the full `rig.screen`. Both the subject and its window need positive dimensions, and each window must fit on screen.

`CameraRig.frame_spec` proves that the chosen origin is the unique nearest feasible one by Manhattan distance, or that no feasible origin exists. `CameraRig.Fits.project` proves that every point of a required subject projects inside its window. These checks cover geometry at a fixed scale. Use `frameClear` for screen overlays.

# Keep subjects clear of the HUD
%%%
tag := "modeling-keep-subjects-clear-of-the-hud"
%%%

A map panel covers columns 2 and 3 of a five-column screen. The marker at world point (4, 4) would land in column 2 at the preferred origin. Moving the camera one unit right puts the marker in column 1.

Import `Gamelib.Space.Occlusion`.

```lean
namespace ModelingExamples.KeepSubjectsClearOfTheHud
open Gamelib

def rig : CameraRig := ⟨⟨0,0,9,9⟩,(5,5)⟩
def marker : CameraRig.Target String := ⟨"exit",⟨4,4,1,1⟩,rig.screen⟩
def panel : Rect := ⟨2,0,2,5⟩

#guard (rig.frameClear [marker] [panel] (2,2)).toOption == some (some (3,2))
#guard (rig.camera (3,2)).projection.apply (4,4) == some (1,2)
#guard (rig.frameClear [marker] [rig.screen] (2,2)).toOption == some none
end ModelingExamples.KeepSubjectsClearOfTheHud
```

Give `frameClear` the required subjects, opaque screen rectangles and preferred camera origin. A rectangle with zero width or height covers nothing. Overlays may extend beyond the screen. Touching an edge leaves the subject visible.

:::table +header
*
  * Result
  * Meaning
*
  * `.error conflict`
  * The map and subject windows already conflict before the HUD is applied.
*
  * `.ok none`
  * The subjects fit together, but the HUD covers part of at least one subject at every feasible origin.
*
  * `.ok (some p)`
  * The camera can use origin `p`. No unobscured placement has a smaller Manhattan distance to the preferred origin.
:::

`blockedOrigins` computes the rectangle of camera positions where one subject overlaps one panel. If the ordinary framing result is blocked, the search tests combinations of its coordinates and positions just outside these rectangles. Candidate count depends on subject and overlay counts, independently of map area. Several placements can tie for the minimum.

`frameClear_spec` proves the three outcomes. `Unobscured.project` proves that every point of each subject projects inside its assigned window and outside all overlays. The model treats each listed overlay as opaque. It does not test depth or transparency in the world.

# Hide the fewest HUD panels
%%%
tag := "modeling-repair-camera-overlays"
%%%

The inventory and map cover opposite halves of a four-column screen. A notification overlaps the map. At the preferred origin, both the map and the notification cover the exit. Moving the camera two columns right puts the exit under the inventory alone.

Import `Gamelib.Space.Occlusion`.

```lean
namespace ModelingExamples.RepairCameraOverlays
open Gamelib

def rig : CameraRig := ⟨⟨0,0,6,3⟩,(4,3)⟩
def exit : CameraRig.Target String := ⟨"exit",⟨3,1,1,1⟩,rig.screen⟩
def inventory : Rect := ⟨0,0,2,3⟩
def mapPanel : Rect := ⟨2,0,2,3⟩
def notice : Rect := ⟨2,1,2,1⟩
def hud := [inventory,mapPanel,notice]

#guard (rig.frameClear [exit] hud (0,0)).toOption == some none
#guard CameraRig.blockedOverlays [exit] hud (0,0) == [1,2]
#guard (rig.frameRepair [exit] hud (0,0)).toOption == some ((2,0),[0])
#guard rig.checkClear [exit] [mapPanel,notice] (2,0)
end ModelingExamples.RepairCameraOverlays
```

Use the returned zero-based indices to hide panels in the original HUD list. A panel counts once even if it covers several subjects. Repeated entries count separately. If the subjects cannot fit their windows even with the HUD hidden, `frameRepair` returns the framing conflict.

`CameraRig.frameRepair_spec` proves that no feasible origin requires fewer hidden panels. Among origins with the same count, the camera moves the shortest Manhattan distance from the preferred origin.

# Choose a zoom level
%%%
tag := "modeling-choose-a-zoom-level"
%%%

Two markers span eight world units. A six-pixel screen can show both at half scale. At quarter scale the viewport would extend past the map.

Import `Gamelib.Space.Zoom`.

```lean
namespace ModelingExamples.ChooseAZoomLevel
open Gamelib Gamelib.CameraRig

def rig : CameraRig := ⟨⟨0,0,20,10⟩,(6,4)⟩
def markers : List (Target Nat) :=
  [⟨0,⟨2,1,1,1⟩,rig.screen⟩,⟨1,⟨9,1,1,1⟩,rig.screen⟩]
def levels : List Zoom := [{value := 1}, {value := 1/4}, {value := 1/2}]
def shot := rig.autoZoom markers [] (0,0) 1 levels

#guard (shot.map fun s => s.zoom.value) == some (1/2)
#guard (shot.bind fun s => (s.camera rig).projection.apply (9,1)) == some (4,0)
end ModelingExamples.ChooseAZoomLevel
```

Give `autoZoom` a preferred world origin, a desired number of pixels per world unit and a list of positive scales. It tries levels in order of absolute distance from the desired scale. Ties follow list order. At the first feasible scale it minimizes Manhattan distance to the preferred origin. An empty list returns `none`.

Keep map bounds and subjects in world units. Specify screen size, windows and overlays in pixels. At a reduced scale of a/b, `Shot.origin` counts steps of 1/a world units or 1/b pixels. Use `Shot.worldOrigin` for exact world coordinates. The solver checks entire rectangles before `Shot.camera` rounds projected points down to pixels.

`autoZoom_spec` proves optimal scale distance and placement on this grid. Failure rules out every listed level on its grid. `Shot.Valid.project` proves that each required world point lands inside its window and outside the HUD.

# Track a subject across zoom changes
%%%
tag := "modeling-track-a-subject-across-zoom-changes"
%%%

Pass the previous shot to `trackZoom` to keep its fractional world origin. Here a panel forces the camera to x = 2/3. When the panel closes, the camera stays put. At unit scale the nearest legal origin is x = 1.

Import `Gamelib.Space.Zoom`.

```lean
namespace ModelingExamples.TrackASubjectAcrossZoomChanges
open Gamelib Gamelib.CameraRig

def rig : CameraRig := ⟨⟨0,0,6,6⟩,(3,3)⟩
def marker : Target Nat := ⟨0,⟨1,0,1,1⟩,rig.screen⟩
def panel : Rect := ⟨2,0,1,3⟩
def levels : List Zoom := [{value := 3/2}, {value := 1}]
def first := rig.autoZoom [marker] [panel] (0,0) (3/2) levels
def second := first.bind fun s => rig.trackZoom [marker] [] s (3/2) levels
def third := second.bind fun s => rig.trackZoom [marker] [] s 1 levels

#guard first.map Shot.worldOrigin == some (2/3,0)
#guard second == first
#guard third.map Shot.worldOrigin == some (1,0)
end ModelingExamples.TrackASubjectAcrossZoomChanges
```

`trackZoom` uses the same scale priorities as `autoZoom`. It minimizes the movement of the top-left corner at the selected scale. The solver checks up to four grid points around the old origin as starting positions for `frameClear`. A blocked starting position can lead to a distant solution.

`trackZoom_spec` proves the scale and movement guarantees for one transition. `Zoom.track_still` proves that a valid origin stays fixed when tracking at the same scale. To limit zoom changes, pass only the levels allowed for the current frame.

# Limit camera movement per frame
%%%
tag := "modeling-limit-camera-movement-per-frame"
%%%

Use `trackWithin` to cap the Manhattan distance between consecutive camera origins. For a speed in world units per second, multiply by the elapsed seconds to get the limit. Here the old origin is x = 2/3. At unit scale the closest origin is x = 1. At double scale the camera can move to x = 1/2.

Import `Gamelib.Space.Zoom`.

```lean
namespace ModelingExamples.LimitCameraMovementPerFrame
open Gamelib Gamelib.CameraRig

def rig : CameraRig := ⟨⟨0,0,6,6⟩,(3,3)⟩
def marker : Target Nat := ⟨0,⟨1,0,1,1⟩,rig.screen⟩
def old : Shot := ⟨{value := 3/2},(2,0)⟩
def levels : List Zoom := [{value := 1}, {value := 2}]
def move (limit : Rat) := rig.trackWithin [marker] [] old 1 limit levels

#guard move (1/3) == .placed ⟨{value := 1},(1,0)⟩
#guard move (1/6) == .placed ⟨{value := 2},(1,0)⟩
#guard move 0 == .overLimit ⟨{value := 2},(1,0)⟩
#guard rig.trackWithin [marker] [rig.screen] old 1 10 levels == .noFit
end ModelingExamples.LimitCameraMovementPerFrame
```

:::table +header
*
  * Result
  * Guarantee from `trackWithin_spec`
*
  * `.placed s`
  * The shot meets the inclusive limit and has the closest feasible scale to the request. It minimizes movement at that scale.
*
  * `.overLimit s`
  * Every valid shot exceeds the limit. Use `old.panDistance s` to read the minimum required distance across all listed scales.
*
  * `.noFit`
  * No listed scale can frame all subjects clear of the HUD, even with unlimited movement.
:::

Only `.placed` authorizes a move. A negative limit excludes even stationary shots. Equal scale distances favor the first eligible entry. Use `panOptions` to inspect the minimum movement at each feasible scale. `Shot.panDistance_world` relates the distance to the exact fractional world coordinates. Use `Shot.obstructions` below to check visibility between endpoints.

# Find HUD crossings between shots
%%%
tag := "modeling-find-hud-crossings-between-shots"
%%%

Both endpoint shots keep the marker clear of the panel. As the camera pans right, the marker moves left across the panel. Zooming in during the pan extends the overlap.

Import `Gamelib.Space.Interpolation.Camera`.

```lean
namespace ModelingExamples.FindHudCrossingsBetweenShots
open Gamelib Gamelib.CameraRig

def rig : CameraRig := ⟨⟨0,0,20,10⟩,(10,6)⟩
def marker : Target Nat := ⟨7,⟨8,1,1,1⟩,rig.screen⟩
def panel : Rect := ⟨4,0,1,6⟩
def first : Shot := ⟨{value := 1},(0,0)⟩
def last : Shot := ⟨{value := 1},(8,0)⟩
def zoomed : Shot := ⟨{value := 2},(16,0)⟩

def spans (stop : Shot) :=
  (first.obstructions stop [marker] [panel]).map fun o =>
    (o.target.id,o.span.enter,o.span.leave)

#guard first.check rig [marker] [panel]
#guard last.check rig [marker] [panel]
#guard !rig.checkTransition first last [marker] [panel]
#guard spans last == [(7,3/8,5/8)]
#guard spans zoomed == [(7,3/8,5/7)]
end ModelingExamples.FindHudCrossingsBetweenShots
```

Use `Shot.check` to test a single authored shot. `checkTransition_iff` proves that `rig.checkTransition` requires two valid endpoints and HUD clearance throughout the open interval.

The compiled transition check stops at the first obstruction. For details, call `Shot.obstructions` with the same subjects and overlays. It reports every pair with positive overlap area in subject order, then overlay order. Each interval excludes its boundaries. Multiply the fractions by the transition duration to get elapsed times. Use `span.witness` to inspect a point inside the overlap.

`Shot.obstructions_empty_iff` proves that an empty report rules out overlap at every rational time strictly between 0 and 1. The solver intersects linear inequalities for the projected rectangle edges before rounding to screen pixels. It assumes fixed world subjects, fixed panels and linear motion of each projected edge. Interpolating world origin and zoom independently can produce curved screen paths outside this model.

For moving or resizing panels, import `Gamelib.Space.Interpolation.Geometry` and give `Tween.overlap` two pairs of screen rectangles. `Tween.overlap_iff` connects the returned interval to the rectangles at any rational time. Use `Tween.overlap_none_iff` to prove that a result of `none` rules out positive overlap area throughout the open interval. Edge contact and empty rectangles have zero overlap area.

# Align a flash and a chime with a video frame
%%%
tag := "modeling-tick-grid"
%%%

At `30000/1001` frames per second, frame 30 starts at `1001/1000` seconds when the first frame is frame 0. A chime at one second would play a millisecond early. Require an exact frame boundary for both cues.

Import `Gamelib.Time.TickGrid`.

```lean
namespace ModelingExamples.VideoCues
open Gamelib

def video : TickGrid := { origin := 0, rate := 30000/1001 }
def at30 : Rat := 1001/1000
def cues : Timeline Rat String := [⟨0, "fade"⟩, ⟨at30, "flash"⟩, ⟨at30, "chime"⟩]

#guard video.timeAt 30 == at30
#guard video.tick? at30 == some 30
#guard (video.tick? 1).isNone
#guard (video.tick? (video.origin - 1001/30000)).isNone
#guard video.frame? at30 cues == some (30, [⟨0, "fade"⟩, ⟨30, "flash"⟩, ⟨30, "chime"⟩])
#guard video.ticks? cues.reverse == some [⟨30, "chime"⟩, ⟨30, "flash"⟩, ⟨0, "fade"⟩]
#guard (video.frame? at30 cues.reverse).isNone
#guard (video.frame? (video.timeAt 29) cues).isNone
#guard (video.frame? 2 cues).isNone
#guard (video.frame? at30 [⟨1, "chime"⟩]).isNone

end ModelingExamples.VideoCues
```

Use `ticks?` to convert timestamps in input order, even for an unsorted list. Use `frame?` to check a playback interval. The stop time and every cue must fall on ticks. Cues must run in chronological order from the origin through the stop, including both endpoints. Ties keep their input order. See {name Gamelib.TickGrid.frame?_eq_some_iff}`frame?_eq_some_iff` for the exact conditions and how to recover the original times.

# Choose a common clock for video and audio
%%%
tag := "modeling-common-clock"
%%%

Play video at `30000/1001` frames per second and audio at 48000 samples per second. Include the first frame boundary as the stop time and place a click one audio sample after the start. With the origin at zero, the smallest positive integer rate that represents both times is 240000 ticks per second. Each sample takes 5 ticks and each frame takes 8008.

Import `Gamelib.Time.TickGrid.Rate`.

```lean
namespace ModelingExamples.CommonClock
open Gamelib

def stop : Rat := 1001/30000
def cues : Timeline Rat String := [⟨0, "flash"⟩, ⟨1/48000, "click"⟩]
def times := stop :: cues.map Timed.atTime
def clock := TickGrid.fit? 0 times

#guard TickGrid.minimumRate? 0 (cues.map Timed.atTime) == some 48000
#guard ((TickGrid.fit? 0 (cues.map Timed.atTime)).bind (·.tick? stop)).isNone
#guard TickGrid.minimumRate? 0 times == some 240000
#guard (TickGrid.minimumRateWithin? 0 times 239999).isNone
#guard TickGrid.minimumRateWithin? 0 times 240000 == some 240000
#guard (clock.bind (·.frame? stop cues)) == some (8008, [⟨0, "flash"⟩, ⟨5, "click"⟩])
#guard (clock.bind (·.frame? stop cues.reverse)).isNone
#guard TickGrid.minimumRate? 0 [] == some 1
#guard (TickGrid.minimumRate? 1 times).isNone

end ModelingExamples.CommonClock
```

Include every time you need to represent. Choosing a rate from the cues alone would leave the frame boundary between ticks. A timestamp before the origin rules out every positive rate.

Use `minimumRateWithin?` when the clock has a maximum rate. The limit is inclusive, so 240000 works and 239999 fails. The search stops as soon as the required rate exceeds the limit. By {name Gamelib.TickGrid.minimumRate?_dvd_iff}`minimumRate?_dvd_iff`, the compatible positive integer rates are exactly the multiples of the minimum.

`fit?` accepts the stop time first because input order does not affect the rate. After fitting the stop and all cues, `frame?` succeeds exactly when the cues appear in chronological order and none falls after the stop. See {name Gamelib.TickGrid.frame?_of_fit?_iff}`frame?_of_fit?_iff`.

# Compare transitions on different clocks
%%%
tag := "modeling-compare-transitions-on-different-clocks"
%%%

A unit square moves from x = 0 to x = 4 over ticks 0 to 4. Another moves from x = 8 to x = 0 over ticks 1 to 3. At each integer tick the squares are clear. Between ticks 2 and 3 they cross.

Import `Gamelib.Space.Interpolation.Timed`.

```lean
namespace ModelingExamples.CompareTransitionsOnDifferentClocks
open Gamelib Gamelib.CameraRig

def slide (x y : Nat) : Tween :=
  ⟨.ofRect ⟨x,0,1,1⟩,.ofRect ⟨y,0,1,1⟩⟩

def hit := (slide 0 4).overlapAt (Window.mk 0 4) (slide 8 0) (Window.mk 1 3)
#guard hit.map (fun c => (c.enter,c.leave,c.witness)) == some (11/5,13/5,12/5)
#guard ((slide 0 4).sampleAt (Window.mk 0 4) (12/5)).left == 12/5
end ModelingExamples.CompareTransitionsOnDifferentClocks
```

`Tween.overlapAt` keeps each transition on its own clock. It returns absolute times in ticks. Both windows exclude their start and stop for this query. Check endpoint frames separately if they matter. `Tween.sampleAt` extrapolates outside its window.

`Tween.overlapAt_iff` characterizes positive intersection area at each rational time inside both transitions. `Tween.overlapAt_none_iff` rules out every such crossing when the result is `none`. `Gamelib.Space.Interpolation.Timed` imports `Gamelib.Time.Schedule.Window` for `Window`.

# Check a screen animation schedule
%%%
tag := "modeling-check-a-screen-animation-schedule"
%%%

Give each segment a `Booking` with an owner label, a `Tween` and a display window. The example switches from one panel to another at tick 2. A badge appears at that tick and overlaps only the incoming panel.

Import `Gamelib.Space.Interpolation.Collisions`.

```lean
namespace ModelingExamples.CheckAScreenAnimationSchedule
open Gamelib Gamelib.CameraRig

def outgoing : Booking String Tween :=
  ⟨"outgoing", .fixed ⟨2,0,1,1⟩, Window.mk 0 2⟩
def incoming : Booking String Tween :=
  ⟨"incoming", ⟨.ofRect ⟨2,0,1,1⟩, .ofRect ⟨4,0,1,1⟩⟩, Window.mk 2 4⟩
def badge : Booking String Tween :=
  ⟨"badge", .fixed ⟨2,0,1,1⟩, Window.mk 2 3⟩

#guard (Tween.collisionTime? outgoing badge).isNone
#guard (Tween.firstCollision? [outgoing,incoming,badge]).map (·.time) == some 2
#guard (Tween.collisions [outgoing,incoming,badge]).map
  (fun c => (c.first.owner,c.second.owner,c.time)) == [("incoming","badge",2)]
end ModelingExamples.CheckAScreenAnimationSchedule
```

Each segment includes its start and excludes its stop. `Tween.collisionTime?` returns the start of the shared window if the rectangles already overlap there. Otherwise it returns the midpoint of the open overlap interval, or `none` if the rectangles never share positive area. The midpoint gives a time to inspect. An open interval has no earliest time.

`Tween.collisions` reports each colliding pair once in input order. Repeated labels and duplicate entries count as separate occurrences. The first report can describe a later time than the second.

Use `Tween.firstCollision?` when one example is enough. It stops at the first colliding pair in input order. `firstCollision?_eq` proves that the result matches the head of the full report. `firstCollision?_sound` and `firstCollision?_none_iff` cover the two possible results.

Both functions check whether start times are in nondecreasing order. If they are, each scan skips all remaining candidates for a segment once it reaches a start time at or after that segment’s end. For `n` sorted entries with `k` pairs of overlapping display windows, the compiled functions use `O(n + k)` window comparisons. Unsorted schedules and schedules with many simultaneous entries can require quadratic work. The full report also needs space for every collision.

`Tween.collision_sound` proves that the two segments overlap at the reported time. `Tween.collisions_empty_iff` proves that the report is empty exactly when no pair overlaps at any rational time while both segments are active.

# Find HUD crossings during shake
%%%
tag := "modeling-find-hud-crossings-during-shake"
%%%

The camera pans eight pixels from tick 10 to tick 12. A one-pixel vertical shake moves the runner into the panel's row until tick 11. At tick 10 the runner is still to the right of the panel. At tick 11 the shake has ended. Sampling only at whole ticks misses the overlap.

Import `Gamelib.Space.ShakeTransition`.

```lean
namespace ModelingExamples.FindHudCrossingsDuringShake
open Gamelib Gamelib.CameraRig Gamelib.CameraShake

def pan : Window := ⟨10,12,by decide⟩
def startShot : Shot := ⟨{value := 1},(0,0)⟩
def endShot : Shot := ⟨{value := 1},(8,0)⟩
def runner : Target String := ⟨"runner",⟨8,1,1,1⟩,⟨0,0,10,5⟩⟩
def panel : Rect := ⟨4,2,1,1⟩
def shake := play 0 10 [(1,(0,1))]
def hits := crossings 0 shake pan startShot endShot [runner] [panel]

#guard (startShot.obstructions endShot [runner] [panel]).isEmpty
#guard hits.map Crossing.lower == [43/4]
#guard hits.map Crossing.upper == [11]
#guard hits.map Crossing.witness == [87/8]
end ModelingExamples.FindHudCrossingsDuringShake
```

`crossings` interpolates projected screen edges linearly as the camera pans or zooms. It applies the active offset after projection. `Window.partition` splits the timeline at shake starts and stops. Each report covers one hold, subject and panel, in that order. The list can contain adjacent reports for the same pair.

`Crossing.During` includes the start of a hold if the boxes already overlap. It excludes edge contact, the end of the hold and both transition endpoints. `witness` gives an absolute time inside the overlap. `crossings_iff` covers every rational time, including changes in offset. Check the two endpoint shots separately with `issues` and the offsets at those ticks. Use `checkBounds` below to check subject windows and map coverage.

# Check map and subject edges during shake
%%%
tag := "modeling-check-map-and-subject-edges-during-shake"
%%%

A camera pans across an 18-pixel map. At tick 10 a shift of two pixels to the right exposes the left edge of the map. It also pushes the runner past the right edge of the screen. The runner returns to the screen before the camera covers the gap on the left.

Import `Gamelib.Space.ShakeTransition`.

```lean
namespace ModelingExamples.CheckMapAndSubjectEdgesDuringShake
open Gamelib Gamelib.CameraRig Gamelib.CameraShake

def rig : CameraRig := ⟨⟨0,0,18,5⟩,(10,5)⟩
def runner : Target Nat := ⟨1,⟨8,1,1,1⟩,rig.screen⟩
def limits : List (Limit Nat) := [.map rig,.subject runner]
def pan : Window := ⟨10,12,by decide⟩
def a : Shot := ⟨{value := 1},(0,0)⟩
def b : Shot := ⟨{value := 1},(8,0)⟩
def shake := play 0 10 [(1,(2,0))]

#guard checkBounds 0 [] pan a b limits
#guard !checkBounds 0 shake pan a b limits
#guard (breaches 0 shake pan a b limits).map (fun x => (x.side,x.witness)) ==
  [(.left,41/4),(.right,81/8)]
#guard gapAt 0 shake pan a b (.subject runner) .right (81/8) == 1/2
end ModelingExamples.CheckMapAndSubjectEdgesDuringShake
```

Use `.map` to require the projected map to cover the screen. Use `.subject` for each subject that must stay inside its assigned window. Validate the base shots and window dimensions with `Shot.check` first. A positive `gapAt` measures the excess in screen pixels. Zero means the edges touch.

`checkBounds_iff` covers every rational time including both endpoints. `breaches` reports the open transition in hold, limit and side order. Each `witness` lies inside a violation. Its value need not be the first or worst instant. If a new shake starts exactly at the final tick, `checkBounds` can fail with no interior breach. Use `gapAt` at the final tick to inspect that offset.

# Review a camera move with shake on and off
%%%
tag := "modeling-review-a-camera-move-with-shake-on-and-off"
%%%

Use `CameraShake.review` when players can disable shake. This pan carries a runner across a fixed panel. A one-pixel shift moves the runner below the panel for the entire pan. Turning shake off reveals the obstruction.

Import `Gamelib.Space.ShakeReview.Basic`.

```lean
namespace ModelingExamples.ReviewACameraMoveWithShakeOnAndOff
open Gamelib Gamelib.CameraRig Gamelib.CameraShake

def rig : CameraRig := ⟨⟨0,0,18,9⟩,(10,5)⟩
def runner : Target Nat := ⟨1,⟨8,3,1,1⟩,rig.screen⟩
def pan : Window := ⟨10,12,by decide⟩
def a : Shot := ⟨{value := 1},(0,2)⟩
def b : Shot := ⟨{value := 1},(8,2)⟩
def shake := play 0 10 [(2,(0,1))]
def inspectPanel (y : Nat) :=
  review 0 shake pan a b rig [runner] [⟨4,y,1,1⟩] {pan := some 8}

#guard checkMove 0 shake pan a b rig [runner] [⟨4,3,1,1⟩] {pan := some 8}
#guard !checkMove 0 shake pan a b rig [runner] [⟨4,2,1,1⟩] {pan := some 8}
#guard !(inspectPanel 1).passed
#guard (inspectPanel 1).baseObstructions.length == 1
#guard (inspectPanel 1).crossings.isEmpty
#guard (inspectPanel 2).crossings.map Crossing.witness == [11]
#guard (inspectPanel 3).passed
end ModelingExamples.ReviewACameraMoveWithShakeOnAndOff
```

:::table +header
*
  * Report field
  * What to inspect
*
  * `panOK`, `zoomOK`
  * Movement between base shots and change in scale against the supplied limits
*
  * `start`, `finish`
  * Base shot validity, shifted subject issues and edge excesses in pixels at each endpoint
*
  * `baseObstructions`
  * Panel overlaps with shake off, in normalized transition time
*
  * `crossings`, `breaches`
  * Panel overlaps and edge violations with shake on, in absolute ticks between endpoints
:::

Use `checkMove` for a yes or no answer. It checks the base move and both endpoints before scanning the interior holds. It stops at the first failure. `checkMove_eq` proves that the answer matches the full report’s `passed` field.

Use `review` to locate every violation. The compiled search looks up the combined displacement once per hold and shares it between panel and edge checks. It checks the final tick separately because a new hold can start there.

`review_iff` proves that `passed` is equivalent to `SafeMove`. It checks the base camera leg and the shifted projections throughout the move, including a new offset at the final tick. The two settings stay fixed for the duration of each check. Use `firstExcess?` separately for a limit on shake amplitude.

# Check what a 3D camera shows
%%%
tag := "modeling-viewpoint"
%%%

Two people talk at a table. The picture must show both faces, and a cut must not change their sides.

Import `Gamelib.Space.Viewpoint`.

```lean
namespace ModelingExamples.TableTalk
open Gamelib Blockout Viewpoint

def ida : Vec := ⟨0,0,1.2⟩
def tom : Vec := ⟨2,0,1.2⟩
def room : Blockout := {solids := #[
  .box "pillar" ⟨-0.5,-2,1.5⟩ ⟨0.4,0.4,3⟩,.box "floor" ⟨1,0,-0.1⟩ ⟨12,12,0.2⟩]}
def scene : Array Scene := Scene.blocks room

def pair : Viewpoint := {at_ := ⟨1,-3.5,1.5⟩, aim := ⟨1,0,1.1⟩, tall := 40}
/-- Each face fills at least a fifteenth of the height of the picture. -/
def faces : List Subject := [⟨"Ida",ida,0.3,1/15⟩,⟨"Tom",tom,0.3,1/15⟩]
#guard (pair.faults scene faces).isEmpty
-- From the left side the pillar hides Ida.
#guard ({pair with at_ := ⟨-1,-4,1.5⟩} : Viewpoint).faults scene faces == [.hidden "Ida"]

-- A camera on the other side of the table changes the sides of the two.
def far : Viewpoint := {pair with at_ := ⟨1,3.5,1.5⟩}
#guard pair.crosses far ida tom
#guard !pair.crosses {pair with at_ := ⟨2.5,-2,1.5⟩} ida tom

/-- A camera behind a runner who turns by 90 degrees at once. -/
def path : List (Float × Vec × Float) :=
  (List.range 20).map fun k => (k.toFloat/10,{},if k < 5 then 0 else 90)
def chase : Chase := {back := 4, up := 2}
#guard 500 < swing (chase.along path)
#guard swing ({chase with lag := 0.6}.along path) < 150
end ModelingExamples.TableTalk
```

1. Compute the solids once with {name Gamelib.Blockout.Scene.blocks}`Scene.blocks`. {name Gamelib.Viewpoint.faults}`Viewpoint.faults` then names each subject that is outside, hidden or too small.
2. Test each cut with {name Gamelib.Viewpoint.crosses}`Viewpoint.crosses` and {name Gamelib.Viewpoint.jumps}`Viewpoint.jumps`.
3. Follow a target with {name Gamelib.Viewpoint.Chase.along}`Chase.along`. {name Gamelib.Viewpoint.swing}`Viewpoint.swing` gives the fastest turn, and {name Gamelib.Viewpoint.warning}`Viewpoint.warning` gives the time in which a point stays in sight.
4. Use {name Gamelib.Viewpoint.arcOf}`Viewpoint.arcOf` for the visual angle on a real screen. It also works for a part of a split screen.

A subject is one point. The checks look only at the moments that you give. A person must judge whether a movement is comfortable.
