import VersoManual
import Gamelib.Interaction.Access.Exposure
import Gamelib.Interaction.Access.LargestExposure
import Gamelib.Space.Clearance.LargestSpace
import Gamelib.Space.Clearance.Region
import Gamelib.Space.Rect

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Input regions and hit testing" =>

# Map a pointer between viewports
%%%
tag := "modeling-map-pointer"
%%%

A player clicks a scaled preview. Remove the surrounding margins from the
source rectangle before you map the click to the game screen.

Import `Gamelib.Space.Rect`.

```lean
namespace ModelingExamples.MapPointer
open Gamelib

def preview : Rect := ⟨20,10,1920,1080⟩
def screen : Rect := ⟨0,0,3840,2160⟩
#guard preview.mapPoint? screen (980,550) == some (1920,1080)
#guard preview.mapPoint? screen (1940,550) == none
#guard screen.mapPoint? preview (1,1) == some (20,10)
#guard screen.mapPoint? preview (3839,2159) == some (1939,1089)
end ModelingExamples.MapPointer
```

{name Gamelib.Rect.mapPoint?}`Rect.mapPoint?` uses the top left corner
of the source pixel. It scales each axis separately and rounds down before
adding the target offset. An empty rectangle or a point outside the source
gives `none`. {name Gamelib.Rect.mapPoint?_contains}`Rect.mapPoint?_contains`
proves that the result lies inside the target. When you reduce the image,
several pixels can map to the same point.

# Find an exposed input area
%%%
tag := "modeling-find-an-exposed-input-area"
%%%

Import `Gamelib.Interaction.Access.Exposure`.

```lean
namespace ModelingExamples.FindAnExposedInputArea
open Gamelib

def overlay : Panel Nat Bool Unit Unit := ⟨⟨0,0,100,100⟩,[
  {id := 0, frame := ⟨0,0,100,100⟩, handle := fun _ _ => some ()},
  {id := 1, frame := ⟨24,0,52,100⟩, visible := id,
    enabled := fun _ => false, handle := fun _ _ => none}]⟩

#guard overlay.smallTargets true (40,40) == []
#guard overlay.pointerGaps true (40,40) == some [0]
#guard overlay.pointerGaps true (24,100) == some []
#guard overlay.pointerGaps false (40,40) == some []
#guard overlay.pointerGaps true (0,40) == none
#guard (overlay.exposed true 0 (40,40)).isNone
#guard (overlay.exposed true 0 (24,100)).isSome

def sizes := [(24,100),(25,1),(0,1)]
#guard (overlay.prepareExposure true 0).map (fun find => sizes.map find) ==
  some [some ⟨0,0,24,100⟩,none,none]

example (size : Point2) :
    (overlay.prepareExposure true 0).bind (· size) = overlay.exposed true 0 size :=
  overlay.prepareExposure_eq true 0 size
end ModelingExamples.FindAnExposedInputArea
```

The disabled overlay leaves two strips 24 pixels wide. Button 0 passes the frame-size check but has no contiguous 40 by 40 target. Hiding the overlay restores the full button.

For several sizes on one widget, call `prepareExposure` once. The outer option reports whether the panel is valid and the widget is visible and enabled. Each inner option answers a size query. A fully covered widget can still appear in focus order, so preparation succeeds even when every query fails.

`Panel.pointerGaps` lists focus candidates that lack a pointer target of the requested size, in focus order. Use `(1,1)` to find completely covered controls. A valid panel needs unique IDs and positive frames inside the viewport, including hidden widgets. An invalid panel or a zero dimension gives `none`. A valid check with no gaps gives `some []`.

For several widgets, call `prepareExposures` once per screen state. In this toolbar, a disabled cover leaves only one column of the back button exposed. The play button keeps its full frame.

Import `Gamelib.Interaction.Access.LargestExposure`.

```lean
namespace ModelingExamples.CheckToolbar
open Gamelib

def bar : Panel String Unit Unit Unit := ⟨⟨0,0,8,4⟩,[
  {id := "back", frame := ⟨0,0,4,4⟩, handle := fun _ _ => some ()},
  {id := "play", frame := ⟨4,0,4,4⟩, handle := fun _ _ => some ()},
  {id := "cover", frame := ⟨1,0,3,4⟩, enabled := fun _ => false, handle := fun _ _ => none}]⟩

def screen := bar.prepareExposures ()
#guard screen.bind (·.pointerGaps (1,4)) == some []
#guard screen.bind (·.pointerGaps (2,2)) == some ["back"]
#guard screen.map (·.exposed (2,2)) == some [("back",none),("play",some ⟨4,0,2,2⟩)]
#guard screen.map (·.largestExposed (1,1)) ==
  some [("back",some (1,⟨0,0,1,1⟩)),("play",some (4,⟨4,0,4,4⟩))]

example (size : Point2) : screen.bind (·.pointerGaps size) = bar.pointerGaps () size :=
  bar.prepareExposures_pointerGaps () size
end ModelingExamples.CheckToolbar
```

The index keeps candidates in focus order and shares the visible layers in front of them. Each size still requires a free-space search per candidate. Build a new index when visibility, enablement or layout changes. For a fixed size across many states, use `pointerGapTest` to stop at the first failing candidate.

`Panel.hit_mem_focusOrder` proves every successful hit names a focus candidate. A candidate can still be unreachable through the current navigation bindings. See {ref "controls-find-focus-traps-on-one-screen"}[focus paths] to check device navigation.

`Panel.exposed_iff` and `Panel.pointerGaps_iff` characterize the search using `Panel.hit` at every point of a rectangle. A hit checks visibility, stacking and enablement. Use `Panel.diagnose` to test the handler at a point.

`Rect.findSpace` tries the container origin first. It then considers right edges as candidate x positions and bottom edges as candidate y positions, with x as the outer loop. Both lists start with the container coordinate and follow blocker order. Compiled code skips repeated coordinates and impossible columns. It stops at the first fit without allocating the full grid of candidates. The first rectangle depends on blocker order, even when two orders leave the same space free.

To scale a target without changing its proportions, pass the base dimensions to `largestSpace`. A divider at column 4 leaves two four-pixel squares. The search returns the left one because it tries the container origin first.

Import `Gamelib.Space.Clearance.LargestSpace`.

```lean
namespace ModelingExamples.ScaleTarget
open Gamelib

def frame : Rect := ⟨0,0,9,4⟩
def divider : Rect := ⟨4,0,1,4⟩
#guard frame.largestSpace [divider] (2,2) == some (2,⟨0,0,4,4⟩)
#guard frame.largestSpace [divider] (5,1) == none
#guard frame.largestSpace [] (0,1) == none
end ModelingExamples.ScaleTarget
```

`largestSpace_spec` proves that the rectangle avoids every blocker and no larger integer scale fits. The scale counts multiples of both supplied dimensions. A base of `(2,2)` allows even side lengths only.

# Find a region that triggers one action
%%%
tag := "modeling-find-a-region-that-triggers-one-action"
%%%

A widget can route taps to different actions by position. This control uses the first 20 columns for the previous page and the remaining 40 for the next page.

Import `Gamelib.Interaction.Access.LargestExposure`.

```lean
namespace ModelingExamples.FindARegionThatTriggersOneAction
open Gamelib

def pager : Panel Nat Unit Unit String := ⟨⟨0,0,60,32⟩,[
  {id := 1, frame := ⟨0,0,60,32⟩, handle := fun _ pt =>
    some (if pt.1 < 20 then "previous" else "next")}]⟩

#guard (pager.exposed () 1 (32,32)).isSome
#guard (pager.actionArea () 1 () "previous" (32,32)).isNone
#guard pager.actionArea () 1 () "next" (32,32) == some ⟨20,0,32,32⟩
#guard pager.largestExposed () 1 (2,1) == some (30,⟨0,0,60,30⟩)
#guard pager.largestActionArea () 1 () "next" (2,1) == some (20,⟨20,0,40,20⟩)

example (base : Point2) :
    ((pager.largestActionArea () 1 () "next" base).map Prod.fst).getD 0 ≤
      ((pager.largestExposed () 1 base).map Prod.fst).getD 0 :=
  pager.largestActionArea_le_largestExposed () 1 () "next" base
end ModelingExamples.FindARegionThatTriggersOneAction
```

The entire control accepts hits, so a two-to-one rectangle can span all 60 columns. Only the last 40 columns send “next”. `largestExposed` checks the target ID without calling the handler. `largestActionArea` checks the action too. The inequality counts a failed search as scale zero.

`Panel.actionArea` takes the state, widget ID, control, expected action and requested size. It checks every integer point in the returned rectangle. A different widget that sends the same action still blocks the named widget. Invalid panels, missing or inactive widgets and zero dimensions yield `none`.

`Panel.actionArea_spec` proves that every point reaches the named widget and resolves to the expected action through the panel binding. On failure it rules out every rectangle meeting those conditions in the active widget frame. The check ends at input dispatch. Use {ref "controls-find-a-button-that-stops-working"}[`Panel.checkAction`] to check whether game rules accept the action and produce the expected change.

For other point tests, use `Rect.findPatch`. It tries top edges in increasing y order and picks the leftmost passing run of columns. Compiled code visits candidate rows and column pixels on demand. It stops a column at the first failing pixel and abandons a band when too few columns remain. A search can still revisit pixels in overlapping bands. For rectangular blockers alone, `Rect.findSpace` avoids scanning individual coordinates.

# Find the first failing pixel
%%%
tag := "modeling-find-the-first-failing-pixel"
%%%

A banner covers part of the playfield. Report the first covered pixel and its horizontal offset within the banner. The playfield clips the left edge of the banner.

Import `Gamelib.Space.Clearance.Region`.

```lean
namespace ModelingExamples.FindTheFirstFailingPixel
open Gamelib

def view : Rect := ⟨100,20,800,600⟩
def banner : Rect := ⟨80,50,160,40⟩
def check (p : Point2) : Option Nat :=
  if banner.contains p then some (p.1 - banner.x) else none

#guard view.sampleCount [banner] == 6
#guard view.samplePoints [banner] ==
  [(100,20),(240,20),(100,50),(240,50),(100,90),(240,90)]
def axes := view.sampleAxes [banner]
#guard axes.foldl (fun total p => if banner.contains p then total + 1 else total) 0 == 1
#guard view.firstRegionIssue [banner] check == some ((100,50),20)

example : Rect.RegionTest [banner] (fun p => (check p).isNone) := by
  intro p q same
  cases h : banner.contains q <;> simp [check,same banner (by simp),h]
end ModelingExamples.FindTheFirstFailingPixel
```

`Rect.sampleCount` counts the samples without constructing the grid. Here two column coordinates and three row coordinates give six samples. The fold counts one sample inside the banner. This counts cells, so it gives no measure of the covered pixel area. Reuse `sampleAxes` when running several checks on the same boundaries. `foldl_sampleAxes` proves that the fold visits the samples in list order without building the point list.

The search stops at the third sample. Compiled code for `firstRegionIssue` stores the row and column coordinates and visits their intersections on demand.

`Rect.firstRegionIssue` checks the top-left point of each cell formed by the listed boundaries. `firstRegionIssue_spec` guarantees the first failure in increasing y order, then increasing x within a row. A result of `none` means every point passes, including the case of an empty view.

The guarantee requires `RegionTest`. Points with the same membership in the listed rectangles must agree on whether they fail. The reported offset can vary within a failing cell. Include any additional boundaries that change the pass condition. For {ref "controls-reproduce-a-blocked-button-at-a-fixed-position"}[pointer targets], `RegionPanel.diagnose_stable` supplies the proof for `inputRegions`.
