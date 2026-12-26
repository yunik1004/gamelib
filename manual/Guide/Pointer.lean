import VersoManual
import Gamelib.Core.Threshold.Candidates
import Gamelib.Core.Threshold.Witness
import Gamelib.Interaction.Access.Search
import Gamelib.Interaction.DragArea
import Gamelib.Interaction.DragDrop
import Gamelib.Interaction.DragRoute
import Gamelib.Interaction.Pointer.Areas
import Gamelib.Interaction.Pointer.Bindings
import Gamelib.Interaction.Pointer.Click
import Gamelib.Interaction.Pointer.Sampling
import Gamelib.Interaction.PointerArea
import Gamelib.Verification.Observation.Coverage

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Buttons, pointers and drags" =>
%%%
tag := "controls-live-input-and-counterexamples"
%%%

* Buttons: {ref "controls-find-a-button-that-stops-working"}[a button that stops working] and {ref "controls-pointer-availability"}[clicks that the game rejects].
* Drags: {ref "controls-drag-an-item-onto-a-slot"}[an item onto a slot] and {ref "controls-check-the-usable-area-of-a-drag"}[the usable area].
* Sizes: {ref "controls-measure-the-largest-usable-button"}[the largest usable button] and {ref "controls-find-the-first-screen-with-an-undersized-target"}[a target that is too small].

# Find a button that stops working
%%%
tag := "controls-find-a-button-that-stops-working"
%%%

This menu has a purchase button and a lock button. Locking the store leaves the purchase button active, but the game rejects the purchase. The probe requires a 24 by 24 area that sends the purchase action, keeps the store unlocked and emits a receipt.

Import `Gamelib.Interaction.Access.Search`.

```lean
namespace ControlsExamples.FindAButtonThatStopsWorking
open Gamelib

def menu : Panel Nat Bool Unit String := ⟨⟨0,0,60,30⟩,[
  {id := 0, frame := ⟨0,0,30,30⟩, handle := fun _ _ => some "buy"},
  {id := 1, frame := ⟨30,0,30,30⟩, handle := fun _ _ => some "lock"}]⟩

def store : Gamelib.System Bool String String := ⟨false,fun locked action =>
  match action with
  | "lock" => some ⟨true,[]⟩
  | "buy" => if locked then none else some ⟨false,["receipt"]⟩
  | _ => none⟩

def buy : ActionProbe Nat Unit String Bool String :=
  ⟨0,(),"buy",(24,24),fun out => !out.state && out.signals == ["receipt"]⟩

def lock : Input Unit Unit Point2 := ⟨(),(),(45,15)⟩
private def checkResult1 : Bool :=
  menu.checkAction store false buy matches .ok (_,⟨false,["receipt"]⟩)
#guard checkResult1
private def checkResult2 : Bool :=
  menu.findActionIssue store (fun _ => [buy]) [lock] 1 matches .found [_]
#guard checkResult2
private def checkResult3 : Bool :=
  menu.firstActionIssue store true (fun _ => [buy])
    matches some (_, .rejected ⟨0,0,24,24⟩)
#guard checkResult3
end ControlsExamples.FindAButtonThatStopsWorking
```

`checkAction` first searches for an {ref "modeling-find-a-region-that-triggers-one-action"}[action area]. It evaluates the game step once because every point sends the same action. `checkAction_spec` proves that every point in the returned area produces the reported result through the panel controller.

:::table +header
*
  * Result
  * Meaning
*
  * `.ok (area, out)`
  * The game accepts the action and the change passes the probe.
*
  * `.error .noArea`
  * No qualifying area exists. Check panel validity, target availability, size and routing.
*
  * `.error (.rejected area)`
  * The widget sends the action and the game rejects it.
*
  * `.error (.unexpected area out)`
  * The game accepts the action but the state or events fail the probe.
:::

`firstActionIssue` checks the probes for the current state in list order. An empty list imposes no requirements. Use a state-dependent list when a button should work only on certain screens. Omitting the `accepts` field in a structure literal allows any successful game step.

`findActionIssue` searches accepted pointer inputs through the panel binding. Its shortest path ends at the failing state, before the probe. The initial state can fail with an empty path. The supplied inputs restrict navigation. The probe can test points outside that list. `Input` supports decidable equality when its fields do.

`findActionIssue_sound` proves shortestness for `.found`. A `.cutoff` rules out failures through the inclusive input limit. An `.unreachable` result rules them out at every depth for those inputs. An `.invalidCertificate` gives no guarantee.

# Drag an item onto a slot
%%%
tag := "controls-drag-an-item-onto-a-slot"
%%%

Pointer 1 grabs a tile, moves beyond the panel and releases over the slot. Pointer 2 cannot take over the drag. The release coordinate determines the destination even if the last move landed elsewhere.

Import `Gamelib.Interaction.DragDrop`.

```lean
namespace ControlsExamples.DragAnItemOntoASlot
open Gamelib Gamelib.DragDrop

def widget (name : String) (x : Nat) : Widget String Bool Unit Unit :=
  { id := name, frame := ⟨x,0,20,20⟩, handle := fun _ _ => none }

def panel : Panel String Bool Unit Unit :=
  ⟨⟨0,0,40,20⟩,[widget "tile" 0,widget "slot" 20]⟩

def rules : Policy String Bool String where
  draggable _ id := id == "tile"
  drop _ _ target _ := if target == "slot" then some "place" else none

def game : System Bool String String :=
  ⟨false,fun filled action => if filled then none else some ⟨true,[action]⟩⟩

def drag : List (Nat × Phase) :=
  [(1,.press (4,6)),(1,.move (50,8)),(2,.cancel),(1,.release (20,8))]

#guard actions panel rules game false none drag == ["place"]
#guard actions panel rules game true none drag == []
#guard ((controller panel rules game).replay (drag ++ drag)).map
  (fun r => (r.state,r.signals)) == some ((true,none),["place"])
end ControlsExamples.DragAnItemOntoASlot
```

Use distinct widget IDs. The top visible widget intercepts the pointer even when disabled. The drag policy supplies its own handlers. Draw the preview outside the hit-test layers. `Capture.preview` translates the original anchor by the pointer displacement and returns signed coordinates.

Use `step` to inspect individual outcomes. The owner's release clears capture even if the source disappeared, the target refused the drop (`.invalid`), or the game rejected the action (`.rejected`). Send `.cancel` for the owner when capture is lost. If the screen changes mid-drag, pass the updated panel and state to the next step. The source must still be visible, enabled and draggable.

`commit_iff` checks both the release rule and the game transition. `actions_spec` proves that replaying the accepted actions yields the same game state and ordered signals as the pointer recording.

# Check the usable area of a drag
%%%
tag := "controls-check-the-usable-area-of-a-drag"
%%%

A disabled badge covers the leftmost eight pixels of a 32-pixel slot. A player can release the tile anywhere in the remaining 24 columns. Requiring one more column makes the drop impossible.

Import `Gamelib.Interaction.DragArea`.

```lean
namespace ControlsExamples.CheckTheUsableAreaOfADrag
open Gamelib Gamelib.DragDrop

def box (name : String) (x width : Nat) : Widget String Bool Unit Unit :=
  { id := name, frame := ⟨x,0,width,32⟩, handle := fun _ _ => none }

def panel : Panel String Bool Unit Unit :=
  ⟨⟨0,0,64,32⟩,[box "tile" 0 32,box "slot" 32 32,
    { box "badge" 32 8 with enabled := fun _ => false }]⟩

def grab (_ : Bool) (id : String) := id == "tile"
def drop (_ : Bool) (_ target : String) :=
  if target == "slot" then some "place" else none
def game : System Bool String Unit :=
  ⟨false,fun full _ => if full then none else some ⟨true,[]⟩⟩

def audit (full : Bool) (width : Nat) :=
  findAreas panel (Policy.byTarget grab drop) game full "tile" "place"
    (32,32) (width,32) (some (Cuts.byTarget grab drop))

private def checkResult1 : Bool :=
  audit false 24 matches .ok ⟨⟨0,0,32,32⟩,⟨40,0,24,32⟩⟩
#guard checkResult1
private def checkResult2 : Bool :=
  audit false 25 matches .error .noDrop
#guard checkResult2
private def checkResult3 : Bool :=
  audit true 24 matches .error .rejected
#guard checkResult3
end ControlsExamples.CheckTheUsableAreaOfADrag
```

`findAreas` checks one state with no existing capture. It tests the game action first, then searches for a press rectangle on the named source and a release rectangle that produces the action. Several targets can share that action. Sizes must be positive. `findAreas_spec` proves that `.noGrab` and `.noDrop` rule out every placement of the corresponding rectangle. `findAreas_actions` covers every pair of points in a successful result.

The press search uses widget edges. For a coordinate-dependent drop handler, omit the final argument to scan pixels. To use edges for releases too, pass `Cuts` with a proof that the handler gives the same answer whenever two points belong to exactly the same supplied regions. `Cuts.byTarget` supplies this proof for handlers that ignore coordinates.

# Find the shortest drag sequence that blocks a target
%%%
tag := "controls-find-the-shortest-drag-sequence-that-blocks-a-target"
%%%

After two placements, a badge covers half the return slot. Returning a tile still works at one point, but the slot no longer offers an 8 × 8 release area. Search for the first screen where the return gesture fails this requirement.

Import `Gamelib.Interaction.DragRoute`.

```lean
namespace ControlsExamples.FindTheShortestDragSequenceThatBlocksATarget
open Gamelib Gamelib.DragDrop

def box (id x : Nat) : Widget Nat Nat Unit Unit :=
  { id := id, frame := ⟨x,0,8,8⟩, handle := fun _ _ => none }

def panel : Panel Nat Nat Unit Unit :=
  ⟨⟨0,0,28,8⟩,[box 0 0,box 1 8,box 2 16,
    { box 3 20 with visible := fun n => n == 2, enabled := fun _ => false }]⟩
def grab (_ : Nat) (id : Nat) := id == 0
def drop (_ : Nat) (_ target : Nat) := some target
def rules := Policy.byTarget grab drop
def edges := some (Cuts.byTarget grab drop)
def game : System Nat Nat Nat :=
  ⟨0,fun n a => some ⟨if a == 1 then min 2 (n+1) else 0,[a]⟩⟩

def place : Request Nat Nat := ⟨0,1,(8,8),(8,8)⟩
def reset : Request Nat Nat := ⟨0,2,(8,8),(8,8)⟩
def required (_ : Nat) := some reset
def search := findIssue panel rules game edges [place,reset] required

#guard search 1 == .cutoff
#guard search 2 == .found [place,place]
#guard issue panel rules game edges required 2 == some .noDrop
def recorded := (gestures panel rules game edges).replay [place,place]
#guard recorded.map (·.signals) == some
  [((),.press (4,4)),((),.release (12,4)),((),.press (4,4)),((),.release (12,4))]
#guard (recorded.bind fun r => (controller panel rules game).replay r.signals).map
  (fun c => (c.state,c.signals)) == some ((2,none),[1,1])
end ControlsExamples.FindTheShortestDragSequenceThatBlocksATarget
```

Each step checks both rectangles in the current state. Use `none` for the edges argument when the release rule needs a pixel scan. Return `none` from `required` on screens where the requirement does not apply.

`findIssue_sound` measures length in completed drags from the supplied choices. The failing requirement is excluded from that count. A cutoff rules out failures through the limit. An unreachable result excludes failures at every depth for those choices. An invalid certificate gives no guarantee.

`gestures` records the centers of the two rectangles at each step. `gestures_replay` proves that replaying this recording through the controller clears capture and reproduces the game state and events of the requested actions.

# Search every pointer position
%%%
tag := "controls-search-every-pointer-position"
%%%

A sampled click list can miss a one-pixel target. Here the overlay handles every click at first. After it closes, only the bottom-right pixel opens a tray. The tray then requires a close action that the panel never sends.

Import `Gamelib.Interaction.Pointer.Sampling`.

```lean
namespace ControlsExamples.SearchEveryPointerPosition
open Gamelib

def panel : Panel Nat Nat Unit String := ⟨⟨10,20,4,2⟩,[
  {id := 0, frame := ⟨10,20,4,2⟩, handle := fun _ pt =>
    if pt == (13,21) then some "open" else none},
  {id := 1, frame := ⟨10,20,4,2⟩, visible := (· == 0),
    handle := fun _ _ => some "dismiss"}]⟩

def game : Gamelib.System Nat String Unit := ⟨0,fun s action =>
  match s, action with
  | 0, "dismiss" => some ⟨1,[]⟩
  | 1, "open" => some ⟨2,[]⟩
  | _, _ => none⟩

def probes (s : Nat) : List (ActionProbe Nat Unit String Nat Unit) :=
  if s == 2 then [{widget := 0, control := (), expected := "close", size := (1,1)}]
  else []

private def checkResult1 : Bool :=
  panel.findActionIssue game probes [⟨(),(),(12,21)⟩] 2 matches .unreachable
#guard checkResult1
#guard (panel.pointerInputs [()]).map Input.value == [(10,20),(13,21)]
private def checkResult2 : Bool :=
  panel.findPointerIssue game [()] probes 2 matches
    .found [⟨(),(),(10,20)⟩,⟨(),(),(13,21)⟩]
#guard checkResult2
end ControlsExamples.SearchEveryPointerPosition
```

`pointerInputs` visits controls in list order, then rows from top to bottom and columns from left to right. It keeps the first input for each distinct combination of widget coverage and handler results. Hidden and disabled widgets participate because they can become active in a later state. An unbound widget still intercepts input. Two different controls can share a representative when every widget handles them identically.

`pointerInputs_replay` covers every trace using the supplied controls inside the viewport. It has an equally long representative trace with the same result from every starting state. This covers rejection, final state and emitted events. Use the representatives with the panel binding. A separate input system that reads raw coordinates can distinguish them.

`findPointerIssue_sound` proves the {ref "controls-find-a-button-that-stops-working"}[same search guarantees] for all integer positions in the viewport. The scan checks each widget at each coordinate for each control before searching states. Compiled code iterates over rows and columns with integer counters. It requires hashable actions and can retain every input when every coordinate has a distinct response. For a fixed list of recorded inputs, use `findActionIssue`.

# Sample rectangular controls at their edges
%%%
tag := "controls-sample-rectangular-controls-at-their-edges"
%%%

Use `RegionPanel` for buttons whose actions depend on rectangular regions. This panel sends a different action at the bottom-right pixel. A temporary overlay covers both actions.

Import `Gamelib.Interaction.Pointer.Areas`.

```lean
namespace ControlsExamples.SampleRectangularControlsAtTheirEdges
open Gamelib

def screen : Rect := ⟨0,0,1920,1080⟩
def layout : RegionPanel Nat Bool Unit String := ⟨screen,[
  {id := 0, frame := screen, fallback := fun _ => some "move",
    regions := [(⟨1919,1079,1,1⟩,fun _ => some "inspect")]},
  {id := 1, frame := screen, visible := id,
    fallback := fun _ => some "dismiss"}]⟩

def clicks := layout.pointerInputs [()]
#guard clicks.map Input.value == [(0,0),(1919,1079)]
#guard clicks.map (layout.panel.binding.resolve true) == [some "dismiss",some "dismiss"]
#guard layout.actionArea false 0 () "inspect" (1,1) == some ⟨1919,1079,1,1⟩
#guard (layout.actionArea false 0 () "inspect" (2,1)).isNone
#guard (layout.actionArea true 0 () "inspect" (1,1)).isNone
#guard clicks.map (layout.panel.binding.resolve false) == [some "move",some "inspect"]
end ControlsExamples.SampleRectangularControlsAtTheirEdges
```

Each `RegionWidget` uses absolute viewport coordinates. The first region containing the point handles the control. Returning `none` there blocks later regions and the fallback. The fallback applies only outside all listed regions and defaults to `none`. The widget frame clips every region. Later visible widgets still cover earlier ones. Use `layout.panel` for ordinary panel operations.

`Rect.samplePoints` takes the viewport origin and the horizontal and vertical boundaries of all frames and regions. It samples each in-bounds intersection once. `samplePoints_cover` proves that every viewport point belongs to exactly the same rectangles as some sample. `RegionPanel.pointerInputs` then merges equivalent responses. Use `view.sampleCount regions` to budget the scan before building the list. `sampleCount_eq` proves the count equals the length of `samplePoints`. For N rectangles, `sampleCount_bound` limits the scan to `min(height, 2N + 1) × min(width, 2N + 1)` points per control. Each axis uses the viewport origin and distinct in-bounds edges. A region outside the viewport on one axis can still contribute edges on the other.

Compiled `RegionPanel.pointerInputs` reuses the {ref "modeling-find-the-first-failing-pixel"}[sample axes] for every control. It processes one candidate at a time and retains the first input and response pattern for each distinct pattern. Memory use still grows with the number of distinct responses and the number of widgets.

Use `layout.findPointerIssue game controls probes limit` for a shortest replay. `RegionPanel.pointerInputs_complete` and `RegionPanel.findPointerIssue_sound` cover all integer viewport positions, including positions under changing overlays. The search uses `RegionPanel.actionWorks` to check the game step and target area at each state. Use the {ref "controls-search-every-pointer-position"}[full scan] for arbitrary coordinate-dependent handlers.

`RegionPanel.actionArea` tests one point per cell and keeps the failing points. It tries rectangle origins at the cell corners and rejects any candidate containing a failing point. A target can span several regions if the same widget sends the expected action throughout. With M sample points, the search evaluates at most M point tests and can make up to M² containment checks.

`RegionPanel.actionArea_spec` proves that the result meets the same requirements as {ref "modeling-find-a-region-that-triggers-one-action"}[`Panel.actionArea`]. A missing result rules out every qualifying rectangle. The underlying `Rect.findRegionPatch` requires a test that depends only on membership in the supplied rectangles. `Rect.findRegionPatch_spec` takes a proof of this condition, which the region panel supplies automatically.

# Match clickable actions to game rules
%%%
tag := "controls-pointer-availability"
%%%

A chest opens on the left. Its reward becomes available on the right. A disabled overlay can intercept every click on the reward. A stale button can send the collect action before the chest opens.

Import `Gamelib.Interaction.Pointer.Bindings`, `Gamelib.Interaction.Pointer.Click`, `Gamelib.Interaction.Pointer.Sampling`, `Gamelib.Verification.Observation.Coverage`.

```lean
namespace ControlsExamples.ChestPanel
open Gamelib

inductive Action where
  | unlock | collect
  deriving DecidableEq, Hashable

def game : Gamelib.System Bool Action Unit where
  initial := false
  step
    | false, .unlock => some ⟨true,[]⟩
    | true, .collect => some ⟨false,[]⟩
    | _, _ => none

def layout (blocked stale : Bool) : RegionPanel Nat Bool Unit Action :=
  ⟨⟨0,0,200,50⟩,[
    {id := 0, frame := ⟨0,0,100,50⟩, enabled := (!·), fallback := fun _ => some .unlock},
    {id := 1, frame := ⟨100,0,100,50⟩, enabled := fun s => stale || s,
      fallback := fun _ => some .collect},
    {id := 2, frame := ⟨100,0,100,50⟩, visible := fun _ => blocked,
      enabled := fun _ => false, fallback := fun _ => none}]⟩

def check (p : RegionPanel Nat Bool Unit Action) :=
  p.panel.pointerMismatch (E := Unit) (p.pointerInputs [()])

def actions : List Action := [.unlock,.collect]
#guard game.findInputIssue (check (layout true false)) actions 2 == .found [.unlock,.collect]
#guard game.firstInputIssue (check (layout true false)) false [.unlock,.collect] ==
  some (.unbound .collect)
#guard game.firstInputIssue (check (layout false true)) false [.collect] ==
  some (.rejected .collect ⟨(),(),(100,0)⟩)

def fixed := layout false false

example {s : Bool} (seen : game.Reachable s) (a : Action) :
    fixed.panel.HasPointer [()] s a ↔ (game.step s a).isSome := by
  apply ((fixed.pointerInputs_complete [()]).pointerMismatch_eq_none s a _).mp
  refine game.findInputIssue_clear (check fixed) (actions := actions) (limit := 2) ?_ ?_ seen ?_
  · native_decide
  · intro _ _ key _ _
    cases key <;> simp [actions]
  · cases a <;> simp [actions]

def blocked := layout true false
def clicks := blocked.pointerInputs [()]
def required (_ : Bool) := actions

#guard blocked.panel.findPointerMismatch game required clicks 0 == .cutoff
#guard blocked.panel.findPointerMismatch game required clicks 1 == .found [⟨(),(),(0,0)⟩]
#guard blocked.panel.diagnosePointerMismatch game required clicks 1 ==
  .found [⟨(),(),(0,0)⟩] true (.unbound .collect)

def stale := layout false true
#guard stale.panel.findPointerMismatch game (fun _ => []) (stale.pointerInputs [()]) 0 ==
  .found []
#guard fixed.panel.findPointerMismatch game required (fixed.pointerInputs [()]) 2 ==
  .unreachable

-- Check the center of the reward button after the chest opens.
def center : Input Unit Unit Point2 := ⟨(),(),(150,25)⟩
def checks (opened : Bool) :
    List (Input Unit Unit Point2 × Panel.ClickOutcome Nat Action Bool) :=
  if opened then [(center,.activate 1 .collect false)] else []

def audit (view : RegionPanel Nat Bool Unit Action) :=
  view.panel.diagnoseClickMismatch game Change.state checks (view.pointerInputs [()]) 1

#guard (audit blocked) == .found [⟨(),(),(0,0)⟩] true
  ⟨center,.activate 1 .collect false,.disabled 2⟩
#guard (audit fixed) == .unreachable

end ControlsExamples.ChestPanel
```

Compute the representative inputs once per layout and control list. {name Gamelib.Panel.pointerFor}`Panel.pointerFor` returns the first representative that sends the requested action. {name Gamelib.Panel.pointerMismatch}`Panel.pointerMismatch` checks the binding before the game responds. The disabled overlay blocks the lower widget even though the overlay has no action of its own.

{name Gamelib.System.findInputIssue}`System.findInputIssue` counts game actions, including the final attempt. It can reach screens by any listed game action, even if a particular control cannot send it.

{name Gamelib.Panel.findPointerMismatch}`Panel.findPointerMismatch` counts only the accepted clicks needed to reach the screen. The blocked layout takes one click to unlock the chest. The stale button already sends a rejected action on the opening screen, so the shortest setup is empty.

{name Gamelib.Panel.diagnosePointerMismatch}`Panel.diagnosePointerMismatch` returns the clicks, the reached screen and the issue together. Here the state is `true` because the chest is open. Collection is unavailable under the overlay.

For a custom input, use {name Gamelib.Probe.firstMismatch}`Probe.firstMismatch` from `Gamelib.Interaction.Probe`. Pass an observer, a report constructor and a list of input and response pairs. The observer reads the same screen for each pair. If two entries disagree about the same input, the first failing entry determines the report. The constructor receives the input, expected response and actual response in that order.

{name Gamelib.Panel.diagnoseClickMismatch}`Panel.diagnoseClickMismatch` checks the reward button at (150, 25). The expected click reaches widget 1, collects the reward and closes the chest. The report identifies disabled widget 2 as the blocker. Pass `Change.signals` to compare ordered cues, or use `fun out => (out.state,out.signals)` to compare both.

{name Gamelib.Panel.clickOutcome}`Panel.clickOutcome` distinguishes a miss, a disabled widget, an enabled widget with no binding, a rejected action and a successful activation. The search uses representative clicks for setup. It checks each listed coordinate on the reached screen, even when that coordinate has no representative in the setup list. Unlisted coordinates carry no response requirement.

On a known screen, {name Gamelib.Panel.firstPointerMismatch}`Panel.firstPointerMismatch` reports rejected bindings in representative input order, even with an empty requirement list. If all bindings work, it checks required actions in list order and reports the first accepted action with no binding. Omit keyboard-only actions from the requirements.

With a {ref "controls-sample-rectangular-controls-at-their-edges"}[representative input cover], {name Gamelib.Panel.PointerCover.findPointerMismatch_sound}`Panel.PointerCover.findPointerMismatch_sound` proves the shortest setup length or exclusion bound across all viewport coordinates for the listed controls.

{name Gamelib.Panel.PointerCover.pointerMismatch_sound}`Panel.PointerCover.pointerMismatch_sound` proves that an unbound action has no matching point for any listed control and that a rejected input really sends the action. One pixel suffices. Use {name Gamelib.RegionPanel.actionArea}`RegionPanel.actionArea` to require a larger target.

# Measure the largest usable button
%%%
tag := "controls-measure-the-largest-usable-button"
%%%

A 96 by 48 button passes a frame-size check. A disabled overlay across its center leaves two strips, each 36 pixels wide. The largest square that still sends the action measures 36 by 36. A two-to-one target fits at 36 by 18.

Import `Gamelib.Core.Threshold.Candidates`, `Gamelib.Core.Threshold.Witness`, `Gamelib.Interaction.Pointer.Areas`.

```lean
namespace ControlsExamples.MeasureTheLargestUsableButton
open Gamelib

def layout : RegionPanel Nat Bool Unit String := ⟨⟨0,0,96,48⟩,[
  {id := 0, frame := ⟨0,0,96,48⟩, fallback := fun _ => some "confirm"},
  {id := 1, frame := ⟨36,0,24,48⟩, visible := id, enabled := fun _ => false}]⟩

#guard (layout.actionArea true 0 () "confirm" (40,40)).isNone
#guard layout.largestActionArea true 0 () "confirm" (1,1) == some (36,⟨0,0,36,36⟩)
#guard layout.largestActionArea true 0 () "confirm" (2,1) == some (18,⟨0,0,36,18⟩)
#guard layout.largestActionArea false 0 () "confirm" (2,1) == some (48,⟨0,0,96,48⟩)

def fits (side : Nat) :=
  (layout.actionArea true 0 () "confirm" (side,side)).isSome
#guard Threshold.greatestAmong? fits [48,24,40,32,24] == some 32

def square (n : Nat) :=
  layout.actionArea true 0 () "confirm" (n+1,n+1)
#guard Threshold.greatestWith? square 47 == some (35,⟨0,0,36,36⟩)
end ControlsExamples.MeasureTheLargestUsableButton
```

If the art team supplies only 24, 32, 40 and 48 pixel squares, the largest usable asset measures 32 pixels. `Threshold.greatestAmong?` sorts the sizes and binary searches the list. Each smaller candidate must pass whenever a larger one passes. The test can behave arbitrarily outside the list. An empty list or a list with no passing candidate yields `none`.

`largestActionArea` returns the greatest positive integer scale and a rectangle at that scale. The base dimensions set the step size. Use `(2,1)` to allow every integer two-to-one size. With `(4,2)`, widths must be multiples of four. Zero dimensions, an invalid panel, an inactive or missing widget, or no usable area at the base size yield `none`.

Both `Panel.largestActionArea_spec` and `RegionPanel.largestActionArea_spec` prove that every point in the returned rectangle sends the requested action through the named widget. No larger multiple works anywhere in its frame. This measures input dispatch. Use {ref "controls-find-a-button-that-stops-working"}[action probes] to check the resulting game step.

For point tests outside the UI, use `Rect.largestPatch` or `Rect.largestRegionPatch`. The latter assumes the test depends only on region membership and reuses the sampled results across scales. Both use `Threshold.greatestWith?` to keep the winning rectangle without repeating the search at that size. A passing rectangle contains a rectangle at every smaller positive scale. In the example, `square` adds one to skip zero-sized targets, so input 35 gives a side of 36 pixels. Use `Threshold.greatest?` when you only need the input.

# Keep a button usable at the same position
%%%
tag := "controls-keep-a-button-usable-at-the-same-position"
%%%

A notification covers 32 pixels on the left of a 96 by 48 button. In the next state it moves to the right edge. Each state leaves room for a 48 by 48 square, but the shared strip is only 32 pixels wide.

Import `Gamelib.Interaction.Pointer.Areas`.

```lean
namespace ControlsExamples.KeepAButtonUsableAtTheSamePosition
open Gamelib

def view : Rect := ⟨0,0,96,48⟩
def layout : RegionPanel Nat Bool Unit String := ⟨view,[
  {id := 0, frame := view, fallback := fun _ => some "confirm"},
  {id := 1, frame := ⟨0,0,32,48⟩, visible := (· == false)},
  {id := 2, frame := ⟨64,0,32,48⟩, visible := id}]⟩
def before : PointerTarget Nat Bool Unit String := ⟨layout,false,0,(),"confirm"⟩
def after := {before with state := true}

#guard [false,true].all fun s => (layout.actionArea s 0 () "confirm" (48,48)).isSome
#guard (before.sharedArea [after] view (48,48)).isNone
#guard before.sharedArea [after] view (32,48) == some ⟨32,0,32,48⟩
#guard before.largestSharedArea [after] view (1,1) == some (32,⟨32,0,32,32⟩)
end ControlsExamples.KeepAButtonUsableAtTheSamePosition
```

Supply one required target and a list of additional targets. Each target can specify a different layout, state, widget, control and action. Use the same coordinate system for every layout. The search rectangle limits where the common area can lie. Pass a smaller rectangle to exclude a screen inset.

The search samples boundaries from every viewport, widget and input region. `sharedArea_spec` covers both results. Either every pixel reaches the named widget and sends the expected action for each target, or no rectangle of the requested size works. Invalid panels fail the check. `largestSharedArea_spec` proves maximality among positive integer multiples of the base size. Both checks cover only the supplied targets. Use {ref "controls-find-a-button-that-stops-working"}[action probes] to check what the game does with the action.

# Measure a button across reachable screens
%%%
tag := "controls-measure-a-button-across-reachable-screens"
%%%

Each press opens another tray over a 96 by 48 button. The first tray covers the left 32 pixels and the second covers the right 32. A third tray would cover the entire button, but the game caps the number of trays at two.

Import `Gamelib.Interaction.Pointer.Areas`.

```lean
namespace ControlsExamples.MeasureAButtonAcrossReachableScreens
open Gamelib

def view : Rect := ⟨0,0,96,48⟩
def layout : RegionPanel Nat Nat Unit String := ⟨view,[
  {id := 0, frame := view, fallback := fun _ => some "open"},
  {id := 1, frame := ⟨0,0,32,48⟩, visible := (· ≥ 1)},
  {id := 2, frame := ⟨64,0,32,48⟩, visible := (· ≥ 2)},
  {id := 3, frame := view, visible := (· ≥ 3)}]⟩
def menu : Gamelib.System Nat String Unit :=
  ⟨0,fun s a => if a == "open" then some ⟨min 2 (s+1),[]⟩ else none⟩
def square := layout.largestReachableArea menu [()] 0 () "open" (1,1)

#guard square 1 == .throughLimit (some (48,⟨32,0,48,48⟩))
#guard square 2 == .exact (some (32,⟨32,0,32,32⟩))
#guard layout.largestReachableArea menu [()] 0 () "open" (40,40) 2 == .exact none
end ControlsExamples.MeasureAButtonAcrossReachableScreens
```

At depth one, a 48-pixel square works after every sequence of at most one press. At depth two the search closes. A 32-pixel square works for every finite replay, and no larger square works across all those states.

`largestReachableArea_spec` covers the initial screen and every successful pointer replay within the {ref "planning-list-reachable-states"}[reported range]. It covers all viewport coordinates for the listed controls by replacing each input with an equivalent boundary sample. The target control can differ from the controls used to explore. The check measures dispatch through the named widget, including states where the game rejects the dispatched action.

`none` inside a report means no positive multiple fits. `.invalidCertificate` gives no conclusion. Use {ref "controls-keep-a-button-usable-at-the-same-position"}[explicit targets] for different layouts or for requirements that apply only to selected screens.

# Find unreachable handler regions
%%%
tag := "controls-find-unreachable-handler-regions"
%%%

A toolbar reserves its left edge for a disabled control. The next region opens a menu. Together they cover the third region, so its shortcut never runs. A fourth region lies outside the frame.

Import `Gamelib.Interaction.PointerArea`.

```lean
namespace ControlsExamples.FindUnreachableHandlerRegions
open Gamelib

def toolbar : RegionWidget Nat Unit Unit String :=
  {id := 0, frame := ⟨10,20,120,40⟩, regions := [
    (⟨10,20,40,40⟩,fun _ => none),
    (⟨50,20,40,40⟩,fun _ => some "open"),
    (⟨10,20,80,40⟩,fun _ => some "shortcut"),
    (⟨130,20,40,40⟩,fun _ => some "outside")],
    fallback := fun _ => some "help"}

#guard toolbar.branchPoints ==
  [some (10,20),some (50,20),none,none,some (90,20)]
#guard toolbar.prune.regions.length == 2
#guard toolbar.sourceBranches == [0,1,4]
#guard toolbar.sourceBranches[toolbar.prune.branch (90,20)]? == some 4
example : toolbar.prune.prune = toolbar.prune := by simp
#guard toolbar.prune.toWidget.handle () (10,20) == none
#guard toolbar.prune.toWidget.handle () (90,20) == some "help"
end ControlsExamples.FindUnreachableHandlerRegions
```

`branchPoints` returns one entry per region in order, then one for the fallback. Each coordinate selects that branch. A missing coordinate means no pixel inside the frame selects it. An unbound handler still claims its pixels. `branchPoints_spec` proves both outcomes and `handle_branch` relates the zero-based index to the handler.

The scan subtracts each region from the remaining frame. It ignores other widgets, visibility, enablement and viewport clipping. For a complete screen, {ref "controls-reproduce-a-blocked-button-at-a-fixed-position"}[check the actual target].

Use `layout.prune` before sampling a `RegionPanel` with redundant regions. `RegionPanel.prune_binding` proves that every state and pointer input resolves to the same action or rejection. The scan costs more when many cuts split the frame into small pieces.

Save `toolbar.sourceBranches` before pruning to translate a diagnostic back to the original rule. At `(90,20)`, the fallback moves from index 4 to index 2. Looking up entry 2 recovers index 4. The last entry always records the fallback, even if it has no pixels.

`sourceBranches_branch` proves this lookup for every point inside the widget frame. `mem_sourceBranches` proves that the other entries are exactly the original regions that some pixel can select. Pruning twice leaves both widgets and panels unchanged.

# Find the first screen with an undersized target
%%%
tag := "controls-find-the-first-screen-with-an-undersized-target"
%%%

Two disabled overlays appear on successive presses. Each covers 24 pixels of a 96-pixel button. A 56 by 48 target still fits after one press. After two presses the remaining strip is only 48 pixels wide.

Import `Gamelib.Interaction.Pointer.Areas`.

```lean
namespace ControlsExamples.FindTheFirstScreenWithAnUndersizedTarget
open Gamelib

def button : Rect := ⟨0,0,96,48⟩
def banner (id x : Nat) : RegionWidget Nat Nat Unit Unit :=
  {id, frame := ⟨x,0,24,48⟩, visible := (· ≥ id), enabled := fun _ => false}
def layout : RegionPanel Nat Nat Unit Unit := ⟨button,[
  {id := 0, frame := button, fallback := fun _ => some ()},
  banner 1 0, banner 2 72]⟩
def menu : Gamelib.System Nat Unit Unit :=
  ⟨0,fun s _ => some ⟨min 2 (s+1),[]⟩⟩

#guard layout.findPointerGap menu [()] (56,48) 1 == some .cutoff
#guard layout.findPointerGap menu [()] (56,48) 2 ==
  some (.found [⟨(),(),(0,0)⟩,⟨(),(),(24,0)⟩])
#guard layout.findPointerGap menu [()] (48,48) 2 == some .unreachable
#guard (layout.panel.pointerGapTest (56,48)).any fun test =>
  test 0 == none && test 1 == none && test 2 == some 0
end ControlsExamples.FindTheFirstScreenWithAnUndersizedTarget
```

`findPointerGap_sound` covers every in-bounds pointer position for the supplied controls. A found path has the fewest presses to any screen with a gap, including the opening screen. A cutoff excludes failures through the limit. An unreachable result excludes them at every depth. An invalid certificate gives no guarantee. An invalid panel or a zero dimension returns `none` before search.

`Panel.pointerGapTest` validates once and returns a function for repeated checks. On each screen it stops at the first gap in focus order. Use {ref "modeling-find-an-exposed-input-area"}[`pointerGaps`] for all affected IDs. A target can move between screens and still pass. To require a particular position and action, check a fixed rectangle.

# Reproduce a blocked button at a fixed position
%%%
tag := "controls-reproduce-a-blocked-button-at-a-fixed-position"
%%%

A notification opens after the first press. The button still has a usable 48 by 48 square on the left. A player who keeps pressing the right side now hits the notification. Check the original rectangle to catch this change.

Import `Gamelib.Interaction.PointerArea`.

```lean
namespace ControlsExamples.ReproduceABlockedButtonAtAFixedPosition
open Gamelib

def button : Rect := ⟨0,0,96,48⟩
def layout : RegionPanel Nat Bool Unit String := ⟨button,[
  {id := 0, frame := button, fallback := fun _ => some "confirm"},
  {id := 1, frame := ⟨64,0,32,48⟩, visible := id}]⟩
def menu : Gamelib.System Bool String Unit :=
  ⟨false,fun _ action => if action == "confirm" then some ⟨true,[]⟩ else none⟩

#guard layout.areaIssue false 0 () "confirm" button == none
#guard layout.areaIssue true 0 () "confirm" button == some (.pixel (64,0) (.blocked 1))
#guard layout.findAreaIssue 0 () "confirm" button menu [()] 0 == .cutoff
#guard layout.findAreaIssue 0 () "confirm" button menu [()] 1 ==
  .found [⟨(),(),(0,0)⟩] true (.pixel (64,0) (.blocked 1))
#guard layout.findAreaIssue 0 () "confirm" ⟨0,0,48,48⟩ menu [()] 1 == .unreachable
end ControlsExamples.ReproduceABlockedButtonAtAFixedPosition
```

The replay presses at `(0,0)` to open the notification. The separate coordinate `(64,0)` identifies a failing pixel on that screen. The search stops before pressing that pixel. It considers every viewport position for the listed controls, including the empty replay.

`areaIssue` checks for an empty rectangle first, then an invalid panel. On a valid panel, it samples the proposed rectangle in row order, including portions outside the viewport. A pixel issue identifies an outside or uncovered point, an intercepting widget, a disabled widget, an unbound input or a different action. `areaIssue_none_iff` covers every pixel. `areaIssue_first` proves that the reported pixel has the stated diagnosis and that every earlier pixel works, including {ref "modeling-find-the-first-failing-pixel"}[unsampled points].

`findAreaIssue_sound` proves that a reported replay is shortest and reaches the reported state. `.cutoff` excludes failures through the given input count. `.unreachable` excludes failures at every depth. `.invalidCertificate` gives no conclusion. Use {ref "controls-find-a-button-that-stops-working"}[action probes] to check game responses after dispatch.
