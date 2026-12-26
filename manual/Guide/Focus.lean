import VersoManual
import Gamelib.Core.Slider
import Gamelib.Interaction.BeamFocus
import Gamelib.Interaction.EditPreview
import Gamelib.Interaction.EditSession
import Gamelib.Interaction.Focus.Boundary
import Gamelib.Interaction.Focus.Indexed
import Gamelib.Interaction.Focus.MixedReplay
import Gamelib.Interaction.Focus.Modal
import Gamelib.Interaction.Focus.Navigation
import Gamelib.Interaction.Focus.Priority
import Gamelib.Interaction.Focus.Replay
import Gamelib.Interaction.Focus.Restore
import Gamelib.Interaction.Pointer.Sampling
import Gamelib.Interaction.SpatialFocus
import Gamelib.Space.Transitions
import Gamelib.Verification.Activation.Budget
import Gamelib.Verification.Activation.Keys
import Gamelib.Verification.Activation.Path
import Gamelib.Verification.Activation.Sequence
import Gamelib.Verification.Focus
import Gamelib.Verification.Focus.Audit
import Gamelib.Verification.Focus.Repair
import Gamelib.Verification.Focus.Trap
import Gamelib.Verification.InputParity
import Gamelib.Verification.Modal

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Settings, focus and dialogs" =>
%%%
tag := "controls-focus-and-dialogs"
%%%

* Settings: {ref "controls-apply-or-discard-edits-across-tabs"}[apply or discard edits] and {ref "controls-preview-settings-with-a-confirmation-deadline"}[a preview with a deadline].
* Moves: {ref "controls-derive-focus-moves-from-button-positions"}[from button positions], {ref "controls-beam-focus"}[within a row] and {ref "controls-wrap-focus"}[around the end of a row].
* Traps: {ref "controls-find-focus-traps-on-one-screen"}[find a trap] and {ref "controls-repair-focus"}[repair it].
* Dialogs: {ref "controls-mixed-dialog"}[clicks and keys together] and {ref "controls-restore-focus-through-nested-dialogs"}[nested dialogs].

# Apply or discard edits across tabs
%%%
tag := "controls-apply-or-discard-edits-across-tabs"
%%%

Keep a saved value and a draft while the player switches tabs. This menu edits the volume and caption preference together. A failed request leaves the draft intact. The player can retry without reentering either setting.

Import `Gamelib.Interaction.EditSession`.

```lean
namespace ControlsExamples.ApplyOrDiscardEditsAcrossTabs
open Gamelib

structure Options where
  volume : Nat
  captions : Bool
  deriving DecidableEq

inductive Tab where
  | audio | text

inductive Edit where
  | volume (n : Nat)
  | captions (on : Bool)

def menu : EditSession Options Tab Edit where
  edit tab draft input := match tab, input with
    | .audio, .volume n => some {draft with volume := n}
    | .text, .captions on => some {draft with captions := on}
    | _, _ => none
  valid draft := draft.volume ≤ 10

def old : Options := ⟨5,false⟩
def ui := menu.system old .audio
def edits : List (EditSession.Input Tab Edit) :=
  [.change (.volume 8),.switchTab .text,.change (.captions true)]
def retry := edits ++ [.apply,.complete 1 false,.apply]

#guard (ui.replay [.apply]).isNone
#guard (ui.replay (edits ++ [.back,.discard])).any fun c => c.state.draft == old
#guard (ui.replay (retry ++ [.complete 1 true])).isNone
#guard (ui.replay (retry ++ [.complete 2 true])).any fun c =>
  c.state.saved == Options.mk 8 true && !c.state.dirty &&
    menu.audit old c.signals == some c.state.record

#guard (menu.audit old [.request 1 ⟨8,true⟩,.committed 1 ⟨8,false⟩]).isNone
end ControlsExamples.ApplyOrDiscardEditsAcrossTabs
```

Use `edit` to reject unsupported input. Use `valid` for checks on the complete draft. `canApply` requires an open editor, a change and a valid draft. `revert` restores the last saved value without closing the menu.

:::table +header
*
  * Phase
  * Accepted inputs
*
  * `editing`
  * Edit, switch tabs, revert, submit a valid change or go back. Back opens confirmation for a dirty draft unless `confirmDiscard` is false. Otherwise it closes the editor and discards the draft.
*
  * `confirming`
  * `keepEditing` retains the draft. `discard` restores the saved value and closes the editor.
*
  * `pending`
  * Only `complete` with the active ticket. Success replaces the entire saved value. Both outcomes return to editing.
*
  * `closed`
  * None. Use a new session to reopen the editor.
:::

Handle the `request` event in the storage adapter. Send `complete` with the same ticket and the write outcome. If responses can outlive a session, pass the last issued ticket to `system` and `audit` when reopening. Reusing a ticket can let an old response match a new write.

`saved_valid` proves that a valid starting value stays valid across all reachable states. `audit_replay` proves that replaying the emitted events reconstructs the saved value, ticket, outstanding request and closed flag. The audit accepts a log ending mid-request. Check `pending.isNone` when the write must have finished. The audit checks event consistency. It cannot establish whether a storage device wrote the data or whether a particular tab allowed the edit.

# Restore a setting after changing slider steps
%%%
tag := "controls-restore-a-setting-after-changing-slider-steps"
%%%

A save records position 3 on a ten-step sensitivity slider. Its value is `3/10`. On an eight-step slider, position 3 means `3/8`. Position 2 gives `1/4`, the closest available value.

Import `Gamelib.Core.Slider`.

```lean
namespace ControlsExamples.RestoreASettingAfterChangingSliderSteps
open Gamelib

def saved := (Slider.unit 10).value 3
def revised := Slider.unit 8
def allowed : Interval Rat := ⟨0,1,by decide⟩

#guard revised.nearest allowed saved .down == some 2
#guard revised.within allowed saved (1/20) .down == some 2
#guard revised.within allowed saved (1/21) .down == none
#guard revised.nearest allowed (5/16) .down == some 2
#guard revised.nearest allowed (5/16) .up == some 3
end ControlsExamples.RestoreASettingAfterChangingSliderSteps
```

Use `nearest` for a saved value and {ref "audio-map-a-safe-range-to-slider-positions"}[`closest`] for a position on the current slider. The old slider's `value` clamps indices above its last position. Validate the saved index first if your format rejects out-of-range data.

`nearest_spec` proves minimum absolute error among allowed settings. The rounding direction breaks ties only. `nearest_exact` proves that reading a valid position back on the same slider preserves it. `within` measures tolerance in the slider's units and accepts equality. If it returns `none`, no allowed position meets the tolerance. Check `positions` to distinguish an empty menu from excessive error.

# Recover a previous slider position
%%%
tag := "controls-recover-a-previous-slider-position"
%%%

A game replaces an eight-step slider with a four-step slider. When ties round down, old positions 4 and 5 both become position 2. Converting the new value back to the old scale gives 4, losing the distinction. Keep the original index in the save if the player must be able to roll back exactly.

Import `Gamelib.Core.Slider`.

```lean
namespace ControlsExamples.RecoverAPreviousSliderPosition
open Gamelib

def oldMenu := Slider.unit 8
def newMenu := Slider.unit 4
def allowed : Interval Rat := ⟨0,1,by decide⟩

#guard newMenu.nearest allowed (oldMenu.value 5) .down == some 2
#guard oldMenu.nearest allowed (newMenu.value 2) .down == some 4
#guard newMenu.sources allowed oldMenu .down 2 == some (4,5)
#guard newMenu.recover? allowed oldMenu .down 2 == none
#guard newMenu.recover? allowed oldMenu .down 4 == some 8
#guard newMenu.sourcesWithin allowed oldMenu .down 2 (1/9) == some (4,4)
end ControlsExamples.RecoverAPreviousSliderPosition
```

Use the destination menu, allowed value range and tie direction from the original conversion. `sources` returns the inclusive range of old indices that could have produced the saved index. It returns `none` if the saved index was unreachable. `recover_iff` proves that `recover?` succeeds exactly when the source is unique.

For conversions that used `within`, use `sourcesWithin` with the original tolerance. A pair of equal bounds identifies the unique source. These checks assume every index on the old menu was available and the player has not edited the setting since conversion.

`nearest_mono` proves that increasing the input value cannot lower the selected index. `Threshold.equalRange?` uses two binary searches to find the endpoints, so the check scales logarithmically with the number of old positions.

# Preview settings with a confirmation deadline
%%%
tag := "controls-preview-settings-with-a-confirmation-deadline"
%%%

Use `EditSession.Preview.system` to try a display mode before saving it. In
this example the player has 15 ticks to keep the new width. The first 10
ticks pass without a response. A click four ticks later requests a save.
A click five ticks later restores the saved width.

Import `Gamelib.Interaction.EditPreview`.

```lean
namespace ControlsExamples.PreviewSettingsWithAConfirmationDeadline
open Gamelib EditSession.Preview

def display : EditSession Nat Unit Nat where
  edit := fun _ _ width => some width
  valid := fun width => [1280,1920].contains width

def trial (delay : Nat) :=
  ((system display 15 1280 ()).replay
    [.editor (.change 1920), .editor .apply, .respond 10 .wait, .respond delay .keep]).map
    fun c => (c.state.displayed, c.state.editor.saved, c.signals)

#guard trial 4 == some (1920,1280,[.request 1 1920])
#guard trial 5 == some (1280,1280,[])
end ControlsExamples.PreviewSettingsWithAConfirmationDeadline
```

`.editor .apply` requires a positive duration and an eligible draft. During the
countdown, send only `.respond elapsed decision`. Supply ticks since the last
response or the start of this preview. Send `.wait` even when the player is
idle. The caller chooses the clock and routes responses to the current dialog.
Responses carry no dialog ID. A response outside a countdown has no effect.

`.cancel` and expiry both restore the saved display and retain the draft for
editing. An early `.keep` leaves the draft on screen while the write is pending.
Pass the matching ticket to `.editor (.complete ticket success)`. Failure restores
the saved display. A retry starts another countdown.

`respond_add` proves that splitting the delay across frames preserves the
result. `replay_spec` proves that every accepted trace with time remaining has
an eligible draft and that the save log reconstructs the editor's persistence
record for every accepted trace.

# Ignore replies from an earlier preview
%%%
tag := "controls-ignore-replies-from-an-earlier-preview"
%%%

Use `Preview.Queued.system` when a callback can outlive its dialog. Capture
`state.dialog` when the preview opens and include that number in the reply.
In this trace the first dialog expires at tick 15. The player immediately
opens a second one. A delayed confirmation for dialog 1 arrives at tick 16.

Import `Gamelib.Interaction.EditPreview`.

```lean
namespace ControlsExamples.IgnoreRepliesFromAnEarlierPreview
open Gamelib EditSession.Preview

def menu : EditSession Nat Unit Nat where
  edit := fun _ _ n => some n

def trial := Queued.system menu 5 1280 ()
def inputs : List (Queued.Delivery Unit Nat) :=
  [⟨10,.editor (.change 1920)⟩, ⟨10,.editor .apply⟩,
   ⟨15,.editor .apply⟩, ⟨16,.reply 1 .keep⟩]

#guard (trial.replay inputs).map (fun c =>
  (c.state.dialog,c.state.preview.remaining,c.signals)) == some (2,4,[])
#guard (trial.replay (inputs ++ [⟨19,.reply 2 .keep⟩])).map Change.signals ==
  some [.request 1 1920]
end ControlsExamples.IgnoreRepliesFromAnEarlierPreview
```

Supply absolute receipt ticks in nondecreasing order. Equal ticks follow list
order. Send `.tick` during idle periods. The countdown advances before each
message. A decreasing timestamp rejects the trace. A mismatched ID has the
same effect as `.tick` (`Queued.stale`).

Each accepted Apply increments the dialog counter (`Queued.dialog_count`).
Only a save request increments the persistence ticket. When reopening a menu
with outstanding callbacks, pass the previous `ticket`, `dialog` and `tick`
to `Queued.system`. They default to zero.

`Queued.request_iff` gives the exact ID and time checks for a confirmation
in a valid state. `Queued.replay_spec` uses `System.audit_runFrom` to extend
the one-step check across any accepted trace. The log recovers the saved
value, pending write, ticket and closure flag. Dialog numbers and receipt
times stay outside that log.

# Diagnose a rejected save event
%%%
tag := "controls-diagnose-a-rejected-save-event"
%%%

Use `inspect` to find the first invalid event. Here the first write fails and the
player retries with a new value. A late acknowledgement for ticket 1 arrives
while ticket 2 is pending.

Import `Gamelib.Interaction.EditSession`.

```lean
namespace ControlsExamples.DiagnoseARejectedSaveEvent
open Gamelib

def menu : EditSession Nat Unit Nat where
  edit := fun _ _ n => some n
  valid := fun n => n ≤ 10

def first : List (EditSession.Event Nat) := [.request 1 8, .failed 1, .request 2 9]
def later : List (EditSession.Event Nat) := [.committed 1 8, .closed]

private def checkResult1 : Bool :=
  match (menu.inspect 5 first).bind (fun r => menu.inspectFrom r first.length later) with
    | .error issue => issue.index == 3 && issue.reason == EditSession.LogIssue.wrongTicket 2 1 &&
        issue.before.pending == some 9 && issue.before.saved == 5
    | .ok _ => false
#guard checkResult1
end ControlsExamples.DiagnoseARejectedSaveEvent
```

Pass the previous record and the number of events already read to `inspectFrom`.
The index is zero-based across chunks. `inspectFrom_append` proves that splitting
the log preserves the result. By `inspect_failure`, every prefix ending before
the reported event passes `audit`, and every prefix containing it fails.

`checkEvent` rejects events after closure first. It then checks whether a write
is pending. A second request or a close must wait, and a reply needs an active
request. Ticket checks precede value checks. A request must change the saved
value and pass validation. A commit must match the pending value.
A log may end with a pending write. The check cannot verify what reached storage.

# Derive focus moves from button positions
%%%
tag := "controls-derive-focus-moves-from-button-positions"
%%%

Three buttons share a row. When the middle button is disabled, pressing right on button 0 skips to button 2. Enabling the middle button changes the same key press to a move to button 1.

Import `Gamelib.Interaction.SpatialFocus`, `Gamelib.Verification.Focus`.

```lean
namespace ControlsExamples.DeriveFocusMovesFromButtonPositions
open Gamelib

def row : Panel Nat Bool Unit Nat where
  viewport := ⟨0,0,120,40⟩
  widgets := (List.range 3).map fun i =>
    { id := i, frame := ⟨40*i,0,40,40⟩
      enabled := fun unlocked => i != 1 || unlocked
      handle := fun _ _ => some i }

def pad := row.directionalPlan (fun _ _ => true) .cone [("left",.west),("right",.east)]
  fun _ i key => if key == "confirm" then some i else none

#guard (pad.moves false).step 0 "right" == some 2
#guard (pad.moves true).step 0 "right" == some 1
#guard (pad.moves true).step 2 "right" == none
#guard (row.focusPaths pad false 0 ["left","right"] [0]).toOption == some [
  ⟨0,.found [],.found []⟩,⟨2,.found ["right"],.found ["left"]⟩]
end ControlsExamples.DeriveFocusMovesFromButtonPositions
```

The first argument to `directionalPlan` sets the focus scope, and `.cone` selects the target. For a dialog, restrict it to the dialog's widget IDs. Both endpoints must be visible, enabled and in scope. For scrolling menus, use the content panel before clipping. Pass a restore function after the activation function if an action changes the focused ID.

Each key points along one of the eight `Analog.Heading` directions. North means decreasing screen y. The search includes centers up to 45 degrees on either side of the heading and excludes coincident centers. It minimizes squared center distance, preserving half-pixel differences. The first declared widget wins a tie. At a corner, two directions can reach the same button.

Use one heading per key for deterministic edges. With repeated bindings, the first direction with a destination wins. Without a destination, the key falls through to activation. For custom routes, supply explicit moves in a `FocusPlan`.

`DirectionalTarget.cone_spec` proves minimum distance or absence of a candidate. `cone_first` proves that the first eligible widget at that distance wins. `directionalMoves_advance` with `cone_advances` proves that a generated move advances along its heading. A reverse key can choose a different neighbor. Check return paths with {ref "controls-find-focus-traps-on-one-screen"}[the focus trap audit].

# Keep rightward focus in the same row
%%%
tag := "controls-beam-focus"
%%%

Press right from the bag in an inventory. The potion is closer to the bag's center than the map is, but the potion sits one row down. The {ref "controls-derive-focus-moves-from-button-positions"}[center cone] includes the potion. Use the selector `.beam` to require vertical overlap and move to the map.

Import `Gamelib.Interaction.BeamFocus`, `Gamelib.Interaction.SpatialFocus`.

```lean
namespace ControlsExamples.BeamFocus
open Gamelib

def bag : Rect := ⟨0, 0, 20, 20⟩
def potion : Rect := ⟨24, 20, 20, 20⟩
def mapSlot : Rect := ⟨60, 0, 40, 20⟩
def inventory : Panel String Unit Unit String where
  viewport := ⟨0, 0, 100, 40⟩
  widgets := [("bag", bag), ("potion", potion), ("map", mapSlot)].map fun (id, frame) =>
    { id, frame, handle := fun _ _ => some id }

def scope (_ : Unit) (_ : String) := true
def pad := inventory.directionalPlan scope .beam [("right", .east)]
  fun _ id key => if key == "confirm" then some id else none

#guard Panel.DirectionalTarget.cone (inventory.focusFrames scope ()) bag .east == some ("potion", potion)
#guard !Analog.Heading.east.inBeam bag potion
#guard Analog.Heading.east.beamGap bag mapSlot == 80
#guard Panel.DirectionalTarget.beam (inventory.focusFrames scope ()) bag .east == some ("map", mapSlot)
#guard (Panel.DirectionalTarget.beam (inventory.focusFrames (fun _ id => id != "map") ()) bag .east).isNone
#guard (pad.moves ()).step "bag" "right" == some "map"
#guard ((pad.moves ()).step "map" "right").isNone
#guard (pad.activate () "map" "right").isNone
#guard pad.activate () "map" "confirm" == some "map"

end ControlsExamples.BeamFocus
```

The potion's top edge meets the bag's bottom edge, so their vertical spans share no height. The map starts 40 pixels beyond the bag's right edge. `beamGap` doubles that projected gap to 80.

For each of the eight headings, both rectangles need positive area. The destination must start at or beyond the source's far edge along the heading. Their projections on the perpendicular axis must overlap by a positive amount. `DirectionalTarget.beam_spec` proves that the selected widget minimizes the projected gap, then center distance. `beam_first` proves that declaration order breaks a tie on both values.

Removing the map from scope leaves no rightward move. The search skips candidates outside the beam and never wraps. A key without a move can still activate the focused item. Here only `confirm` can do that.

# Give a quick slot priority over the nearest item
%%%
tag := "controls-preferred-moves"
%%%

Slot 0 holds the bag. Pressing right normally moves to slot 1. Add a shortcut to quick slot 3, with slot 2 as a backup. If slot 3 is disabled and the dialog excludes slot 2, use the original {ref "controls-beam-focus"}[row navigation].

Import `Gamelib.Interaction.BeamFocus`, `Gamelib.Interaction.Focus.Indexed`, `Gamelib.Interaction.Focus.Priority`.

```lean
namespace ControlsExamples.PreferredMoves
open Gamelib

structure Screen where
  quickEnabled : Bool
  backupInScope : Bool

def bar : Panel Nat Screen Unit Nat where
  viewport := ⟨0, 0, 160, 40⟩
  widgets := (List.range 4).map fun i =>
    { id := i, frame := ⟨40*i, 0, 40, 40⟩
      enabled := fun s => i != 3 || s.quickEnabled
      handle := fun _ _ => some i }

def game : System Screen Nat Nat := ⟨⟨true, true⟩, fun s i => some ⟨s, [i]⟩⟩
def base := bar.directionalPlan (fun s i => i != 2 || s.backupInScope) .beam [("right", .east)]
  fun _ i key => if key == "confirm" then some i else none
def shortcuts (_ : Screen) : Transitions Nat String := [⟨0, "right", 3⟩, ⟨0, "right", 2⟩]
def pad := bar.preferFocusMoves base shortcuts

#guard bar.keyOutcome game base (game.initial, 0) "right" == .move 1
#guard bar.keyOutcome game pad (game.initial, 0) "right" == .move 3
#guard bar.keyOutcome game pad (⟨false, true⟩, 0) "right" == .move 2
#guard (bar.preferredFocusTarget base shortcuts ⟨false, false⟩ 0 "right").isNone
#guard bar.keyOutcome game pad (⟨false, false⟩, 0) "right" == .move 1
#guard bar.keyOutcome game pad (game.initial, 0) "confirm" == .activate 0 0
#guard (pad.moves game.initial).deterministic

def fixed := { base with moves := fun _ => [⟨0, "right", 3⟩] }
def fallback := bar.preferFocusMoves fixed shortcuts
#guard bar.keyOutcome game fallback (⟨false, false⟩, 0) "right" == .error (.blockedMove 3)

def screen := bar.prepareFocus game pad game.initial
#guard screen.keyOutcome 0 "right" == .move 3
#guard screen.keyOutcome 0 "confirm" == .activate 0 0
example (id : Nat) (key : String) :
    screen.step id key = bar.focusStep game pad (game.initial,id) key :=
  bar.prepareFocus_step game pad game.initial id key

def recording := ["right","confirm","unknown","right"]

def stopsAtUnknown : Bool :=
  match bar.replayFocus game pad (game.initial,0) recording with
  | .error failure =>
    failure.index == 2 && failure.key == "unknown" && failure.issue == .unbound &&
    failure.before.state.2 == 3 && failure.before.signals == [3]
  | .ok _ => false

#guard stopsAtUnknown

end ControlsExamples.PreferredMoves
```

To test several keys on the same screen, bind {name Gamelib.Panel.prepareFocus}`prepareFocus`
once. Both probes above start at slot 0. {name Gamelib.Panel.FocusIndex.keyOutcome}`keyOutcome`
distinguishes moves from activations. {name Gamelib.Panel.FocusIndex.step}`step` also
returns the new state and signals on success. {name Gamelib.Panel.prepareFocus_step}`prepareFocus_step`
proves agreement with the original controller step. Prepare a fresh index
when the game state, panel or bindings change.

To follow a sequence, use {name Gamelib.Panel.replayFocus}`replayFocus`. The first key moves
to slot 3. Confirming emits signal 3. The unknown key stops replay at index 2
and the last key never runs. The {name Gamelib.FocusFailure}`FocusFailure`
report includes the state, focus and signals just before rejection.
{name Gamelib.Panel.replayFocus_error_iff}`replayFocus_error_iff` characterizes that prefix.

With `Focus.Indexed`, compiled replay reuses the movement table until activation. The next key
then builds an index for the resulting state, even if the action emitted no
signals. An empty recording leaves the start
untouched. Use {name Gamelib.Panel.controller}`controller` to validate the setup.

The plan rebuilds its sets of live widgets and shortcuts each time it computes the moves for a screen.

For each source and key, {name Gamelib.Panel.preferredFocusTarget}`preferredFocusTarget` returns the first shortcut whose endpoints both belong to the original focus scope. That shortcut takes priority over the original move or activation. If the lookup returns `none`, {name Gamelib.Panel.preferFocusMoves_step}`preferFocusMoves_step` guarantees the original key outcome, including a blocked move.

{name Gamelib.Panel.preferFocusMoves_deterministic}`preferFocusMoves_deterministic` proves that a deterministic movement table stays deterministic even when shortcuts compete.

The player prefers slot 2 over the designer's first choice, slot 3. Apply the player's shortcut last. If the dialog excludes slot 2, right moves to slot 3. If slot 3 is also disabled, right moves to slot 1.

Continue in the same file.

```lean
namespace ControlsExamples.PreferredMoves
open Gamelib

def player (_ : Screen) : Transitions Nat String := [⟨0, "right", 2⟩]
def custom := bar.preferFocusMoves pad player

#guard bar.keyOutcome game custom (game.initial, 0) "right" == .move 2
#guard bar.keyOutcome game custom (⟨true, false⟩, 0) "right" == .move 3
#guard bar.keyOutcome game custom (⟨false, false⟩, 0) "right" == .move 1

example : bar.preferFocusMoves base (fun s => player s ++ shortcuts s) = custom :=
  bar.preferFocusMoves_append base player shortcuts

end ControlsExamples.PreferredMoves
```

To combine the lists in one call, put the player's shortcuts first. {name Gamelib.Panel.preferFocusMoves_append}`preferFocusMoves_append` proves that applying `player s ++ shortcuts s` to the base plan produces the same plan as applying the two layers above.

# Keep direction keys from activating a button
%%%
tag := "controls-reserve-navigation"
%%%

A menu accepts any key to confirm a choice. Pressing right twice moves to the last button and then confirms it. Reserve right to let the player hold the key at the edge without making a choice.

Import `Gamelib.Interaction.SpatialFocus`, `Gamelib.Interaction.Focus.Navigation`.

```lean
namespace ControlsExamples.ReserveNavigation
open Gamelib

def row : Panel Nat Unit Unit Nat where
  viewport := ⟨0,0,80,40⟩
  widgets := [0,1].map fun i =>
    { id := i, frame := ⟨40*i,0,40,40⟩, handle := fun _ _ => some i }

def game : System Unit Nat Nat := ⟨(),fun _ i => some ⟨(),[i]⟩⟩
def pad := row.directionalPlan (fun _ _ => true) .cone [("right",.east)] fun _ i _ => some i
def safe := row.reserveNavigation pad (fun _ => ["right"])

def play (plan : FocusPlan Nat Unit String Nat) (keys : List String) := do
  let ui ← (row.controller game plan 0).toOption
  let out ← ui.runFrom ui.initial keys
  return (out.state.2,out.signals)

#guard play pad ["right","right"] == some (1,[1])
#guard play safe ["right","right"] == some (1,[])
#guard play safe ["right","right","confirm"] == some (1,[1])
end ControlsExamples.ReserveNavigation
```

{name Gamelib.Panel.reserveNavigation}`Panel.reserveNavigation` takes a function from screen state to reserved keys. It adds a self-loop for each missing key at each live widget. The controller accepts the key, so a required-key check can pass even when focus stays put. An existing move to a disabled widget still reports `blockedMove`.

{name Gamelib.Panel.reserveNavigation_run}`Panel.reserveNavigation_run` proves that any successful recording made entirely of keys reserved on the starting screen preserves game state and emits no signals. Use {ref "controls-find-focus-traps-on-one-screen"}[the focus path check] to test whether those keys reach a particular widget.

For a custom transition table, append self-loops after the movement bindings. The first matching row wins. A duplicate key still fails the determinism check, even if replay always takes the first row.

Import `Gamelib.Space.Transitions`.

```lean
namespace ControlsExamples.NavigationFallback
open Gamelib

def moves : Transitions Nat String := [⟨0,"right",1⟩]
def fallback := Transitions.selfLoops [(0,"right"),(1,"right")]
def table : Transitions Nat String := moves ++ fallback

#guard table.step 0 "right" == some 1
#guard table.step 1 "right" == some 1
#guard table.step 1 "confirm" == none
#guard !table.deterministic
end ControlsExamples.NavigationFallback
```

Use `Panel.reserveNavigation` to add only missing moves and avoid introducing duplicate keys.

# Replay a recording without boundary presses
%%%
tag := "controls-strip-boundary"
%%%

A player presses Back on the main screen, clicks Settings and presses Back twice more. The main screen reserves Back. The dialog uses it to close. To replay the recording on the original controller, keep only the second of the three Back presses.

Import `Gamelib.Interaction.Focus.Boundary`.

```lean
namespace ControlsExamples.StripBoundary
open Gamelib

def panel : Panel Nat Bool Unit Bool where
  viewport := ⟨0,0,40,30⟩
  widgets := [{id := 0, frame := ⟨0,0,40,30⟩, handle := fun _ _ => some true}]

def game : System Bool Bool String :=
  ⟨false,fun _ showDialog => some ⟨showDialog,[if showDialog then "open" else "close"]⟩⟩

def plan : FocusPlan Nat Bool String Bool where
  moves _ := []
  activate _ _ key := if key == "back" then some false else none

def keys (dialog : Bool) := if dialog then [] else ["back"]
abbrev Event := PanelInput String Unit
def settings : Event := .click ⟨(),(),(10,10)⟩
def recording : List Event := [.key "back",settings,.key "back",.key "back"]
def trim := panel.stripBoundary game plan keys (false,0)

#guard trim recording == [settings,.key "back"]
#guard trim [.key "back",.key "unknown",.key "back"] == [.key "unknown",.key "back"]

def play (pad : FocusPlan Nat Bool String Bool) (path : List Event) := do
  let ui ← (panel.mixedController game pad 0).toOption
  let out ← ui.replay path
  return (out.state,out.signals)

#guard play (panel.reserveNavigation plan keys) recording == some ((false,0),["open","close"])
#guard play plan (trim recording) == some ((false,0),["open","close"])
end ControlsExamples.StripBoundary
```

Pass the original plan and the same key policy used by {ref "controls-reserve-navigation"}[the guarded controller]. {name Gamelib.Panel.stripBoundary}`Panel.stripBoundary` keeps clicks and explicit self-loops. It stops filtering at the first rejected input and keeps the rest of the recording for diagnosis. Input indices can shift.

{name Gamelib.Panel.stripBoundary_replay}`Panel.stripBoundary_replay` proves that both runs reject or return the same game state, focus and ordered signals from the same starting pair. {name Gamelib.Panel.stripBoundary_idempotent}`Panel.stripBoundary_idempotent` proves that a second pass removes nothing further.

# Wrap focus at the end of a row
%%%
tag := "controls-wrap-focus"
%%%

A single button cycles through three tabs. When the middle tab is locked, two presses take the player from tab 0 to tab 2 and back.

Import `Gamelib.Interaction.SpatialFocus`, `Gamelib.Verification.Focus`.

```lean
namespace ControlsExamples.WrapFocus
open Gamelib

def tabs : Panel Nat Bool Unit Nat where
  viewport := ⟨0,0,120,40⟩
  widgets := [2,0,1].map fun i =>
    { id := i, frame := ⟨40*i,0,40,40⟩
      enabled := fun unlocked => i != 1 || unlocked
      handle := fun _ _ => some i }

def cycle := tabs.directionalPlan (fun _ _ => true) .wrapped [("next",.east)]
  fun _ _ _ => none

#guard (cycle.moves true).step 0 "next" == some 1
#guard (cycle.moves false).step 0 "next" == some 2
#guard (cycle.moves false).step 2 "next" == some 0
#guard (tabs.focusPaths cycle false 0 ["next"] [0]).toOption.map List.length == some 2

def directions : List (String × Analog.Heading) := [("next",.east),("prev",.west)]
def pad := tabs.directionalPlan (fun _ _ => true) .wrapped directions fun _ i _ => some i

example {E : Type} (game : System Bool Nat E) (ui : System (Bool × Nat) String E)
    (built : tabs.controller game pad 0 = .ok ui) :
    ui.runFrom (false,2) ["next","prev"] = some ⟨(false,2),[]⟩ := by
  apply tabs.wrapped_roundTrip (fun _ _ => true) false game directions
    (fun _ i _ => some i) (fun _ i _ _ => i) built
    (d := .east) (j := 0) (src := ⟨80,0,40,40⟩) (dst := ⟨0,0,40,40⟩)
  all_goals decide
end ControlsExamples.WrapFocus
```

{name Gamelib.Panel.DirectionalTarget.wrapped}`DirectionalTarget.wrapped` follows exact center lines along rows, columns or 45-degree diagonals. Even a half-pixel offset moves a button off the line. Hidden, disabled and out-of-scope buttons drop out of the cycle. If only one center remains, the binding contributes no edge and the key can still activate the widget.

The first declared widget wins a tie at the destination. {name Gamelib.Panel.DirectionalTarget.wrapped_reverse}`DirectionalTarget.wrapped_reverse` proves that the opposite heading returns to the source on the same screen when the source has a unique eligible center. The controller rejects duplicate widget IDs when it builds the input system.

The second example binds both direction keys to activation as a fallback. {name Gamelib.Panel.directionalPlan_step}`Panel.directionalPlan_step` proves that a move with a destination takes priority. {name Gamelib.Panel.wrapped_roundTrip}`Panel.wrapped_roundTrip` proves that replaying both keys restores the original state and focus with no signals. The proof requires unique keys. If two headings share a key, an earlier binding can redirect the return move.

# Check opposite direction keys
%%%
tag := "controls-check-opposite-direction-keys"
%%%

Pressing right on button 0 reaches button 1. Opening a details section reveals button 2 below the row. Button 2 lies outside the rightward cone from 0, but it lies closer than 0 in the leftward cone from 1. Pressing left now lands on 2. The player can still return to 0 by pressing up, so an exit path check alone misses the change.

Import `Gamelib.Interaction.SpatialFocus`, `Gamelib.Verification.Focus`.

```lean
namespace ControlsExamples.CheckOppositeDirectionKeys
open Gamelib

def details : Panel Nat Bool Unit Unit where
  viewport := ⟨0,0,16,10⟩
  widgets := [(0,0,0),(1,12,0),(2,4,6)].map fun (i,x,y) =>
    { id := i, frame := ⟨x,y,4,4⟩
      visible := fun expanded => i != 2 || expanded
      handle := fun _ _ => none }

def arrows := details.directionalPlan (fun _ _ => true) .cone
  [("right",.east),("left",.west),("up",.north)]
  fun _ _ key => if key == "expand" then some () else none

def game : System Bool Unit Unit := ⟨false,fun _ _ => some ⟨true,[]⟩⟩
def pairs := [("right","left")]

#guard details.focusReturnIssue arrows false 0 pairs == none
#guard details.focusReturnIssue arrows true 0 pairs ==
  some ⟨"right","left",1,.redirected 2⟩
#guard (arrows.moves true).step 2 "up" == some 0
private def checkResult1 : Bool :=
  match details.controller game arrows 0 with
    | .error _ => false
    | .ok ui =>
      let keys := ["expand","right","left","up"]
      details.findFocusReturnIssue arrows ui keys pairs 0 == .cutoff &&
      details.findFocusReturnIssue arrows ui keys pairs 1 == .found ["expand"]
#guard checkResult1
end ControlsExamples.CheckOppositeDirectionKeys
```

Use the controller built from the same panel and plan. The result gives the shortest setup sequence. Replay it and call `focusReturnIssue` at the resulting screen and widget to get the first failing pair, the outward destination and the reason. The depth limit and available keys apply to the setup only. Supply the key pairs separately, in both orders if both matter.

The check skips forward keys that fail to move focus. A reverse key can be unbound, request an activation, target a blocked widget or move to another widget. An activation request counts even if the game rejects the action. A missing movement at the edge of a menu can cause this fallback.

If the check passes and the first key moves focus away, `focusReturn_replay` proves that pressing both keys restores the original widget and game state without emitting signals. `findFocusReturnIssue_spec` proves shortest setup length for a hit. An unreachable result excludes failures after any setup using the supplied keys. A cutoff excludes them only through the limit. An invalid certificate leaves the check undecided.

# Find focus traps on one screen
%%%
tag := "controls-find-focus-traps-on-one-screen"
%%%

Widget 0 closes a menu. A player can move right from 0 to 1, but needs a second key to move back. Check both directions with the keys available on each device.

Import `Gamelib.Verification.Focus`.

```lean
namespace ControlsExamples.FindFocusTrapsOnOneScreen
open Gamelib

def bar : Panel Nat Unit Unit Unit where
  viewport := ⟨0,0,80,40⟩
  widgets := (List.range 2).map fun i =>
    { id := i, frame := ⟨40*i,0,40,40⟩, handle := fun _ _ => none }

def arrows : FocusPlan Nat Unit String Unit where
  moves _ := [⟨0,"right",1⟩,⟨1,"left",0⟩]
  activate _ _ _ := none

#guard (bar.focusPaths arrows () 0 ["right"] [0]).toOption == some [
  ⟨0,.found [],.found []⟩,⟨1,.found ["right"],.unreachable⟩]
#guard (bar.focusPaths arrows () 0 ["right","left"] [0]).toOption == some [
  ⟨0,.found [],.found []⟩,⟨1,.found ["right"],.found ["left"]⟩]
end ControlsExamples.FindFocusTrapsOnOneScreen
```

`Panel.focusPaths` returns one row per visible, enabled widget in scope. Each row gives the widget ID, the shortest path from the start (`enter`) and the shortest path from the widget to any exit (`leave`). A reachable widget with `leave = .unreachable` traps focus. An empty path means the widget already meets the goal. An invalid panel or unavailable start returns an error.

The search follows the first matching move for each key. A move outside the scope fails even when a later entry for that key would succeed. Only listed keys can move focus. Exit IDs outside the scope cannot count as destinations. Reaching an exit does not activate it. Use `Panel.controller` to check actions that change screens. Call {ref "planning-check-for-a-way-back-without-a-purchase"}[`System.recoveryWith`] on that controller to require a return without purchases or other forbidden effects.

`focusPaths_spec` proves coverage of the scope and the route guarantees in both directions. A cutoff excludes paths through the scope size. An invalid certificate leaves the result undecided. `movement_replay` proves that movement paths replay on the matching controller with unchanged game state and no emitted events.

# Check focus inside a dialog
%%%
tag := "controls-dialog-focus-audit"
%%%

A dialog covers widget 1. The player starts on widget 0 and must reach the close button at widget 2. The first binding for right points to the covered widget. A second binding for right points to the close button.

Import `Gamelib.Verification.Focus.Audit`.

```lean
namespace ControlsExamples.DialogFocusAudit
open Gamelib

def menu : Panel Nat Unit Unit Unit where
  viewport := ⟨0,0,120,40⟩
  widgets := (List.range 3).map fun i =>
    {id := i, frame := ⟨40*i,0,40,40⟩, handle := fun _ _ => none}

def dialog : FocusPlan Nat Unit String Unit where
  moves _ := [⟨0,"right",1⟩,⟨0,"right",2⟩,⟨0,"tab",2⟩]
  activate _ _ _ := none
  inScope _ i := i != 1

def inspectKeys (keys : List String) :=
  (menu.focusPlanAudit dialog () 0 keys [2]).toOption.map fun report =>
    (report.unreachable, report.stranded)

#guard inspectKeys ["right"] == some ([2],[0])
#guard inspectKeys ["right","tab"] == some ([],[])
def blockedStart := menu.focusPlanAudit dialog () 1 ["tab"] [2] matches .error (.unavailable 1)
#guard blockedStart
end ControlsExamples.DialogFocusAudit
```

The blocked binding consumes right. With that key alone, widget 2 is unreachable and widget 0 has no route to an exit. Tab supplies the missing route. The audit checks movement only. Reaching the close button does not press it.

`focusPlanAudit_spec` relates both lists to finite movement replays of any length. The collision list counts duplicate bindings among the retained rows. Use `Transitions.deterministic` on the original table to detect duplicates even when the first destination lies outside the dialog. For shortest key sequences, use {ref "controls-find-focus-traps-on-one-screen"}[`focusPaths`].

# Reproduce a focus trap
%%%
tag := "controls-reproduce-focus-trap"
%%%

Widget 0 closes the menu. Right moves into a pair of tabs and then cycles between them. A keyboard can return with Back. A controller with only Right cannot.

Import `Gamelib.Verification.Focus.Trap`.

```lean
namespace ControlsExamples.TabTrap
open Gamelib

def tabs : Panel Nat Unit Unit Unit where
  viewport := ⟨0,0,120,40⟩
  widgets := (List.range 3).map fun i =>
    {id := i, frame := ⟨40*i,0,40,40⟩, handle := fun _ _ => none}

def plan : FocusPlan Nat Unit String Unit where
  moves _ := [⟨0,"right",1⟩,⟨1,"right",2⟩,⟨2,"right",1⟩,⟨2,"back",0⟩]
  activate _ _ _ := none

def trap (start : Nat) (keys : List String) (limit : Nat) :=
  (tabs.diagnoseFocusTrap plan () start keys [0] limit).toOption

#guard trap 0 ["right"] 0 == some .cutoff
#guard trap 0 ["right"] 1 == some (.found ["right"] 1 [1,2])
#guard trap 1 ["right"] 0 == some (.found [] 1 [1,2])
#guard trap 0 ["right","back"] 0 == some .unreachable
end ControlsExamples.TabTrap
```

The input limit applies to entering a trap. Escape checks cover all finite continuations. The controller needs one press to enter widget 1. From there, only widgets 1 and 2 remain reachable. Starting inside the trap gives an empty recording.

`diagnoseFocusTrap_spec` proves that a reported recording is shortest. Ties follow movement table order. A cutoff excludes traps through the inclusive limit. An unreachable result excludes them at every depth. An invalid certificate leaves the question open. `diagnoseFocusTrap_found` identifies the replay endpoint and the remaining widgets. For traps on other branches, see the {ref "controls-dialog-focus-audit"}[full audit].

# Repair a focus trap within a budget
%%%
tag := "controls-repair-focus"
%%%

Right cycles between two tabs. Confirm activates tab 1. Assigning Confirm to a return move would hide that action, so the only eligible proposal uses Back on tab 2.

Import `Gamelib.Verification.Focus.Repair`.

```lean
namespace ControlsExamples.TabRepair
open Gamelib

def tabs : Panel Nat Unit Unit Unit where
  viewport := ⟨0,0,120,40⟩
  widgets := (List.range 3).map fun i =>
    {id := i, frame := ⟨40*i,0,40,40⟩, handle := fun _ _ => none}

def plan : FocusPlan Nat Unit String Unit where
  moves _ := [⟨0,"right",1⟩,⟨1,"right",2⟩,⟨2,"right",1⟩]
  activate _ i key := if i == 1 && key == "confirm" then some () else none

def keys := ["right","confirm","back"]
def proposals : Transitions Nat String := [⟨1,"confirm",0⟩,⟨2,"back",0⟩]
def repair := tabs.repairFocus? plan () 0 keys [0] proposals
  (fun e => if e.action == "back" then 3 else 1)

def overBudget := repair 2 matches .ok none
def addsBack := repair 3 matches .ok (some [⟨2,"back",0⟩])
#guard overBudget
#guard addsBack

def returnsToExit := match repair 3 with
  | .ok (some rows) =>
    let fixed := tabs.addFocusMoves plan () keys rows
    (fixed.moves ()).follow 1 ["right","back"] == some 0
  | _ => false
#guard returnsToExit
end ControlsExamples.TabRepair
```

Supply a short list of candidate moves. Search can take exponential time. Each move needs two live widgets and a device key free at the source. A blocked move still reserves its key. Selected moves cannot compete for a key at the same source.

An invalid panel or unavailable start returns an error. Expect `.ok (some [])` when every reachable widget already has a route to an exit. A result of `.ok none` rules out every affordable subsequence. Ties favor skipping the earliest differing proposal.

After validating the panel and start, the search skips enumeration if neither the start nor any original or eligible destination appears in the exit list. Use `repairFocus_empty_iff` to relate an empty result to the original audit. With a valid starting table, `repairFocus_none_iff` rules out all repairs within budget when the result is `.ok none`.

`repairFocus_spec` proves minimal cost. `IsFocusRepair.escape` covers every widget reachable after the change, including newly reachable widgets. `addFocusMoves_replay` preserves the final screen, focus and ordered events of every successful keyboard recording.

# Check whether a device can perform every action
%%%
tag := "controls-check-whether-a-device-can-perform-every-action"
%%%

A player can reach both buttons from the opening focus. A controller without a left key strands the player on button 1. The action on button 0 still works from the opening focus, so checking the opening alone misses the problem.

Import `Gamelib.Verification.Activation.Path`.

```lean
namespace ControlsExamples.CheckWhetherADeviceCanPerformEveryAction
open Gamelib

def bar : Panel Nat Unit Unit Nat where
  viewport := ⟨0,0,80,40⟩
  widgets := (List.range 2).map fun i =>
    {id := i, frame := ⟨40*i,0,40,40⟩, handle := fun _ _ => none}

def game : System Unit Nat Nat where
  initial := ()
  step _ a := if a < 2 then some ⟨(),[a]⟩ else none

def pad : FocusPlan Nat Unit String Nat where
  moves _ := [⟨0,"right",1⟩,⟨1,"left",0⟩]
  activate _ i k := if k == "ok" then some i else none

def required (_ : Unit) := [0,1]
def keys := ["right","ok"]

#guard bar.activationPath game pad keys () 0 1 == .found ["right","ok"]
#guard bar.activationPath game pad keys () 1 0 == .unreachable
#guard bar.activationGap? game pad keys required ((),1) == some (0,.unreachable)

def check (device : List String) :=
  (bar.controller game pad 0).toOption.map fun ui =>
    bar.auditActions game pad device required ui 2

#guard check keys == some (.found ["right"])
#guard check ("left" :: keys) == some .unreachable
end ControlsExamples.CheckWhetherADeviceCanPerformEveryAction
```

Build the controller with the same panel, game and plan used for the audit. Handle any controller setup error first. The example maps setup errors to `none`. Supply the actions the player needs at each game state. For a {ref "text-check-branching-dialogue"}[dialogue menu], map each visible reply ID to `.choose`, request `.advance` on lines and return an empty list at endings. Keep a live focus target on the ending screen so the last activation can restore focus.

- `activationPath` searches for a shortest sequence of moves followed by one activation. The last key counts toward the length. Movement takes precedence over activation. The game must accept the action and the restored focus must be in scope.
- `auditActions` searches for a shortest sequence of device keys that reaches a focus position with an unresolved action. Its depth limit counts the keys before the access check. Replay the path on the controller and pass the resulting state to `activationGap?` to inspect the first unresolved action.
- An inner `.unreachable` proves that the action cannot be performed by navigation and a single activation. An outer `.unreachable` proves that every required action has a route from every focus position reachable with the supplied keys. A cutoff or invalid certificate on the inner search leaves that action undecided.

`activationPath_spec` proves minimality. `Activates.replay` links a route to the matching controller and preserves the game step's events. `auditActions_replay` applies that guarantee after any successful device prefix. When the required list covers every legal action, `auditActions_trace` proves that each game trace has a device trace with the same final game state and event sequence.

# Limit key presses to resume play
%%%
tag := "controls-activation-budget"
%%%

Players must be able to resume from any position in the pause menu in at most two presses. The menu opens on Resume at position 0. Move right twice and the return trip takes two Left presses plus Enter. Add Escape as a shortcut and check the same budget again.

Import `Gamelib.Verification.Activation.Budget`.

```lean
namespace ControlsExamples.ResumeBudget
open Gamelib

def menu : Panel Nat Unit Unit String where
  viewport := ⟨0,0,120,40⟩
  widgets := (List.range 3).map fun i =>
    {id := i, frame := ⟨40*i,0,40,40⟩, handle := fun _ _ => none}

def game : System Unit String String where
  initial := ()
  step _ action := if action == "resume" then some ⟨(),["unpause"]⟩ else none

def plan (shortcut : Bool) : FocusPlan Nat Unit String String where
  moves _ := [⟨0,"Right",1⟩,⟨1,"Right",2⟩,⟨1,"Left",0⟩,⟨2,"Left",1⟩]
  activate _ i key :=
    if (i == 0 && key == "Enter") || (shortcut && key == "Escape") then some "resume" else none

def check (shortcut : Bool) (depth : Nat) :=
  let keys := ["Right","Left","Enter","Escape"]
  (menu.diagnoseActivationBudget game (plan shortcut) 0 keys (fun _ => [("resume",2)]) depth).toOption

#guard check false 1 == some .cutoff
#guard check false 2 ==
  some (.found ["Right","Right"] ((),2) ⟨"resume",2,.found ["Left","Left","Enter"]⟩)
#guard check true 3 == some .unreachable
end ControlsExamples.ResumeBudget
```

The outer route counts setup presses from the opening position. The inner route starts at the reported position and includes the final activation. {name Gamelib.Panel.activationBudgetIssue_over}`activationBudgetIssue_over` proves that no shorter alternative fits the budget when the inner route exceeds it.

An inner `.unreachable` means the player cannot activate that action by moving focus and pressing one activation key. An outer `.unreachable` means all required actions fit their budgets after every reachable setup with these keys. A cutoff at depth 1 leaves position 2 unchecked.

Use {name Gamelib.Panel.activationBudgetIssue?}`activationBudgetIssue?` for one focus position. {name Gamelib.Panel.diagnoseActivationBudget}`diagnoseActivationBudget` checks requirements in list order at each position. It reports a setup error before searching if the panel or opening focus is invalid. The example converts that error to `none`. The game here models only the pause menu and its unpause signal.

# Minimize presses for a sequence of actions
%%%
tag := "controls-minimize-presses-for-a-sequence-of-actions"
%%%

A shortcut can leave focus far from the next action. Here “open” at widget 0 restores focus to widget 2. Moving right first keeps focus on widget 1, where “run” works.

Import `Gamelib.Verification.Activation.Path`, `Gamelib.Verification.Activation.Sequence`.

```lean
namespace ControlsExamples.MinimizePressesForASequenceOfActions
open Gamelib

def game : System Unit String Unit := ⟨(),fun _ _ => some ⟨(),[]⟩⟩
def bar : Panel Nat Unit Unit String where
  viewport := ⟨0,0,90,30⟩
  widgets := (List.range 3).map fun i =>
    {id := i,frame := ⟨30*i,0,30,30⟩,handle := fun _ _ => none}

def pad : FocusPlan Nat Unit String String where
  moves _ := [⟨2,"right",0⟩,⟨0,"right",1⟩]
  activate _ i k :=
    if k == "open" && i != 2 then some "open"
    else if k == "run" && i == 1 then some "run" else none
  restore _ i _ _ := if i == 0 then 2 else i

def keys := ["open","run","right"]
#guard bar.activationPath game pad keys () 0 "open" == .found ["open"]
#guard (bar.actionSequence game pad 0 keys ["open","run"] 4).toOption ==
  some (.found ["right","open","run"])
#guard ((bar.actionLog game pad 0).replay ["open","right","right","run"]).map
  (·.signals) == some ["open","run"]
end ControlsExamples.MinimizePressesForASequenceOfActions
```

`actionSequence` validates the panel and initial focus before searching. The limit counts all key presses. `actionLog` records accepted actions in order and omits focus moves. Two actions can have identical game effects and still count as different inputs.

`actionSequence_spec` proves the {ref "verification-reproduce-an-exact-event-sequence"}[exact sequence search] minimizes the total number of presses. `actionLog_endpoint` proves that recording preserves rejected inputs and the final focus and game state. `actionSequence_replay` proves that the matching controller reproduces the requested game trace's final state and events. Use {ref "controls-check-whether-a-device-can-perform-every-action"}[the device audit] to check access from every reachable focus position.

To {ref "verification-diagnose-a-recording-that-fails-to-replay"}[diagnose a failed sequence], validate the controller and call `(bar.actionLog game pad 0).diagnoseSignals ["open","run"] ["open","run"] 4 (fun _ => true)`. Without the right key, this returns `.blocked 1 ["open"]`. The count refers to game actions. The path contains device keys.

# Follow controller focus across screens
%%%
tag := "controls-follow-controller-focus-across-screens"
%%%

This menu keeps the background button visible while a dialog is open. The confirm key toggles the dialog. Opening it must move focus from widget 0 to widget 1. Closing it must restore focus to widget 0.

Import `Gamelib.Verification.Activation.Keys`, `Gamelib.Interaction.Focus.Replay`.

```lean
namespace ControlsExamples.FollowControllerFocusAcrossScreens
open Gamelib

def menu : Panel Nat Bool Unit Bool where
  viewport := ⟨0,0,80,40⟩
  widgets := [
    { id := 0, frame := ⟨0,0,80,40⟩, handle := fun _ _ => none },
    { id := 1, frame := ⟨0,0,80,40⟩, visible := id, handle := fun _ _ => none }]

def dialog : Gamelib.System Bool Bool Bool :=
  ⟨false,fun _ showDialog => some ⟨showDialog,[showDialog]⟩⟩

def keys : FocusPlan Nat Bool Unit Bool where
  moves := fun _ => []
  activate := fun shown _ _ => some (!shown)
  inScope := fun shown i => !shown || i == 1
  restore := fun _ _ _ shown => if shown then 1 else 0

private def checkResult1 : Bool :=
  match menu.controller dialog keys 0 with
    | .ok ui => (ui.replay [(),()]).any fun out =>
        out.state == (false,0) && out.signals == [true,false]
    | .error _ => false
#guard checkResult1

def stale := {keys with restore := fun _ i _ _ => i}
private def checkResult2 : Bool :=
  match menu.focusStep dialog stale (false,0) () with
    | .error (.lostFocus 0) => true
    | _ => false
#guard checkResult2

def confirm (_ : Bool) (_ : Nat) : List Unit := [()]
def badClose := {keys with restore := fun _ _ _ _ => 1}

#guard (menu.diagnoseRequiredKeys dialog stale 0 [] confirm 0).toOption ==
  some (.found [] (false,0) ((),.lostFocus 0))
#guard (menu.diagnoseRequiredKeys dialog badClose 0 [()] confirm 0).toOption == some .cutoff
#guard (menu.diagnoseRequiredKeys dialog badClose 0 [()] confirm 1).toOption ==
  some (.found [()] (true,1) ((),.lostFocus 1))
#guard (menu.diagnoseRequiredKeys dialog keys 0 [()] confirm 2).toOption == some .unreachable
def blockedStart := menu.diagnoseRequiredKeys dialog keys 1 [()] confirm 2 matches .error (.unavailable 1)
#guard blockedStart
end ControlsExamples.FollowControllerFocusAcrossScreens
```

Choose the key type independently of the pointer control type. The controller checks panel validity and initial focus. Each key follows the first matching movement edge. A blocked move prevents fallback to later edges or activation. Without a move, the key can trigger a game action. By default focus stays on the same widget. Use `restore` to choose a new target in the resulting state.

`Panel.controller_reachable` proves that each reachable controller state pairs a reachable game state with a visible, enabled widget inside the focus scope. `Panel.controller_replay` relates successful key sequences to game actions with the same final game state and ordered events.

{name Gamelib.Panel.diagnoseRequiredKeys}`Panel.diagnoseRequiredKeys` returns a shortest setup, the screen and focused widget it reaches, the failing key and the reason. The stale plan fails on the first press, so the setup is empty. The second plan opens the dialog correctly but leaves focus on hidden widget 1 when closing it. One setup press reaches that fault.

The limit counts successful setup presses. The required keys are checked independently from the same position and may include keys outside the setup list. {name Gamelib.Panel.firstKeyIssue}`Panel.firstKeyIssue` checks a known position and returns the first failure in requirement order. Invalid panels and unavailable starting widgets return an outer error before the search runs.

{name Gamelib.Panel.diagnoseRequiredKeys_clear}`Panel.diagnoseRequiredKeys_clear` proves that every required press succeeds after any accepted setup covered by the search result. A successful press can still trigger the wrong action. Use {name Gamelib.Panel.actionSequence}`Panel.actionSequence` to check a specific sequence of game actions.

# Detect a key that succeeds with the wrong action
%%%
tag := "controls-key-outcomes"
%%%

A sound preview panel has two buttons. Pressing right moves focus to the second button. Confirm should preview the music there, but the binding still selects the first button's chime. Both previews leave the same screen open. The game model emits no events, so comparing final states and event lists would miss the swap.

Import `Gamelib.Verification.Activation.Keys`.

```lean
namespace ControlsExamples.PreviewKeys
open Gamelib

def preview : Gamelib.System Unit String Unit :=
  ⟨(),fun _ _ => some ⟨(),[]⟩⟩

def panel : Panel Nat Unit Unit String where
  viewport := ⟨0,0,100,30⟩
  widgets := [0,1].map fun i =>
    {id := i, frame := ⟨50*i,0,50,30⟩, handle := fun _ _ => none}

def plan (fixed : Bool) : FocusPlan Nat Unit String String where
  moves _ := [⟨0,"right",1⟩]
  activate _ i key :=
    if key == "confirm" then some (if fixed && i == 1 then "music" else "chime")
    else none

def expected (_ : Unit) (i : Nat) : List (String × KeyOutcome Nat String) :=
  if i == 0 then [("right",.move 1),("confirm",.activate "chime" 0)]
  else [("right",.error .unbound),("confirm",.activate "music" 1)]

def audit (fixed : Bool) (limit : Nat) :=
  panel.diagnoseKeyMismatch preview (plan fixed) expected 0 ["right"] limit

#guard (audit false 0).toOption == some .cutoff
#guard (audit false 1).toOption ==
  some (.found ["right"] ((),1) ⟨"confirm",.activate "music" 1,.activate "chime" 1⟩)
#guard (audit true 2).toOption == some .unreachable

-- The binding now selects music. Check which cues the game requests.
def sound (silent : Bool) : Gamelib.System Unit String String :=
  ⟨(),fun _ a => some ⟨(),if silent && a == "music" then [] else [a]⟩⟩

def cues (_ : Unit) (i : Nat) : List (String × KeyOutcome Nat (String × List String)) :=
  let a := if i == 0 then "chime" else "music"
  [("confirm",.activate (a,[a]) i)]

def checkSound (silent : Bool) :=
  panel.diagnoseKeyMismatchBy (sound silent) (plan true)
    (fun a out => (a,out.signals)) cues 0 ["right"] 1

#guard (checkSound true).toOption == some (.found ["right"] ((),1)
  ⟨"confirm",.activate ("music",["music"]) 1,.activate ("music",[]) 1⟩)
#guard (checkSound false).toOption == some .unreachable
end ControlsExamples.PreviewKeys
```

{name Gamelib.Panel.diagnoseKeyMismatch}`Panel.diagnoseKeyMismatch` counts the right press as setup. It checks confirm at the destination even though confirm is absent from the setup list. The report gives the key, expected response and actual response in that order. Invalid layouts and unavailable starting widgets return a controller error before search.

{name Gamelib.Panel.firstKeyMismatch}`Panel.firstKeyMismatch` checks expectations in order from the same focus position. Use `.move` for a focus destination, `.activate` for an action and its restored focus, and `.error` when a specific rejection is intentional. A movement binding takes priority over activation.

{name Gamelib.Panel.keyOutcome_sound}`Panel.keyOutcome_sound` relates each response to the game and focus steps. {name Gamelib.Panel.diagnoseKeyMismatch_clear}`Panel.diagnoseKeyMismatch_clear` covers listed expectations after accepted setups within the certified bound.

With the binding fixed, the silent game accepts the music action but emits no cue. {name Gamelib.Panel.diagnoseKeyMismatchBy}`Panel.diagnoseKeyMismatchBy` compares the action and its ordered signals together. The callback sees only the final press. Include `out.state` to check a setting change, or select one field to ignore unrelated changes.

The model checks cue requests. To check playback, supply a recording to a {ref "audio-check-feedback-on-accepted-and-rejected-inputs"}[feedback check].

# Compare a confirm key with a click on the focused button
%%%
tag := "controls-input-parity"
%%%

The ticket kiosk sells day and weekend passes. After moving right, confirm buys a weekend pass but a click on the same button buys a day pass. Both actions end the sale and request the same chime.

Import `Gamelib.Verification.InputParity`.

```lean
namespace ControlsExamples.Kiosk
open Gamelib

def kiosk : Gamelib.System Bool String String :=
  ⟨false,fun closed _ => if closed then none else some ⟨true,["chime"]⟩⟩

def buttons (fixed : Bool) : Panel Nat Bool Unit String where
  viewport := ⟨0,0,100,30⟩
  widgets := [0,1].map fun i =>
    {id := i, frame := ⟨50*i,0,50,30⟩,
     handle := fun _ _ => some (if fixed && i == 1 then "weekend" else "day")}

def keys : FocusPlan Nat Bool String String where
  moves _ := [⟨0,"right",1⟩]
  activate _ i k :=
    if k == "confirm" then some (if i == 1 then "weekend" else "day") else none
  restore _ _ _ _ := 0

def center (i : Nat) : Input Unit Unit Point2 := ⟨(),(),(50*i+25,15)⟩
def pairs (closed : Bool) (i : Nat) := if closed then [] else [("confirm",center i)]

#guard (buttons false).compareInputs kiosk keys (false,1) "confirm" (center 1) ==
  some ⟨"confirm",center 1,.activate "weekend" 0,.activate 1 "day" ()⟩
#guard (buttons true).compareInputs kiosk keys (false,1) "confirm" (center 1) == none

def audit (fixed : Bool) (depth : Nat) :=
  ((buttons fixed).diagnoseInputMismatch kiosk keys pairs 0 ["right"] depth).toOption

#guard audit false 0 == some .cutoff
#guard audit false 1 == some (.found ["right"] (false,1)
  ⟨"confirm",center 1,.activate "weekend" 0,.activate 1 "day" ()⟩)
#guard audit true 1 == some .unreachable
end ControlsExamples.Kiosk
```

If you know the state and focus, use {name Gamelib.Panel.compareInputs}`Panel.compareInputs` from `Gamelib.Verification.InputParity.Basic`. It returns both responses on a mismatch. Two rejected inputs count as a mismatch. The check at button 1 alone says nothing about whether a player can reach it.

{name Gamelib.Panel.diagnoseInputMismatch}`Panel.diagnoseInputMismatch` finds a shortest setup using the supplied keys. The report gives the setup, game state and focus, then the paired inputs and their outcomes. Here the key restores focus to button 0. The click hits button 1.

{name Gamelib.Panel.InputParity}`Panel.InputParity` requires two successful activations from the same starting position. The click must hit the focused widget and send the same action as the key. {name Gamelib.Panel.InputParity.sameChange}`Panel.InputParity.sameChange` proves that the game state and ordered signals agree. If both bindings send the same wrong action, use an {ref "controls-key-outcomes"}[explicit action expectation] to catch it.

Only the listed pairs count. Skip closed screens and controls that intentionally reject both inputs. To cover an entire button, check {ref "controls-exposed-pixels"}[every exposed pixel].

# Check every exposed pixel of a focused button
%%%
tag := "controls-exposed-pixels"
%%%

A settings menu has two buttons. The last column of the second button still sends the first button's action. Checking the center misses this error. Both actions leave the menu open.

Import `Gamelib.Verification.InputParity`, `Gamelib.Interaction.Pointer.Sampling`.

```lean
namespace ControlsExamples.ButtonEdge
open Gamelib

def view (fixed : Bool) : RegionPanel Nat Unit Unit String :=
  ⟨⟨0,0,100,30⟩,[
    {id := 0,frame := ⟨0,0,50,30⟩,fallback := fun _ => some "audio"},
    {id := 1,frame := ⟨50,0,50,30⟩,fallback := fun _ => some "video",
     regions := if fixed then [] else [(⟨99,0,1,30⟩,fun _ => some "audio")]}]⟩

def game : Gamelib.System Unit String Unit := ⟨(),fun _ _ => some ⟨(),[]⟩⟩
def plan : FocusPlan Nat Unit String String where
  moves _ := [⟨0,"right",1⟩]
  activate _ i k :=
    if k == "ok" then some (if i == 0 then "audio" else "video") else none

def confirm (_ : Unit) (_ : Nat) := ["ok"]

def audit (fixed : Bool) :=
  let layout := view fixed
  let clicks := layout.pointerInputs [()]
  let check := layout.panel.firstHitIssue game plan confirm clicks
  (layout.panel.mixedController game plan 0).toOption.map fun ui =>
    ui.findStateIssue check (PanelInput.choices ["right"] clicks) 1

#guard (view false).panel.firstInputMismatch game plan
  (fun _ _ => [("ok",⟨(),(),(75,15)⟩)]) ((),1) == none
#guard audit false == some (.found [.key "right"] ((),1)
  (.mismatch ⟨"ok",⟨(),(),(99,0)⟩,.activate "video" 1,.activate 1 "audio" ()⟩))
#guard audit true == some .unreachable
end ControlsExamples.ButtonEdge
```

{name Gamelib.Panel.firstHitIssue}`Panel.firstHitIssue` checks required keys in order. For each key it compares all representative clicks that hit the focused widget. The first mismatch reports both responses and a concrete click. Here the bad column starts at (99, 0).

For several required keys, the checker tries the first key against each hit in probe order. If all agree, it compares each remaining key with the first hit. For `k` keys and `h` hits, both nonzero, this takes at most `h + k - 1` pair comparisons. {name Gamelib.Panel.firstHitIssue_eq}`Panel.firstHitIssue_eq` proves that the first failure matches a full scan in key order, then probe order.

An overlay removes covered pixels from the check. If no click hits the widget, the first required key gets a `.noHit` report. An exposed pixel with no binding counts as a mismatch. Return an empty key list for a widget that needs no confirmation check. Use {ref "controls-input-parity"}[explicit pairs] for buttons with intentionally different actions across regions.

{name Gamelib.Panel.HitCover.findHitIssue_sound}`Panel.HitCover.findHitIssue_sound` covers every allowed setup and every exposed destination pixel within the search guarantee. To open a menu with a secondary click and verify only primary clicks, supply the secondary representatives to `PanelInput.choices` and the primary representatives to `Panel.firstHitIssue`. Use {name Gamelib.RegionPanel.pointerInputs_hitCover}`RegionPanel.pointerInputs_hitCover` for each list.

# Open a dialog by click and close it by key
%%%
tag := "controls-mixed-dialog"
%%%

A click opens a settings dialog. The close key should return focus to the settings button. A background button stays visible and enabled while the dialog is open. Only the dialog can receive input.

Import `Gamelib.Interaction.Focus.MixedReplay`, `Gamelib.Verification.InputParity`, `Gamelib.Interaction.Pointer.Sampling`.

```lean
namespace ControlsExamples.MixedDialog
open Gamelib

def panel : Panel Nat Bool Unit Bool where
  viewport := ⟨0,0,120,30⟩
  widgets := [0,1,2].map fun i =>
    {id := i, frame := ⟨40*i,0,40,30⟩, visible := fun s => i != 2 || s,
     handle := fun _ _ => some (i == 1)}

def game : Gamelib.System Bool Bool String :=
  ⟨false,fun s a => if s == a then none else some ⟨a,[if a then "open" else "close"]⟩⟩

def plan (fixed : Bool) : FocusPlan Nat Bool String Bool where
  moves _ := []
  activate s _ k := if s && k == "back" then some (!fixed) else none
  inScope s i := !s || i == 2
  restore _ _ _ after := if after then 2 else 1

abbrev Event := PanelInput String Unit
def click (x : Nat) : Input Unit Unit Point2 := ⟨(),(),(x,15)⟩
def settings : Event := .click (click 60)
def ui (fixed : Bool) := (panel.mixedController game (plan fixed) 0).toOption

def play (inputs : List Event) := do
  let controller ← ui true
  let out ← controller.replay inputs
  return (out.state,out.signals)

#guard play [settings,.key "back"] == some ((false,1),["open","close"])
#guard play [settings,.click (click 20)] == none

def blocked := [settings,.click (click 20),.key "back"]
def backgroundBlocked : Bool :=
  match panel.replayMixed game (plan true) (false,0) blocked with
  | .ok _ => false
  | .error f =>
    f.index == 1 && f.input == .click (click 20) && f.issue == .outsideScope 0 &&
    f.before.state == (true,2) && f.before.signals == ["open"]

#guard backgroundBlocked

def replaceClick : Bool :=
  let initial := panel.beginMixed game (plan true) (false,0)
  match initial.feedUntil [settings,.click (click 20)] with
  | .ok _ => false
  | .error (opened,f) =>
    match opened.feed [.key "back"] with
    | .error _ => false
    | .ok closed =>
      f.index == 1 && f.issue == .outsideScope 0 &&
        opened.position == 1 && opened.current == (true,2) &&
        closed.position == 2 && closed.current == (false,1) &&
        closed.finish.signals == ["open","close"]

#guard replaceClick

example (first rest : List Event) :
    (((panel.beginMixed game (plan true) (false,0)).feed first).bind
      (fun next => next.feed rest)).map Panel.MixedCursor.finish =
    panel.replayMixed game (plan true) (false,0) (first ++ rest) := by
  rw [← Panel.MixedCursor.feed_append, Panel.beginMixed_feed]

def pairs (opened : Bool) (_ : Nat) := if opened then [("back",click 100)] else []
def audit (fixed : Bool) (inputs : List Event) :=
  (ui fixed).map fun controller =>
    controller.findStateIssue (panel.firstInputMismatch game (plan fixed) pairs) inputs 2

#guard audit false [.key "back"] == some .unreachable
#guard audit false [settings,.key "back"] == some (.found [settings] (true,2)
  ⟨"back",click 100,.error .rejected,.activate 2 false ()⟩)
#guard audit true [settings,.key "back"] == some .unreachable

-- Include all in-bounds click positions, with one representative per response.
def full (fixed : Bool) :=
  (panel.diagnoseMixedMismatch game (plan fixed) pairs 0 ["back"]
    (panel.pointerInputs [()]) 2).toOption

#guard full false == some (.found [.click ⟨(),(),(40,0)⟩] (true,2)
  ⟨"back",click 100,.error .rejected,.activate 2 false ()⟩)
#guard full true == some .unreachable
example {controller : System (Bool × Nat) (PanelInput String Unit) String}
    (built : panel.mixedController game (plan true) 0 = .ok controller)
    {x : Bool × Nat} (seen : controller.Reachable x) :
    game.Reachable x.1 ∧ x.2 ∈ panel.focusScope (plan true) x.1 :=
  panel.mixedController_reachable game (plan true) built seen
end ControlsExamples.MixedDialog
```

Use {name Gamelib.Panel.replayMixed}`Panel.replayMixed` to find the first rejected input.
Opening settings emits `"open"` and moves focus to widget 2. The next click hits
widget 0 behind the dialog. The {name Gamelib.MixedFailure}`MixedFailure` at
index 1 records `.outsideScope 0` and the opening signal. Replay stops before
the back key. {name Gamelib.Panel.replayMixed_error_iff}`replayMixed_error_iff`
relates the report to the accepted prefix.

Compiled replay reuses key bindings until a click or activation succeeds. To diagnose one input at a known state, use
{name Gamelib.Panel.mixedStepChecked}`Panel.mixedStepChecked`.

Start a recording with {name Gamelib.Panel.beginMixed}`Panel.beginMixed`.
Use {name Gamelib.Panel.MixedCursor.feedUntil}`MixedCursor.feedUntil` when
you want to replace a rejected input. The two-click batch stops at the
background click and returns the cursor just before it. The dialog is
still open with focus on widget 2. Pass the back key to
{name Gamelib.Panel.MixedCursor.feed}`MixedCursor.feed` on that cursor.
This closes the dialog without replaying the settings click.
{name Gamelib.Panel.MixedCursor.finish}`MixedCursor.finish` returns the
final state and both signals in order.

{name Gamelib.Panel.MixedCursor.feedUntil_error}`MixedCursor.feedUntil_error`
shows that the cursor position is the rejected input's index in the full
recording. The cursor retains the state and signals from all accepted inputs.
{name Gamelib.Panel.MixedCursor.feed_append}`MixedCursor.feed_append` shows
that splitting a batch preserves the result.
{name Gamelib.Panel.beginMixed_feed}`Panel.beginMixed_feed` relates the
finished recording to {name Gamelib.Panel.replayMixed}`Panel.replayMixed`.

{name Gamelib.Panel.mixedController}`Panel.mixedController` checks the layout and starting focus. A click must reach an enabled top widget in the current scope. The restore function receives the clicked widget, which can differ from the previous focus. A blocked click, rejected action or unavailable restore target rejects the recording.

The broken key tries to open the dialog again. The key alone cannot reach the dialog, so the first search reports `.unreachable`. Adding the settings click exposes the failure after one input. This search covers the listed inputs.

To search the entire viewport, pass `panel.pointerInputs` to {name Gamelib.Panel.diagnoseMixedMismatch}`Panel.diagnoseMixedMismatch`. The first representative for settings is (40, 0). The final comparison still uses the exact point (100, 15) from `pairs`. The search tries keys first, then representative clicks. Each setup input costs one step.

Two widgets that send the same action can restore different focus targets. {name Gamelib.Panel.pointerInputs_hitCover}`Panel.pointerInputs_hitCover` guarantees that representatives preserve both the hit widget and the binding on every screen. For rectangular regions, use {name Gamelib.RegionPanel.pointerInputs_hitCover}`RegionPanel.pointerInputs_hitCover` with the {ref "controls-sample-rectangular-controls-at-their-edges"}[boundary samples]. {name Gamelib.Panel.HitCover.diagnoseMixedMismatch_sound}`Panel.HitCover.diagnoseMixedMismatch_sound` extends shortest paths and exclusion bounds to every allowed combination of keys and viewport clicks.

{name Gamelib.Panel.mixedController_replay}`Panel.mixedController_replay` relates each accepted recording to a game replay with the same final game state and ordered signals. For a {ref "controls-input-parity"}[matching key and click], {name Gamelib.Panel.InputParity.replaceKey}`Panel.InputParity.replaceKey` also preserves the outcome of every subsequent input sequence.

# Keep focus after deleting a row
%%%
tag := "controls-keep-focus-after-deleting-a-row"
%%%

Deleting the middle row moves focus to the row that takes its place. Deleting the last row moves focus up one position. The default plan tries to keep the deleted ID and reports `.lostFocus`. Apply `keepFocusIndex` to opt into a fallback.

Import `Gamelib.Interaction.Focus.Restore`.

```lean
namespace ControlsExamples.KeepFocusAfterDeletingARow
open Gamelib

def files : Panel Nat (List Nat) Unit Nat where
  viewport := ⟨0,0,80,60⟩
  widgets := [10,20,30].zipIdx.map fun (i,n) =>
    { id := i, frame := ⟨0,20*n,80,20⟩
      visible := fun ids => ids.contains i
      handle := fun _ _ => some i }

def removeFile : System (List Nat) Nat Nat :=
  ⟨[10,20,30],fun ids i => some ⟨ids.erase i,[i]⟩⟩

def delete : FocusPlan Nat (List Nat) Unit Nat where
  moves _ := []
  activate _ i _ := some i

def followRow := files.keepFocusIndex delete

private def checkResult1 : Bool :=
  match files.controller removeFile followRow 20 with
    | .ok ui =>
      (ui.replay [()]).any (·.state == ([10,30],30)) &&
      (ui.replay [(),()]).any fun out => out.state == ([10],10) && out.signals == [20,30]
    | .error _ => false
#guard checkResult1

private def checkResult2 : Bool :=
  match files.focusStep removeFile followRow ([10],10) () with
    | .error (.lostFocus 10) => true
    | _ => false
#guard checkResult2
end ControlsExamples.KeepFocusAfterDeletingARow
```

The plan first tries its own `restore` target. If that fails, the fallback uses the previous zero-based position in `focusScope`. Both lists follow widget declaration order and skip hidden, disabled and out-of-scope controls. The selected position can change its screen coordinates. Keep unrelated controls outside this scope if they should never receive focus after deletion.

An empty scope still rejects the input. To allow deleting the final row, provide a live control such as a close button. Set `restore` to its ID when the list becomes empty.

`keepFocusIndex_activation` proves the outcome for an accepted game action. `keepFocusIndex_replay` uses `System.runFrom_of_step` to show that every previously successful controller recording keeps its final state, focused ID and ordered signals. Previously rejected recordings can now succeed.

# Restore focus through nested dialogs
%%%
tag := "controls-restore-focus-through-nested-dialogs"
%%%

A player opens settings from button 1 and then opens a confirmation dialog from button 3. Closing the dialogs should return to 3 and then 1. The screen alone cannot distinguish which button opened it.

Import `Gamelib.Interaction.Focus.Modal`.

```lean
namespace ControlsExamples.RestoreFocusThroughNestedDialogs
open Gamelib

inductive Key where
  | next | enter | back
  deriving DecidableEq
open Key

def menu : Panel Nat Nat Unit Bool where
  viewport := ⟨0,0,80,40⟩
  widgets := (List.range 6).map fun i =>
    { id := i, frame := ⟨0,0,40,40⟩, handle := fun _ _ => none }

def dialogs : Gamelib.System Nat Bool Nat where
  initial := 0
  step depth opening :=
    if opening && depth == 2 then none
    else
      let dest := if opening then depth + 1 else depth - 1
      some ⟨dest,[dest]⟩

def keys : FocusPlan Nat Nat Key Bool where
  moves d := [⟨2*d,next,2*d+1⟩]
  inScope d i := i / 2 == d
  activate _ _ k := match k with
    | enter => some true
    | back => some false
    | next => none
  restore _ _ _ d := 2*d

def history (_ : Nat) (opening : Bool) (_ : Nat) : FocusEffect :=
  if opening then .push else .pop

private def checkResult1 : Bool :=
  match menu.modalController dialogs keys history 0 with
    | .error _ => false
    | .ok ui =>
      let openBoth := [next,enter,next,enter]
      (ui.replay openBoth).any (fun c => c.state == (⟨2,[3,1]⟩,4)) &&
      (ui.replay (openBoth ++ [back])).any (fun c => c.state == (⟨1,[1]⟩,3)) &&
      (ui.replay (openBoth ++ [back,back])).any (fun c =>
        c.state == (⟨0,[]⟩,1) && c.signals == [1,2,1,0])
#guard checkResult1
end ControlsExamples.RestoreFocusThroughNestedDialogs
```

Choose a `FocusEffect` from the previous screen, accepted action and resulting screen. Use `.push` to save the current widget and `.pop` to restore the most recent caller. Use `.stay` to preserve history and `.clear` to discard it when leaving the menu. Navigation moves leave the stack untouched.

On a pop, the saved widget must be visible, enabled and in scope on the destination screen. If it fails any check, the controller tries `FocusPlan.restore`. Other effects use `restore` directly. Use `Panel.modalStep` to inspect a failed key. A pop with no caller returns `.rejected`. An unavailable fallback returns `.lostFocus`. A failed step commits no state or events.

`modalStep_push` and `modalStep_pop` prove how successful opens and returns affect the stack when their targets are available. `modalController_replay` proves that successful key sequences end on a live widget and preserve the underlying game state and event order. The controller starts with an empty stack. Repeated pushes can produce infinitely many states even with a finite set of screens. Limit nesting in the game rules or use bounded search.

# Detect unbounded dialog nesting
%%%
tag := "controls-detect-unbounded-dialog-nesting"
%%%

A help button opens another copy of the same screen. Focus returns to the same button, so repeated presses can grow the caller stack without changing anything visible.

Import `Gamelib.Verification.Modal`.

```lean
namespace ControlsExamples.DetectUnboundedDialogNesting
open Gamelib

def help : Panel Nat Unit Unit Unit where
  viewport := ⟨0,0,80,40⟩
  widgets := [{ id := 0, frame := ⟨0,0,80,40⟩, handle := fun _ _ => none }]

def game : Gamelib.System Unit Unit Unit :=
  ⟨(),fun _ _ => some ⟨(),[]⟩⟩

def nav : FocusPlan Nat Unit Unit Unit where
  moves _ := []
  activate _ _ _ := some ()

def push (_ _ _ : Unit) := FocusEffect.push

private def checkResult1 : Bool :=
  match help.modalController game nav push 0 with
    | .error _ => false
    | .ok ui =>
      ui.focusOverflow [()] 2 2 == .cutoff &&
      ui.focusOverflow [()] 3 2 == .found [(),(),()] &&
      help.findFocusGrowth game nav push ui [()] 0 1 == some ([],[()]) &&
      help.nesting game nav push ui [()] 0 1 == .unbounded [] [()] &&
      help.nesting game nav push ui [()] 2 0 == .throughLimit 2 [(),()] &&
      help.nesting game nav push ui [] 0 0 == .bounded 0 []
#guard checkResult1
end ControlsExamples.DetectUnboundedDialogNesting
```

Use `Panel.nesting` with the matching controller for a combined check. Supply the permitted keys, a search limit and a loop limit. The search limit also bounds the setup for a loop. The theorem `nesting_sound` requires the controller construction as evidence.

:::table +header
*
  * Result
  * Guarantee for the supplied keys
*
  * `.bounded depth path`
  * The depth is the exact maximum over all finite replays. The path is a shortest witness.
*
  * `.unbounded setup loop`
  * Repeating the loop after the setup reaches arbitrarily large depths.
*
  * `.throughLimit depth path`
  * The depth is the maximum through the inclusive search limit. Longer paths remain undecided.
*
  * `.invalidCertificate`
  * Verification failed. The result gives no bound.
:::

Use `ui.focusOverflow keys limit depth` to find the shortest sequence that leaves *more than* `depth` saved callers. The initial screen has zero callers. The key limit is inclusive. A cutoff excludes overflow through that limit, while `.unreachable` excludes overflow at every depth for the supplied keys. Treat `.invalidCertificate` as inconclusive. See `System.focusOverflow_spec`.

Use `findFocusGrowth` with the controller from the same panel, game, plan and effect. The last two arguments bound the setup and loop lengths separately. A successful result contains both key lists. The setup reaches a screen and widget. Starting there with an empty stack, the loop must return to that screen and widget with at least one saved caller. It can close dialogs it opened, but cannot clear the stack or pop an earlier caller.

`findFocusGrowth_sound` proves that returned sequences meet both limits and pass `checkFocusGrowth`. Given the matching controller construction, `checkFocusGrowth_unbounded` proves that the setup followed by any number of loop repetitions succeeds. After `n` repetitions the stack holds at least `n` callers. A search that returns `none` leaves unbounded growth open. The search can explore a separate loop from each candidate entry point.
