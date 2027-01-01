import VersoManual
import Gamelib.Core.Slider
import Gamelib.Interaction.Focus.Modal
import Gamelib.Interaction.Focus.Replay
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

* Settings: {ref "controls-restore-a-setting-after-changing-slider-steps"}[slider steps].
* Devices: {ref "controls-check-whether-a-device-can-perform-every-action"}[every action on every device].
* Traps: {ref "controls-find-focus-traps-on-one-screen"}[find a trap] and {ref "controls-repair-focus"}[repair it].
* Dialogs: {ref "controls-restore-focus-through-nested-dialogs"}[nested dialogs].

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

Only the listed pairs count. Skip closed screens and controls that intentionally reject both inputs.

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
