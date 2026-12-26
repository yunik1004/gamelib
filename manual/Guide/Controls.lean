import VersoManual
import Gamelib.Interaction.Analog
import Gamelib.Interaction.Buffer
import Gamelib.Interaction.BufferTuning
import Gamelib.Interaction.ControlMode
import Gamelib.Interaction.DoubleTap.Isolation
import Gamelib.Interaction.DoubleTap.Recording
import Gamelib.Interaction.DoubleTap.Replay
import Gamelib.Interaction.DoubleTapTracks.Fit
import Gamelib.Interaction.DoubleTapTracks.Isolation
import Gamelib.Interaction.DoubleTapTracks.Replay
import Gamelib.Interaction.DoubleTapTuning
import Gamelib.Interaction.Feedback
import Gamelib.Interaction.Hold
import Gamelib.Interaction.Hold.Controller
import Gamelib.Interaction.HoldConfirm
import Gamelib.Interaction.HoldTuning
import Gamelib.Interaction.Loop
import Gamelib.Interaction.Stick
import Gamelib.Interaction.StickTuning
import Gamelib.Interaction.TimedRun
import Gamelib.Logic.Bands.Conflict
import Gamelib.Logic.Bands.Priority
import Gamelib.Logic.Bands.Repair
import Gamelib.Logic.Bands.WeightedFit
import Gamelib.Simulation.Dynamics.Pipe
import Gamelib.Time.Cadence
import Gamelib.Time.Cadence.Trace

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Sticks, holds, taps and buffers" =>
%%%
tag := "controls"
%%%

* Sticks: {ref "controls-turn-analog-readings-into-button-presses"}[button presses] and {ref "controls-keep-a-menu-direction-near-a-sector-boundary"}[directions].
* Holds: {ref "controls-distinguish-a-tap-from-a-held-button"}[taps and holds], {ref "controls-hold-to-confirm-a-menu-action"}[a hold to confirm] and {ref "controls-hold-or-toggle"}[hold or toggle].
* Double taps: {ref "controls-wait-for-a-second-tap"}[wait for the second tap].
* Buffers: {ref "controls-buffer-an-action-until-it-becomes-available"}[keep an early action].

For keys, see {ref "controls-bindings-and-replay"}[key bindings]. For the mouse, see {ref "controls-live-input-and-counterexamples"}[buttons, pointers and drags]. For menus with a controller, see {ref "controls-focus-and-dialogs"}[settings, focus and dialogs].

# Turn analog readings into button presses
%%%
tag := "controls-turn-analog-readings-into-button-presses"
%%%

A stick rests at 10. Its left and right travel differ. Calibrate each direction separately, then use a higher threshold to start scrolling than to stop. Small oscillations around the press threshold keep the current direction active.

Import `Gamelib.Interaction.Analog`, `Gamelib.Interaction.Hold.Controller`, `Gamelib.Simulation.Dynamics.Pipe`.

```lean
namespace ControlsExamples.TurnAnalogReadingsIntoButtonPresses
open Gamelib Gamelib.Analog

def stick : Axis where
  center := 10
  negative := {dead := 2, full := 12, peak := 20}
  positive := {dead := 3, full := 23, peak := 20}

#guard [7,8,10,13,14,33].map stick.read == [-2,0,0,0,1,20]

def buttons := Analog.system [.negative,.positive]
  (fun _ => {release := 2, press := 5})
  (fun raw => Direction.level (stick.read raw))

def scroll := buttons.pipe (Hold.system fun _ => {delay := 3, period := some ⟨2,by decide⟩})

#guard (scroll.replay [⟨0,some 18⟩,⟨3,some 16⟩,⟨5,some 16⟩,⟨6,some 15⟩]).any fun out =>
  out.state.1.held.isEmpty &&
    out.signals.map (fun e => (e.atTime,e.event)) ==
      [(3,.positive,.hold),(5,.positive,.again)]
end ControlsExamples.TurnAnalogReadingsIntoButtonPresses
```

`Curve.level` takes a nonnegative distance from neutral. Distances through `dead` give zero. The remaining travel scales linearly to `peak` at `full`, rounding positive fractions up. Values beyond full travel saturate. For a trigger, use one curve directly. For a signed axis, `Axis.read` combines two curves. Here the neutral range includes every raw value from 8 through 13. Each axis has its own dead zone.

`Gate.active` presses an idle button at or above `press` and releases a held button at or below `release`. Between them, it keeps the previous state. The example presses at 5, stays active at 3 and releases at 2. `opposite_exclusive` proves that the two directions of one signed reading cannot both be active.

Use {name Gamelib.Analog.Gate.activeStrict}`activeStrict` to release only below the lower threshold.
For example, pause production when stock reaches five units. Keep it paused at two units.
Resume at one unit. If the lower threshold is zero, no natural number can release the gate.

Import `Gamelib.Interaction.Analog`.

```lean
namespace ControlsExamples.StockLimit
open Gamelib.Analog

def limit : Gate := {release := 2, press := 5}
#guard limit.activeStrict false 5
#guard limit.activeStrict true 2
#guard !limit.activeStrict true 1
#guard !limit.active true 2
#guard (Gate.mk 0 5 (by decide)).activeStrict true 0
end ControlsExamples.StockLimit
```

This example calls the gate directly. {name Gamelib.Analog.system}`Analog.system` uses the inclusive release rule.

Give `Analog.system` a list of buttons, a gate per button and a function that reads one button's level from a complete device sample. Repeated button IDs count once. Each `some sample` releases old buttons before pressing new ones, then sends a tick to process holds and repeats. `repeat_sample` proves that an identical sample produces only the tick. Use `none` on focus loss to clear the held buttons and send a cancellation. Backward timestamps reject the step.

{name Gamelib.Analog.replay_isSome}`Analog.replay_isSome`, {name Gamelib.Hold.replay_isSome}`Hold.replay_isSome`, {name Gamelib.HoldConfirm.replay_isSome}`HoldConfirm.replay_isSome` and {name Gamelib.DoubleTap.replay_isSome}`DoubleTap.replay_isSome` give the same condition for a successful replay. Timestamps can repeat but cannot decrease. When resuming from a saved state, `runFrom_isSome` also requires each timestamp to be at least the saved clock value.

To check a recording before generating gestures, start at the saved clock. The first two rows below pass. The third row goes back from tick 9 to tick 8.

Import `Gamelib.Interaction.Hold.Controller`, `Gamelib.Interaction.TimedRun`.

```lean
namespace ControlsExamples.ResumeHold
open Gamelib

def config (_ : Unit) : Hold := {delay := 3}
def inputs : Timeline Nat (Hold.Input Unit) := [⟨7,.tick⟩,⟨9,.tick⟩,⟨8,.cancel⟩]
#guard TimeOrder.firstViolation? Timed.atTime 7 inputs == some ⟨2,9,8⟩
#guard TimeOrder.firstViolation? Timed.atTime 8 inputs == some ⟨0,8,7⟩

example (s : Hold.State Unit) (xs : Timeline Nat (Hold.Input Unit)) :
    ((Hold.system config).runFrom s xs).isSome ↔
      TimeOrder.firstViolation? Timed.atTime s.now xs = none := by
  rw [TimeOrder.firstViolation_eq_none]
  exact (Hold.system config).runFrom_isSome_iff_checkFrom Hold.State.now
    (Hold.step_isSome config) (Hold.step_now config) s xs
end ControlsExamples.ResumeHold
```

# Read a stick with a circular dead zone
%%%
tag := "controls-read-a-stick-with-a-circular-dead-zone"
%%%

Give both axes the same units. Positive X points east and positive Y points north. Set `center` to the resting sample. It defaults to `(0,0)`.

Import `Gamelib.Interaction.Stick`.

```lean
namespace ControlsExamples.ReadAStickWithACircularDeadZone
open Gamelib Gamelib.Analog

def stick : Stick := {center := (10,-10),curve := {dead := 5,full := 15,peak := 10}}

#guard stick.read (13,-6) == 0
#guard stick.read (15,-9) == 1
#guard stick.read (16,-2) == stick.read (20,-10)
#guard stick.heading Heading.compass (16,-2) == some .northEast

def menu := Analog.system Heading.compass (fun _ => {release := 1,press := 3})
  (stick.level Heading.compass)

#guard (menu.replay [⟨0,some (16,-2)⟩]).any fun out => out.state.held == [.northEast]
end ControlsExamples.ReadAStickWithACircularDeadZone
```

The offset `(3,4)` lies exactly on the dead zone boundary. The offset `(5,1)` lies just outside it. `Curve.radial` takes the squared distance and rounds the output up, so the second sample registers even though its radius is less than six. Rounding can reach `peak` before `full`. At and beyond `full`, the output stays at `peak`.

Use `Heading.cardinal` for four directions or `Heading.compass` for eight. Supply a shorter list to restrict the choices. The closest heading wins, with ties going to the first entry. Inside the dead zone or when all listed headings point sideways or backward, `heading` returns `none`. Pass the same list to `Analog.system` and `Stick.level`. Gates apply to strength. Crossing a sector boundary can switch directions immediately.

# Keep a menu direction near a sector boundary
%%%
tag := "controls-keep-a-menu-direction-near-a-sector-boundary"
%%%

Use `Stick.system` to prevent small movements near a boundary from restarting a held button's repeat timer. The margin runs from 0 to 100. It measures the allowed percentage drop from the highest direction score. Each score is twice the squared length of the positive projection onto that direction.

Import `Gamelib.Interaction.Stick`.

```lean
namespace ControlsExamples.KeepAMenuDirectionNearASectorBoundary
open Gamelib Gamelib.Analog

def stick : Stick := {curve := {dead := 5,full := 15,peak := 10}}
def gate (_ : Gamelib.Analog.Heading) : Gate := {release := 1,press := 3}
def scroll := stick.system Heading.cardinal gate 19

#guard (scroll.replay [⟨0,some (10,0)⟩,⟨1,some (9,10)⟩,⟨2,some (8,10)⟩]).any
  fun out => out.signals.map (·.event) ==
    [.key ⟨.east,true⟩,.tick,.tick,.key ⟨.east,false⟩,.key ⟨.north,true⟩,.tick]
end ControlsExamples.KeepAMenuDirectionNearASectorBoundary
```

At `(9,10)`, east scores 162 and north scores 200. East trails by exactly 19%, so it stays held. At `(8,10)`, east scores 128 and the menu switches to north. Doubling both offsets preserves the ratio. The release and press thresholds still depend on distance.

A zero margin follows the ordinary list order even on ties. `Stick.next_zero` proves that the resulting buttons agree with `Analog.update` for any previous direction. A positive margin favors the held direction on ties. Even at 100, it must still point forward, remain enabled and exceed its release threshold. After release, the nearest direction must meet its own press threshold. Entering the dead zone or losing focus clears the preference.

# Fit a direction margin to recorded inputs
%%%
tag := "controls-fit-a-direction-margin-to-recorded-inputs"
%%%

Record the raw coordinates and the button that should remain down after each reading. Give each reading a unique ID. In this sequence, the menu should keep scrolling east at `(9,10)` and switch to north at `(8,10)`.

Import `Gamelib.Interaction.StickTuning`.

```lean
namespace ControlsExamples.FitADirectionMarginToRecordedInputs
open Gamelib Gamelib.Analog Heading

def stick : Stick := {curve := {dead := 5,full := 15,peak := 10}}
def gate (_ : Gamelib.Analog.Heading) : Gate := {release := 1,press := 3}
def path : List (Stick.Observation Nat) :=
  [⟨0,(10,0),some east⟩,⟨1,(9,10),some east⟩,⟨2,(8,10),some north⟩]

def rows := stick.limits cardinal gate none path
#guard (Stick.tune rows).any fun r => r.first == 19 && r.stop == some 36
#guard Stick.closest rows 40 == some 35

def early := stick.limits cardinal gate (some east) [⟨3,(9,10),some north⟩]
#guard (Stick.tune (rows ++ early)).isNone
private def checkResult1 : Bool :=
  (Band.conflict (rows ++ early)).any fun (a,b) => a.output == 1 && b.output == 3
#guard checkResult1
end ControlsExamples.FitADirectionMarginToRecordedInputs
```

The stop is exclusive, so margins from 19 through 35 work. `Stick.closest` returns a `Fin 101` you can pass directly to `Stick.system`. The second recording starts with east held and requires a switch at the same point where the first recording keeps east. IDs 1 and 3 identify the incompatible transitions. An impossible transition, such as pressing east inside the dead zone, can conflict with itself.

Start a new recording with `none` after focus loss. Concatenate the resulting rows to fit one margin across recordings. `Stick.limits_iff` proves that a margin satisfies every row exactly when replaying the raw readings from the given initial button produces every requested button state. This check covers button states in order. Use `Stick.system` with timestamps to test the timing of holds and repeats.

# Hold or toggle a continuous action
%%%
tag := "controls-hold-or-toggle"
%%%

A player can hold a button to paint or click it once to start and again to stop.
Select a {name}`Gamelib.ControlMode` for each action. Keep a separate state for each key and mode.
Pass key changes or repeated samples to {name}`Gamelib.ControlMode.run`.
A press starts when the key changes from up to down.

Import `Gamelib.Interaction.ControlMode`.

```lean
namespace ControlsExamples.HoldOrToggle
open Gamelib Gamelib.ControlMode

def press : Hold.Input Nat := .key ⟨1,true⟩
def release : Hold.Input Nat := .key ⟨1,false⟩

#guard !(hold.run 1 [press,release]).active
#guard (toggle.run 1 [press,press,release]).active
#guard !(toggle.run 1 [press,release,press]).active

def stopped := toggle.run 1 [press,.cancel]
#guard stopped.down && !stopped.active
#guard !(toggle.run 1 [press] stopped).active
#guard (toggle.run 1 [release,press] stopped).active
end ControlsExamples.HoldOrToggle
```

If focus moves to a menu, send `.cancel` to stop painting. A key that was down
must return to the up state before it can start the action again.
If you miss the release, send an up sample when the device reports that the key is up.
{name}`Gamelib.ControlMode.cancel_until_release` proves this rule for both modes and any input sequence.

# Distinguish a tap from a held button
%%%
tag := "controls-distinguish-a-tap-from-a-held-button"
%%%

A short press opens an item preview. Holding the button scrolls after three ticks and repeats every two ticks. The menu receives each gesture at its scheduled time, even when the next update arrives late.

Import `Gamelib.Interaction.Hold`, `Gamelib.Simulation.Dynamics.Pipe`.

```lean
namespace ControlsExamples.DistinguishATapFromAHeldButton
open Gamelib

def buttons := Hold.system fun (_ : Unit) =>
  { delay := 3, period := some ⟨2,by decide⟩ }

def menu : System Nat (Timed Nat (Unit × Hold.Gesture)) (Nat × String) where
  initial := 0
  step index e := match e.event.2 with
    | .tap => some ⟨index,[(e.atTime,"preview")]⟩
    | .hold | .again => some ⟨index+1,[(e.atTime,"scroll")]⟩

def controls := buttons.pipe menu
def press (t : Nat) : Timed Nat (Hold.Input Unit) := ⟨t,.key ⟨(),true⟩⟩
def release (t : Nat) : Timed Nat (Hold.Input Unit) := ⟨t,.key ⟨(),false⟩⟩

#guard (controls.replay [press 1,release 3,press 4,⟨8,.tick⟩,release 11]).any fun out =>
  out.state.2 == 3 &&
  out.signals == [(3,"preview"),(7,"scroll"),(9,"scroll"),(11,"scroll")]
#guard (controls.replay [press 4,release 7]).any fun out => out.signals == [(7,"scroll")]
#guard (controls.replay [press 4,⟨10,.cancel⟩,release 11]).any fun out => out.signals.isEmpty
end ControlsExamples.DistinguishATapFromAHeldButton
```

Supply a `Hold` per physical control. For multiple players, use a pair of player and button IDs as the key. The delay and optional repeat period must be positive. Omit the period for a single hold. Send `.key` with a `KeyChange` on press and release. Use `.tick` to process deadlines while keys remain down. Replaying a recording stops at its final timestamp.

- A release before the deadline emits a tap. At the deadline the hold wins. A release on a repeat tick includes that repeat.
- Repeated down messages preserve the original start. A release without a matching press has no effect on that button.
- Timestamps may coincide. Earlier inputs at the same time run first. A backward timestamp rejects the step.
- Each key change processes scheduled events first, in time order. Tied deadlines follow press order. A tap at that tick follows the scheduled events.
- Use `.cancel` on focus loss to clear all held keys and discard pending gestures. Earlier outputs remain in the recording. To deliver events through the cancellation time, send a tick first.

`Hold.mem_between` characterizes the deadlines in each update. `Hold.due_ordered` proves chronological order and `Hold.due_append` proves that splitting the interval between key changes preserves the entire output sequence. Cancellation deliberately discards any events since the last update.

`System.pipe` passes the first system's signals to the second system as inputs. If either system rejects a step, the combined step fails. `System.pipe_replay` proves equivalence with running both recordings in succession. Use `buttons.replay` separately to inspect the gestures when a menu rejects one.

# Hold to confirm a menu action
%%%
tag := "controls-hold-to-confirm-a-menu-action"
%%%

Restart requires a one-second hold. A pointer leaves the button after 400 milliseconds. Moving back while still pressed does not restart the timer. The player must release and press again.

Import `Gamelib.Interaction.HoldConfirm`.

```lean
namespace ControlsExamples.HoldToConfirmAMenuAction
open Gamelib Gamelib.HoldConfirm

def delay (_ : String) : Hold := {delay := 1000}
def confirm := system (K := Nat) delay
def sample (ms : Nat) (down inside : Bool) : Timed Nat (Frame Nat String) :=
  ⟨ms,⟨if down then [0] else [],fun _ => if inside then some "restart" else none⟩⟩

def cancelled := [sample 0 true true, sample 400 true false, sample 1000 true true]
#guard (confirm.replay cancelled).any fun out =>
  out.signals.isEmpty && progress delay out.state == 0
#guard (confirm.replay (cancelled ++ [sample 1100 false true, sample 1200 true true,
    sample 2200 false true])).any fun out =>
  out.signals == [⟨2200,0,"restart"⟩]
end ControlsExamples.HoldToConfirmAMenuAction
```

A frame supplies the controls currently down and a target lookup. Report every press, release, target change, focus loss and relevant screen change. Include a sample at the deadline for punctual feedback. Missing intermediate events cannot be inferred. Timestamps must be nondecreasing.

Use `panelFrame` with `some (.inl point)` for a pointer and `some (.inr id)` for a focused widget. `Panel.hit` checks the frontmost visible widget. A disabled overlay blocks pointer input to widgets behind it. On focus loss return `none` for all targets and keep reporting physical downs. On release supply the final location so a release at the deadline can confirm.

Only one control can own a hold. The first eligible fresh press in list order wins. A change of target cancels the hold before the deadline check, even on a late frame. The first valid sample at or after the deadline emits its timestamp, control and widget. A successful frame clears the capture and ignores competing presses. Only the delay of each `Hold` applies. Confirmation never repeats. Use `progress` for the fraction of the ring to draw while pending.

`confirmed_iff` describes each signal. `pending_valid` checks ownership, target and deadline after an update. `idle_run` proves that a cancelled or completed hold stays idle until a new press.

# Schedule a segmented hold indicator
%%%
tag := "controls-schedule-a-segmented-hold-indicator"
%%%

`HoldConfirm.progress_pending` expresses progress as `Ramp.fraction` of the positive hold delay while the press is pending. A six-tick hold starts at tick 2. At tick 4 the exact fraction is `1/3`. One of four segments is full. The second fills at tick 5. A controller with no visible ring still needs a sample at tick 8 to confirm.

Import `Gamelib.Interaction.HoldConfirm`.

```lean
namespace ControlsExamples.ScheduleASegmentedHoldIndicator
open Gamelib Gamelib.HoldConfirm

def rule (_ : Unit) : Hold := {delay := 6}
def frame (t : Nat) : Timed Nat (Frame Unit Unit) :=
  ⟨t,⟨[()],fun _ => some ()⟩⟩
def run := (system (K := Unit) rule).replay

#guard (run [frame 2,frame 4]).any fun out =>
  progress rule out.state == 1/3 &&
  indicator rule 4 out.state == some (1,5) &&
  indicator rule 0 out.state == some (0,8)
#guard (run [frame 2,frame 8]).any fun out =>
  (indicator rule 4 out.state).isNone && out.signals == [⟨8,(),()⟩]
end ControlsExamples.ScheduleASegmentedHoldIndicator
```

`indicator` returns the filled count and the next absolute tick, or `none` when idle. Recompute after each input or focus change. At the scheduled tick, sample the current target again. Several segments can fill on one tick. Use the confirmation signal for a completion effect because the ring clears on that frame.

For a separate clock, `Hold.nextSample` takes and returns elapsed ticks. `Hold.nextSample_le_iff` proves the result is the earliest tick when the count increases or the delay expires. `progress_active` and `indicator_bounds` prove that a reachable pending hold stays below full and its next sample falls after the current tick and no later than the deadline.

# Stop a loop when a hold ends
%%%
tag := "controls-stop-a-loop-when-a-hold-ends"
%%%

Start a charging hum when a button captures the pointer. Stop it on confirmation, early release or focus loss. The recording below misses the stop at tick 5.

Import `Gamelib.Interaction.HoldConfirm`, `Gamelib.Interaction.Loop`.

```lean
namespace ControlsExamples.StopALoopWhenAHoldEnds
open Gamelib Gamelib.HoldConfirm

def rule (_ : String) : Hold := {delay := 6}
def button := system (K := Nat) rule
def press : Timed Nat (Frame Nat String) := ⟨2,⟨[0],fun _ => some "restart"⟩⟩
def blur : Timed Nat (Frame Nat String) := ⟨5,⟨[0],fun _ => none⟩⟩
def owner : Capture Nat String := ⟨0,"restart",2⟩
def hum := button.trackLoop State.pending

#guard (hum.replay [press,blur]).any fun out =>
  out.signals == [⟨2,.start owner⟩,⟨5,.stop owner⟩]
#guard button.auditLoop State.pending [press,blur] [⟨2,.start owner⟩] ==
  .mismatch ⟨1,some ⟨5,.stop owner⟩,none⟩
#guard button.auditLoop State.pending [press] [⟨2,.start owner⟩] ==
  .matched (some owner)
end ControlsExamples.StopALoopWhenAHoldEnds
```

`System.trackLoop` follows one channel. Supply a function from state to an optional key. Use the full capture to distinguish attempts, or just the widget ID to keep a sound running across an immediate handoff on the same widget. An unchanged key emits nothing. A change of owner emits a stop followed by a start on the same tick. The projected system emits only loop commands. Use `withLoop` to retain confirmation signals in the same recording.

Initialize the channel from the starting state. `LoopCommand.step` rejects a second start on an occupied channel and a stop for the wrong owner. `trackLoop_endpoint` proves the projected system accepts the same input sequences and reaches the same state. `trackLoop_play` proves that playing its commands in order leaves the expected key active after each accepted prefix.

`System.auditLoop` compares timestamps, owners and command order exactly. It reports the first zero-based difference or `.invalidInput` if the source system rejects the input. A recording can end during a hold, so `.matched` reports the remaining active key. The check covers commands sent to the channel. It cannot verify audible output or detect a device that ignores a stop.

# Stop the charging sound before confirmation
%%%
tag := "controls-stop-the-charging-sound-before-confirmation"
%%%

At tick 8 the hold completes. The charging sound must stop before the confirmation signal can trigger a success sound. A recording that swaps those two events still has the correct timestamps.

Import `Gamelib.Interaction.HoldConfirm`, `Gamelib.Interaction.Loop`.

```lean
namespace ControlsExamples.StopTheChargingSoundBeforeConfirmation
open Gamelib Gamelib.HoldConfirm

def rule (_ : Unit) : Hold := {delay := 6}
def frame (t : Nat) : Timed Nat (Frame Unit Unit) :=
  ⟨t,⟨[()],fun _ => some ()⟩⟩
def menu := (system (K := Unit) rule).withLoop State.pending
def owner : Capture Unit Unit := ⟨(),(),2⟩

#guard (menu.replay [frame 2,frame 8]).any fun out =>
  let start := Timed.mk 2 (LoopCommand.start owner)
  let stop := Timed.mk 8 (LoopCommand.stop owner)
  let confirm := Timed.mk 8 ((),())
  let swapped := [Sum.inr start,Sum.inl confirm,Sum.inr stop]
  out.signals.filterMap Sum.getLeft? == [confirm] &&
    out.signals.filterMap Sum.getRight? == [start,stop] &&
    TraceDiff.find out.signals swapped == some ⟨1,some (.inr stop),some (.inl confirm)⟩
end ControlsExamples.StopTheChargingSoundBeforeConfirmation
```

`withLoop` runs the game step once per input. When ownership changes, it stops the old loop, emits all game signals in order and starts the new loop. An unchanged owner produces only game signals. The left channel carries the original signals and the right channel carries timed commands.

`withLoop_events` and `withLoop_commands` prove that splitting the recording recovers both separate runs, including the final state and any rejection. `withLoop_play` proves the commands leave the expected loop active. Compare the combined recording with `TraceDiff.find` when order across channels matters.

# Route a hold to sound, animation and vibration
%%%
tag := "controls-route-a-hold-to-sound-animation-and-vibration"
%%%

Two players can hold the same button. When the second player takes over at tick 4, the hum continues on that button. The ring restarts for the new player. Vibration is enabled only for the first player.

Import `Gamelib.Interaction.HoldConfirm`, `Gamelib.Interaction.Loop`.

```lean
namespace ControlsExamples.RouteAHoldToSoundAnimationAndVibration
open Gamelib Gamelib.HoldConfirm

inductive Channel where
  | hum | ring | vibration
  deriving DecidableEq

def owner (s : State Nat Nat) (channel : Channel) : Option Nat := do
  let c ← s.pending
  match channel with
  | .hum => return c.widget
  | .ring => return c.owner
  | .vibration => if c.owner == 1 then some c.owner else none

def menu := (system (fun _ => {delay := 6})).withLoops
  [.hum,.ring,.vibration,.ring] owner
def frame (t player : Nat) : Timed Nat (Frame Nat Nat) :=
  ⟨t,⟨[player],fun _ => some 9⟩⟩

private def checkResult1 : Bool :=
  (menu.replay [frame 2 1,frame 4 2,frame 10 2]).any fun out =>
    let commands := fun (ch : Channel) => out.signals.filterMap (LoopCommand.select ch)
    commands .hum == [⟨2,.start 9⟩,⟨10,.stop 9⟩] &&
    commands .ring == [⟨2,.start 1⟩,⟨4,.stop 1⟩,⟨4,.start 2⟩,⟨10,.stop 2⟩] &&
    commands .vibration == [⟨2,.start 1⟩,⟨4,.stop 1⟩] &&
    out.signals.filterMap Sum.getLeft? == [⟨10,2,9⟩]
#guard checkResult1
end ControlsExamples.RouteAHoldToSoundAnimationAndVibration
```

`System.withLoops` keeps the first occurrence of each channel. It stops changed owners in that order, emits the game signals once, then starts replacements in the same channel order. An empty channel list passes through only the game signals. Select keys that identify what should keep playing. A key can have different meanings on different channels.

`withLoops_events` recovers the original game recording. `withLoops_commands` proves that selecting one configured channel gives its independent `trackLoop` recording. Omitted channels emit nothing. `withLoops_play` proves the resulting owner for each configured channel when playback starts from its initial owner.

# Handle a rejected confirmation
%%%
tag := "controls-handle-a-rejected-confirmation"
%%%

The game blocks restarts until tick 10. A hold confirms at tick 8. The menu reports the rejection once. Keeping the button down past tick 10 has no effect. A new hold succeeds at tick 18.

Import `Gamelib.Interaction.HoldConfirm`, `Gamelib.Interaction.Feedback`.

```lean
namespace ControlsExamples.HandleARejectedConfirmation
open Gamelib Gamelib.HoldConfirm

def game : System Nat (Timed Nat (Unit × Unit)) Nat where
  initial := 0
  step n e := if e.atTime < 10 then none else some ⟨n+1,[e.atTime]⟩

def menu := (system fun _ => {delay := 6}).pipe
  (game.withFeedback () fun _ _ e result =>
    ⟨(),if result.isNone then [e.atTime] else []⟩)

def sample (t : Nat) (down : Bool) : Timed Nat (Frame Unit Unit) :=
  ⟨t,⟨if down then [()] else [],fun _ => some ()⟩⟩

#guard (menu.replay [sample 2 true, sample 8 true, sample 10 true,
    sample 11 false, sample 12 true, sample 18 false]).any fun out =>
  out.state.2.1 == 1 && out.signals == [.inr 8,.inl 18]
end ControlsExamples.HandleARejectedConfirmation
```

With `controller.pipe game`, a rejected action fails the whole step. Wrapping the game in `withFeedback` lets the controller clear the hold. The game keeps its state and the feedback rule can emit a warning. Here `.inr` records the warning time and `.inl` records the restart time.

`System.pipe_withFeedback_endpoint` proves that the controller reaches the same state as it would alone. A backwards timestamp still fails. `HoldConfirm.no_retry` proves that after confirmation, valid frames without a new press leave the consumer unchanged and emit no further signals.

# Isolate one key in a recording
%%%
tag := "controls-isolate-one-key-in-a-recording"
%%%

A player holds jump from tick 0. Pressing dash at tick 3 delivers the scheduled jump hold. Cancellation at tick 6 clears both keys and discards any undelivered repeats. Dropping the dash press would also drop the update at tick 3.

Import `Gamelib.Interaction.Hold`.

```lean
namespace ControlsExamples.IsolateOneKeyInARecording
open Gamelib

def buttons := Hold.system fun (_ : String) =>
  {delay := 3, period := some ⟨2,by decide⟩}
def raw : Timeline Nat (Hold.Input String) :=
  [⟨0,.key ⟨"jump",true⟩⟩,⟨3,.key ⟨"dash",true⟩⟩,⟨6,.cancel⟩]
def jump := raw.map (Hold.isolateInput "jump")

#guard jump == [⟨0,.key ⟨"jump",true⟩⟩,⟨3,.tick⟩,⟨6,.cancel⟩]
#guard (buttons.replay jump).any fun out =>
  out.state.held.isEmpty && out.signals == [⟨3,"jump",.hold⟩]
end ControlsExamples.IsolateOneKeyInARecording
```

`Hold.isolateInput` replaces other keys' changes with ticks and retains cancellations. `Hold.isolate_run` proves that replay from the isolated state yields the original final clock, held entries for that key and all its signals in order. Both runs reject the same backward timestamps. The theorem applies to any initial state and input list.

# Fit hold delays and repeat periods
%%%
tag := "controls-fit-hold-delays-and-repeat-periods"
%%%

A menu should preview an item on a three-tick press and start scrolling on a four-tick press. Each `Hold.Trial` describes one press from rest through release. Count the first hold and each repeat, including events due at release. A tap counts as zero. Both count bounds are inclusive. Omit `maximum` to allow any count at or above `minimum`.

Import `Gamelib.Interaction.HoldTuning`.

```lean
namespace ControlsExamples.FitHoldDelaysAndRepeatPeriods
open Gamelib

def initial (_ : String) : Hold := {delay := 2,period := some ⟨2,by decide⟩}
def quick : Hold.Trial String String :=
  {id := "preview",key := "down",duration := 3,minimum := 0,maximum := some 0}
def long : Hold.Trial String String :=
  {id := "scroll",key := "down",duration := 4,minimum := 1}

#guard (Hold.tune initial .delay [quick,long]).toOption.any fun config =>
  (config "down").delay == 4 && config "up" == initial "up"

def three : Hold.Trial String String :=
  {id := "three steps",key := "down",duration := 9,minimum := 3,maximum := some 3}

#guard (Hold.tune initial .period [three]).toOption.any fun config =>
  (config "down").period.map Subtype.val == some 3 &&
    Hold.observed config "down" 20 9 == some 3

private def checkResult1 : Bool :=
  match Hold.tune initial .delay [quick,{long with duration := 3}] with
    | .ok _ => false
    | .error (key,a,b) => key == "down" && a.output == "preview" && b.output == "scroll"
#guard checkResult1

end ControlsExamples.FitHoldDelaysAndRepeatPeriods
```

Each call starts from `initial`. The delay example keeps the period fixed. The period example keeps the two-tick delay and schedules events at ticks 22, 25 and 28 for a press starting at 20. Tuning the period preserves disabled repeats. A request for multiple events on such a key fails.

`Hold.tune` checks keys in order of first appearance in the trials and keeps the original settings for absent keys. Here only the down key changes.

`Hold.tune` chooses the closest valid setting for each key. On failure it returns the key and two incompatible constraints. A single impossible trial may appear twice. `Trial.limit` calculates each range directly from the deadlines without generating the events. `Hold.tune_spec` connects a successful fit to `Hold.system` replay at any start time. For overlapping presses or cancellation, replay the full timeline separately.

# Fit a shared delay and period together
%%%
tag := "controls-fit-a-shared-delay-and-period-together"
%%%

Two menu buttons should behave alike. A press lasting three ticks should tap. At four ticks the first hold must fire. The first repeat must wait until tick seven. Starting from a delay and period of two ticks, changing either setting alone cannot meet all four requirements with one shared rule.

Import `Gamelib.Interaction.HoldTuning`.

```lean
namespace ControlsExamples.FitASharedDelayAndPeriodTogether
open Gamelib

def trials : List (Hold.Trial String String) :=
  [⟨"tap","up",3,0,some 0⟩,⟨"hold","up",4,1,some 1⟩,
   ⟨"wait","down",6,1,some 1⟩,⟨"repeat","down",7,2,some 2⟩]

#guard Hold.tuneRepeating trials 2 2 == some (Hold.repeating 4 3)
#guard (Hold.schedule trials).periods.accepts 3
#guard ((Hold.schedule trials).delays 3).accepts 4
#guard Hold.tuneRepeating (trials ++ [⟨"late","down",7,1,some 1⟩]) 2 2 == none
end ControlsExamples.FitASharedDelayAndPeriodTogether
```

`Hold.tuneRepeating` returns one repeating rule shared by every key in the list. It chooses the feasible period closest to the requested period, then the closest delay for that period. Use separate calls for groups that need different settings. Use `Hold.tune` to preserve disabled repeats.

# Check the time between events
%%%
tag := "controls-event-gaps"
%%%

Check a series of returns in milliseconds. Each return must follow the previous one
by 200 to 1000 ms. Both limits are valid.

Import `Gamelib.Time.Cadence.Trace`.

```lean
open Gamelib
#guard Cadence.checkGaps ⟨200,1000,by decide⟩ [0,200,1200]
#guard Cadence.firstGapViolation ⟨200,1000,by decide⟩ [0,200,399] == some (200,399)
#guard !Cadence.checkGaps ⟨0,1000,by decide⟩ [200,200]
#guard !Cadence.checkGaps ⟨0,1000,by decide⟩ [200]
```

{name Gamelib.Cadence.checkGaps}`Cadence.checkGaps` needs at least two times in strictly increasing order.
{name Gamelib.Cadence.firstGapViolation}`Cadence.firstGapViolation` returns the first invalid pair in input order.
It returns `none` if no pair exists or all pairs pass.

# Constrain a repeating event by its deadlines
%%%
tag := "controls-constrain-a-repeating-event-by-its-deadlines"
%%%

Use `Cadence.Schedule` for any sequence with a positive initial delay and a fixed positive period. Event zero occurs at the delay. Event `i` occurs at `delay + i * period`. Each bound specifies an ID, an event index and a tick. Here the first pulse must occur after tick 2 and by tick 4. The third must occur by tick 10.

Import `Gamelib.Time.Cadence`.

```lean
namespace ControlsExamples.ConstrainARepeatingEventByItsDeadlines
open Gamelib

def pulses : Cadence.Schedule String where
  after := [⟨"intro",0,2⟩]
  byTick := [⟨"start",0,4⟩,⟨"finish",2,10⟩]

#guard pulses.fit 4 5 == some (4,3)
#guard !pulses.periods.accepts 4
#guard (pulses.delays 3).accepts 3
end ControlsExamples.ConstrainARepeatingEventByItsDeadlines
```

`Schedule.periods_iff` proves that a period belongs to the computed range exactly when some delay satisfies every bound. `Schedule.delays_iff` gives the corresponding guarantee for a fixed period. The calculation pairs each lower bound, including the positive delay requirement, with each upper bound. It needs no search horizon.

If no pair of settings works, use `Band.conflict pulses.periodLimits` to identify incompatible ranges. Each row carries a lower and an upper bound ID. A missing lower ID denotes the positive delay requirement. The two rows can involve up to four bounds.

# Wait for a second tap
%%%
tag := "controls-wait-for-a-second-tap"
%%%

A single tap selects an item. A double tap opens it without first selecting it. Give the item button three ticks to receive a second tap. Let the back button respond immediately.

Import `Gamelib.Interaction.DoubleTap.Replay`.

```lean
namespace ControlsExamples.WaitForASecondTap
open Gamelib

def controls := DoubleTap.system (fun (_ : String) => {delay := 5})
  (fun k => if k == "item" then some 3 else none)

def tap (t : Nat) (k : String) : Timeline Nat (Hold.Input String) :=
  [⟨t,.key ⟨k,true⟩⟩,⟨t,.key ⟨k,false⟩⟩]

def gestures (xs : Timeline Nat (Hold.Input String)) :=
  (controls.replay xs).map fun out =>
    out.signals.map fun e => (e.atTime,e.event)

#guard gestures (tap 1 "item" ++ tap 4 "item") == some [(4,"item",.double)]
#guard gestures (tap 1 "item" ++ tap 2 "back" ++ [⟨9,.tick⟩]) ==
  some [(2,"back",.single),(5,"item",.single)]
#guard gestures (tap 1 "item" ++ [⟨4,.cancel⟩]) == some []
end ControlsExamples.WaitForASecondTap
```

`DoubleTap.system` takes the same raw input as `Hold.system`. The first argument sets each key's hold and repeat timing. The second sets the inclusive gap between *release* times for two short presses on the same key. Use `none` for immediate singles or `some 0` to pair only releases on the same tick. Holds and repeats pass through without consuming a pending tap.

After a first release at tick `t` with gap `n`, the single becomes due at `t + n + 1`. A second tap before that deadline consumes both taps and emits one double. A third starts a new pair. Send a tick through the final deadline to flush pending singles. Until then, the second component of the state lists pending deadlines and keys in first-release order.

A late update delivers singles at their original deadlines. Tied singles follow first-release order and precede other gestures due at the same time in that update. Cancellation clears pending singles and held keys, including events due since the last update. A backward timestamp rejects the step.

`DoubleTap.replay_count` proves the tap count for any accepted recording without cancellation. Count one per pending or emitted single and two per double to recover the number of taps recognized by `Hold.system`.

# Inspect pending taps for one key
%%%
tag := "controls-inspect-pending-taps-for-one-key"
%%%

The first dash release schedules a single at tick 4. A jump press at tick 4 delivers that single before cancellation at tick 5. Replace the jump press with a tick to preserve that update.

Import `Gamelib.Interaction.DoubleTap.Isolation`.

```lean
namespace ControlsExamples.InspectPendingTapsForOneKey
open Gamelib

def buttons := DoubleTap.system (fun (_ : String) => {delay := 6}) (fun _ => some 3)
def raw : Timeline Nat (Hold.Input String) :=
  [⟨0,.key ⟨"dash",true⟩⟩,⟨0,.key ⟨"dash",false⟩⟩,
   ⟨4,.key ⟨"jump",true⟩⟩,⟨5,.cancel⟩]

#guard (buttons.replay (raw.take 2)).any fun out =>
  out.state.2 == [⟨4,"dash"⟩] && out.signals.isEmpty
#guard (buttons.replay (raw.map (Hold.isolateInput "dash"))).any fun out =>
  out.state.2.isEmpty && out.signals == [⟨4,"dash",.single⟩]
end ControlsExamples.InspectPendingTapsForOneKey
```

`DoubleTap.isolate_replay` proves that replacing other keys' changes with ticks preserves the selected key's gesture order, timestamps, held entries and pending deadlines. Both replays reject the same backward timestamps. `DoubleTap.isolate_run` extends the result to any starting state projected with `DoubleTap.isolateState`. Both results keep the full clock, including every cancellation.

# Remove intermediate ticks from a replay
%%%
tag := "controls-remove-intermediate-ticks-from-a-replay"
%%%

A pending single is due at tick 4. The update at tick 4 delivers it before cancellation at tick 5. The earlier update at tick 1 can be removed.

Import `Gamelib.Interaction.DoubleTap.Recording`.

```lean
namespace ControlsExamples.RemoveIntermediateTicksFromAReplay
open Gamelib

def controls := DoubleTap.system (fun (_ : String) => {delay := 6}) (fun _ => some 3)
def raw : Timeline Nat (Hold.Input String) :=
  [⟨0,.key ⟨"dash",true⟩⟩,⟨0,.key ⟨"dash",false⟩⟩,
   ⟨1,.tick⟩,⟨4,.tick⟩,⟨5,.cancel⟩]

#guard Hold.compact raw == raw.take 2 ++ raw.drop 3
#guard (controls.replay (Hold.compact raw)).any fun out =>
  out.signals == [⟨4,"dash",.single⟩]

example : controls.replay (Hold.compact raw) = controls.replay raw :=
  DoubleTap.replay_compact _ _ _

def keys := Hold.system (fun (_ : String) => {delay := 6})
#guard (keys.replay (Hold.compact raw)).any fun out => out.signals == [⟨0,"dash",.tap⟩]
#guard (keys.replay (Hold.compact (Hold.press "dash" 3 2))).isNone

example : Hold.compact (Hold.compact raw) = Hold.compact raw :=
  Hold.compact_idem raw
end ControlsExamples.RemoveIntermediateTicksFromAReplay
```

{name Gamelib.Hold.compact}`Hold.compact` serves both controllers. The hold controller reports the release at tick 0. The double-tap controller waits until tick 4 for a partner. Removing the update at tick 4 would let cancellation discard the pending single.

The compactor drops a tick when its timestamp falls between the current clock and the next update and that update does not cancel input. Both endpoints count as between. It keeps the final tick and the last tick before each cancellation. For replay from a saved state `s`, use `Hold.compactFrom s.now` or `Hold.compactFrom s.1.now`.

{name Gamelib.Hold.compactFrom_filter_nonTick}`Hold.compactFrom_filter_nonTick` proves that key changes and cancellations retain their order and repetitions. {name Gamelib.Hold.compactFrom_idem}`Hold.compactFrom_idem` proves that another pass with the same starting clock leaves the recording unchanged.

`replay_compact` and `compactFrom_eq` prove equality of the entire replay result, including rejection of backward timestamps. A signal can reach the caller on a later update with its original timestamp. Keep the original recording when testing delivery on a particular frame.

# Fit a double-tap gap and a single-tap deadline
%%%
tag := "controls-fit-a-double-tap-gap-and-a-single-tap-deadline"
%%%

A dash should trigger on two releases three ticks apart. Releases five ticks apart should stay separate. Players should wait at most four ticks for a single. These requirements leave one choice for dash.

Import `Gamelib.Interaction.DoubleTapTuning`.

```lean
namespace ControlsExamples.FitADoubleTapGapAndASingleTapDeadline
open Gamelib

def trials : List (DoubleTap.Trial String String) :=
  [⟨"fast","dash",.pair 3⟩,⟨"slow","dash",.separate 5⟩,
   ⟨"response","dash",.singleWithin 4⟩,⟨"instant","menu",.singleAt 0⟩]

def current (_ : String) := some 6

#guard DoubleTap.gapForLatency 0 == none
#guard DoubleTap.gapForLatency 1 == some 0
#guard (DoubleTap.firstFailedTrial? current trials).map DoubleTap.Trial.id == some "slow"

private def checkResult1 : Bool :=
  match DoubleTap.tune current trials with
    | .ok gap => gap "dash" == some 3 && gap "menu" == none && gap "jump" == some 6 &&
        (DoubleTap.firstFailedTrial? gap trials).isNone
    | .error _ => false
#guard checkResult1

private def checkResult2 : Bool :=
  match DoubleTap.tune current (⟨"faster","dash",.singleWithin 3⟩ :: trials) with
    | .error (a,b) => [a.id,b.id].contains "fast" && [a.id,b.id].contains "faster"
    | .ok _ => false
#guard checkResult2

end ControlsExamples.FitADoubleTapGapAndASingleTapDeadline
```

Use `firstFailedTrial?` to check settings in trial order. The six-tick gap pairs releases five ticks apart, so the first failure is `slow`. The four-tick deadline also fails. `tune_passes` proves that a successful fit passes every supplied trial.

`DoubleTap.tune` minimizes the change in single-tap latency independently for each key. Latency is zero for `none` and `n + 1` ticks for `some n`. Use `singleWithin t` for a maximum delay and `singleAt t` for an exact delay from release. Pairing releases three ticks apart requires at least four ticks of latency. A three-tick deadline conflicts with that pair even if every other trial is removed.

`DoubleTap.tune` groups trials by key and checks keys in order of first appearance. Jump has no trials, so it keeps its six-tick gap.

`tune_spec` proves optimality or identifies two incompatible trials for the same key. `replay_pair` and `replay_single` prove the event times for isolated zero-duration taps starting at tick zero.

# Choose which taps form a double
%%%
tag := "controls-choose-which-taps-form-a-double"
%%%

Four taps arrive on the same key at ticks 0, 3, 5 and 5. The first should stay single, the middle two should pair, and the last should start a new single. The gap must be less than three ticks and at least two ticks.

Import `Gamelib.Interaction.DoubleTapTuning`.

```lean
namespace ControlsExamples.ChooseWhichTapsFormADouble
open Gamelib Gamelib.DoubleTap

def groups : List (Group String) :=
  [{id := "first", delay := 0},
   {id := "middle", delay := 3, second := some 2},
   {id := "last", delay := 0}]

def trials := Group.trialsFor "dash" groups

#guard trials == [⟨"first","dash",.separate 3⟩,⟨"middle","dash",.pair 2⟩]
private def checkResult1 : Bool :=
  match tune (fun _ => some 6) trials with
    | .error _ => false
    | .ok gap =>
      let wait := latency (gap "dash")
      let raw := Group.inputs "dash" wait 0 groups
      let expected := Group.forecast "dash" wait 0 groups
      let controls := DoubleTap.system (fun _ => {delay := 5}) gap
      gap "dash" == some 2 && (controls.replay raw).any fun result =>
        result.state == expected.state && result.signals == expected.signals &&
        expected.signals.map (fun e => (e.atTime,e.event.2)) ==
          [(3,.single),(5,.double),(8,.single)]
#guard checkResult1
end ControlsExamples.ChooseWhichTapsFormADouble
```

Each `delay` measures ticks from the previous group's last release, starting at the recording's initial tick. Set `second := some d` for a double with releases `d` ticks apart. After a double, the very next tap can start a group on that same tick. The final single imposes no constraint on the gap.

Combine recordings by appending their trial lists. Give each group a distinct ID so a conflict points to the two groups involved.

`Group.forecast` computes the signal times and final state for the requested grouping. A single fires at its release time plus the latency. A double fires on the second release. The final tick clears pending singles. An incompatible gap can produce a different grouping, so use the fitted gap when forecasting.

`Group.forecast_iff` proves that the controller matches the forecast exactly when the trials hold. `Group.tune_forecast` gives this guarantee for any successful fit that includes the trials. The proofs cover any number of zero-duration taps on one key starting from an idle controller.

# Check press durations against a tap sequence
%%%
tag := "controls-check-press-durations-against-a-tap-sequence"
%%%

A single tap ends at tick 3. The next press starts at tick 5 and ends at tick 8. The first single comes due at tick 7, while the key is down. The next update delivers that single with timestamp 7. The releases at ticks 8 and 10 form a double.

Import `Gamelib.Interaction.DoubleTapTuning`.

```lean
namespace ControlsExamples.CheckPressDurationsAgainstATapSequence
open Gamelib Gamelib.DoubleTap

def groups : List (Group String) :=
  [{id := "first", delay := 3}, {id := "pair", delay := 5, second := some 2}]
def lengths (id : String) : Group.Durations :=
  if id == "first" then {first := 3} else {first := 3, second := 2}
def hold (_ : String) : Hold := {delay := 4}
def gap (_ : String) := some 3

private def checkResult1 : Bool :=
  match Group.recording hold gap "dash" lengths groups 0 with
    | .error _ => false
    | .ok raw =>
      ((DoubleTap.system hold gap).replay raw).any fun out =>
        out.signals.map (fun e => (e.atTime,e.event.2)) == [(7,.single),(10,.double)]
#guard checkResult1

private def checkResult2 : Bool :=
  match Group.recording hold gap "dash" (fun _ => ⟨1,3⟩) groups 0 with
    | .error (stroke,.overlap) => stroke.id == "pair" && stroke.second
    | _ => false
#guard checkResult2
end ControlsExamples.CheckPressDurationsAgainstATapSequence
```

`Group.recording` keeps the release times fixed and moves each press earlier by its duration. Each press must start at or after the previous release, or at or after the initial tick for the first press. A press may begin on the same tick as the preceding release. If a duration exceeds the available interval, the first error is `.overlap`. Otherwise a duration at least as long as the hold delay gives `.hold`. Use `Hold.system` or `DoubleTap.system` directly for recordings that intentionally contain holds.

`Group.Stroke.record_spec` identifies the first invalid press. A successful recording checks the press durations only. `Group.recording_eq` proves that the resulting single-key replay preserves all signals and the final state of the zero-duration version. `Group.recording_iff` proves that this replay matches the forecast exactly when the release trials hold.

# Replay overlapping keys
%%%
tag := "controls-replay-overlapping-keys"
%%%

Two buttons can be down at once. Here the player presses both at tick zero, releases jump at tick 2 and releases dash at tick 4. Both singles fall due at tick 6. Jump fires first because its release entered the pending list first.

Import `Gamelib.Interaction.DoubleTapTracks.Replay`.

```lean
namespace ControlsExamples.ReplayOverlappingKeys
open Gamelib Gamelib.DoubleTap

def hold (_ : String) : Hold := {delay := 5}
def gap (key : String) := if key == "jump" then some 3 else some 1

def tracks : List (KeyTrack String Nat) :=
  [{key := "dash", groups := [{id := 0, delay := 4}], durations := fun _ => ⟨4,0⟩},
   {key := "jump", groups := [{id := 1, delay := 2}], durations := fun _ => ⟨2,0⟩}]

private def checkResult1 : Bool :=
  match KeyTrack.audit hold gap tracks with
    | .ok none => true
    | _ => false
#guard checkResult1

def jump : Output String := ⟨6,"jump",.single⟩
def dash : Output String := ⟨6,"dash",.single⟩

private def checkResult2 : Bool :=
  match KeyTrack.compare hold gap tracks [dash,jump] with
    | .ok (some d) => d.index == 0 && d.expected == some dash && d.actual == some jump
    | _ => false
#guard checkResult2
end ControlsExamples.ReplayOverlappingKeys
```

Use one track per key. The optional `start` offsets the entire track. Durations default to zero. `KeyTrack.combine` rejects a duplicate key or an invalid press in declaration order. It sorts raw inputs by tick, retaining each track's final tick. Simultaneous inputs keep track order and their order within the track. `KeyTrack.play` runs this sequence through one controller.

Pass `KeyTrack.trials tracks` to `DoubleTap.tune` to fit all keys. Use `audit` to compare each key's timestamps and gestures to its forecast. It reports the first failing track in declaration order and the first difference within that key. Use `compare` to require a specific order across keys. Both return `.ok none` on a match. `TraceDiff.find_spec` proves that all events before the zero-based difference index match. A missing expected or actual event means that side ended first.

# Fit and verify overlapping keys
%%%
tag := "controls-fit-and-verify-overlapping-keys"
%%%

Use `KeyTrack.fit` to choose gaps that reproduce each key’s forecast in a combined replay. The dash releases below are three ticks apart, so pairing them requires a single-tap latency of at least four ticks. Jump must respond immediately.

Import `Gamelib.Interaction.DoubleTapTracks.Fit`.

```lean
namespace ControlsExamples.FitAndVerifyOverlappingKeys
open Gamelib Gamelib.DoubleTap

def tracks : List (KeyTrack String String) :=
  [{key := "dash", groups := [{id := "double", delay := 1, second := some 3}]},
   {key := "jump", groups := [{id := "jump", delay := 2}]}]

def hold (_ : String) : Hold := {delay := 5}
def old (_ : String) := some 1

private def checkResult1 : Bool :=
  match KeyTrack.fit hold old tracks [⟨"instant","jump",.singleAt 0⟩] with
    | .ok next => next "dash" == some 3 && next "jump" == none && next "menu" == old "menu"
    | .error _ => false
#guard checkResult1

private def checkResult2 : Bool :=
  match KeyTrack.fit hold old tracks [⟨"fast","dash",.singleWithin 3⟩] with
    | .error (.conflict a b) => [a.id,b.id].contains "double" && [a.id,b.id].contains "fast"
    | _ => false
#guard checkResult2

def duplicateRejected : Bool :=
  match KeyTrack.fit hold old (tracks ++ tracks) [] with
  | .error (.recording (.duplicate key)) => key == "dash"
  | _ => false

#guard duplicateRejected

end ControlsExamples.FitAndVerifyOverlappingKeys
```

Pass `[]` when there are no extra requirements. `fit` checks timing conflicts first, then recording errors such as duplicate keys and overlapping presses on the same key. A `.conflict` identifies two requirements that no setting can satisfy. A `.recording` error identifies the duplicate key or rejected stroke.

Compiled `KeyTrack.fit` checks for duplicate keys with a hash set and validates each recording in track order without running the combined replay. The repeated track list fails on the second dash track.

`KeyTrack.fit_exists_iff` gives the two conditions for success. The tracks must form a valid recording with distinct keys, and some assignment of gaps must meet every timing requirement. `KeyTrack.fit_iff` proves that the chosen gaps minimize the latency change for each key and reproduce the forecasts in the combined replay.

`KeyTrack.play_track` proves that each track meeting its own timing requirements produces its predicted events, even if another track misses its target. If every trial fits, `KeyTrack.audit_eq_of_fits` rules out discrepancies. Duplicate keys and invalid strokes still produce the same errors as `combine`. You can use this guarantee with gaps you chose yourself.

Import `Gamelib.Interaction.DoubleTapTracks.Isolation`.

```lean
namespace ControlsExamples.CheckChosenGaps
open Gamelib Gamelib.DoubleTap

example (hold : String → Hold) (gap : String → Option Nat)
    (tracks : List (KeyTrack String Nat))
    (fits : ∀ r ∈ KeyTrack.trials tracks, r.want.fits (gap r.key))
    (valid : ∃ raw, KeyTrack.combine hold gap tracks = .ok raw) :
    KeyTrack.audit hold gap tracks = .ok none := by
  obtain ⟨raw, merged⟩ := valid
  rw [KeyTrack.audit_eq_of_fits hold gap tracks fits, merged]
  rfl

end ControlsExamples.CheckChosenGaps
```

Compiled `fit` checks the strokes directly and skips sorting and replay. Lean proves that this returns the same result as the full check and that `fit` cannot return `.mismatch`. Use `KeyTrack.audit` to diagnose a manually chosen gap and `KeyTrack.compare` to check the order of different keys' events at the same tick.

# Buffer an action until it becomes available
%%%
tag := "controls-buffer-an-action-until-it-becomes-available"
%%%

A player presses jump two ticks before landing. The action can wait for two ticks. At the landing tick the game accepts it, starts the next jump and emits the execution time.

Import `Gamelib.Interaction.Buffer`.

```lean
namespace ControlsExamples.BufferAnActionUntilItBecomesAvailable
open Gamelib

def movement : System Nat (Timed Nat String) Nat where
  initial := 10
  step landing input :=
    if input.event == "jump" && landing ≤ input.atTime then
      some ⟨input.atTime + 5,[input.atTime]⟩
    else none

def controls := InputBuffer.system movement (fun _ => 2) 1

def ground : Interval Nat := ⟨10,12,by decide⟩
def contact := ground.toWindow
#guard contact.stop == 13 && contact.toInterval.last == 12
#guard InputBuffer.firstEligible? contact 8 2 0 (some 11) == some 10
#guard InputBuffer.firstEligible? contact 8 2 0 (some 10) == none
#guard InputBuffer.firstEligible? contact 13 0 1 == some 13

#guard (controls.replay [⟨8,.submit "jump"⟩,⟨10,.tick⟩]).any fun out =>
  out.state.game == 15 && out.state.pending.isEmpty &&
    out.signals.map (·.outcome) == [.executed [10]]
#guard (controls.replay [⟨8,.submit "jump"⟩,⟨11,.tick⟩]).any fun out =>
  out.state.game == 10 && out.signals.map (·.outcome) == [.expired]
def contactWindow (start : Nat) (assist : Bool) :=
  Window.ofBounds? start (if assist then 14 else 10)
#guard (contactWindow 10 false).isNone
#guard (contactWindow 10 true).map (·.active 13) == some true
end ControlsExamples.BufferAnActionUntilItBecomesAvailable
```

Use {name Gamelib.Window.ofBounds?}`Window.ofBounds?` for bounds from settings or input.
The stop tick is exclusive. A stop at or before the start gives no window.
Use {name Gamelib.Interval.toWindow}`Interval.toWindow` to keep the last contact tick.
Here, tick 12 counts as contact and tick 13 needs grace.
{name Gamelib.Window.toInterval}`Window.toInterval` restores the closed bounds.
For one press, use {name Gamelib.InputBuffer.firstEligible?}`InputBuffer.firstEligible?` to find the earliest eligible tick.
The lifetime includes its last tick. A release cancels the action at the release tick.
The last example extends contact by one tick.
{name Gamelib.InputBuffer.firstEligible_spec}`InputBuffer.firstEligible_spec` proves that no earlier tick qualifies.
The queue still needs a dispatch at that tick.

The game receives the time of each attempt. Returning `none` leaves the action blocked. Supply an inclusive lifetime per action and a maximum number of waiting requests. Each `.submit` or `.tick` does three things in order.

1. Report requests past their deadlines as `.expired`. The deadline is the submission time plus the action's lifetime.
2. Try requests in arrival order, including the new submission. Execute the first one the game accepts. Older blocked requests stay in the queue.
3. Keep the oldest remaining requests up to capacity. Report the excess as `.overflow`. Capacity zero still allows immediate execution.

Each input allows at most one execution. Equal timestamps follow input order. A backward timestamp rejects the step. Send ticks when the game should retry blocked actions. Skipping directly from tick 8 to tick 11 in the example misses the opportunity at tick 10. Use `.cancel` on a context change to report all pending requests as `.cancelled` without attempting them.

Each report contains the original timed request, the decision time and the outcome. `InputBuffer.select_spec` proves that all requests skipped before the chosen action were blocked. `dispatch_timing` checks the capacity and deadlines. `replay_correct` accounts for all request occurrences, including duplicates, across reports and the final queue. It also proves that replaying `out.signals.filterMap InputBuffer.Report.action?` reproduces the game state and the events in `out.signals.flatMap InputBuffer.Report.signals`.

# Tune a buffer without changing a replay
%%%
tag := "controls-tune-a-buffer-without-changing-a-replay"
%%%

A jump request waits from tick 0 through tick 2. At tick 4 the game reports that the request expired. The recording establishes a minimum lifetime of 2 and an exclusive upper bound of 4. A second request overflowed at tick 1, so capacity must stay at one.

Import `Gamelib.Interaction.BufferTuning`.

```lean
namespace ControlsExamples.TuneABufferWithoutChangingAReplay
open Gamelib

def movement : System Unit (Timed Nat String) Unit where
  initial := ()
  step _ input := if input.atTime ≥ 4 then some ⟨(),[]⟩ else none

def sample : Timeline Nat (InputBuffer.Input String) :=
  [⟨0,.submit "jump"⟩,⟨1,.submit "dash"⟩,⟨2,.tick⟩,⟨4,.tick⟩]

#guard (InputBuffer.profile movement (fun _ => 2) 1 sample).any fun b =>
  let jump := b.forAction "jump"
  let dash := b.forAction "dash"
  jump.first == 2 && jump.stop == some 4 && jump.closest? 8 == some 3 &&
  dash.first == 0 && dash.stop.isNone &&
  b.capacity.first == 1 && b.capacity.stop == some 2 &&
  b.accepts (fun a => if a == "jump" then 3 else 0) 1

def baseline := InputBuffer.profile movement (fun _ => 2) 1 sample
def dashWait := InputBuffer.profile movement (fun _ => 2) 1
  [⟨0,.submit "dash"⟩,⟨2,.tick⟩]
def lateJump := InputBuffer.profile movement (fun _ => 4) 1 sample

private def checkResult1 : Bool :=
  baseline.any fun b => dashWait.any fun d =>
    let target := fun a => if a == "jump" then 8 else if a == "dash" then 0 else 6
    match InputBuffer.Bounds.tune [("base",b),("dash",d)] target 4 with
    | .ok (times,size) =>
      times "jump" == 3 && times "dash" == 2 && times "sprint" == 6 && size == 1
    | _ => false
#guard checkResult1

private def checkResult2 : Bool :=
  baseline.any fun b => lateJump.any fun j =>
    match InputBuffer.Bounds.tune [("base",b),("late",j)] (fun _ => 2) 1 with
    | .error (.lifetime "jump",a,c) =>
      a.output == "late" && a.first == 4 && c.output == "base" && c.stop == some 4
    | _ => false
#guard checkResult2

end ControlsExamples.TuneABufferWithoutChangingAReplay
```

`profile` processes the reference inputs once. It returns `none` for a backward timestamp. For valid recordings, `Bounds.accepts` checks a candidate lifetime function and capacity together. Use `forAction` to inspect one action. An action that never appeared has the full range. A cancellation clears pending requests without testing their age.

`profile_spec` characterizes equality of the entire `recordFrom` trace. It includes the queue, game state and reports after every input. Two settings can reach the same final game state while producing different intermediate queues. `profile_replay` proves that accepted settings also preserve the final replay result. These guarantees apply to the supplied recording.

Use `Bounds.combine` to intersect profiles for several recordings. For each range, `first` is inclusive and `stop` is exclusive. Check a proposed configuration with `accepts` because profiles from different settings can conflict. If any configuration works, `Bounds.minimum` proves that the smallest capacity and all smallest lifetimes work together.

# Resolve conflicts between buffer recordings
%%%
tag := "controls-resolve-conflicts-between-buffer-recordings"
%%%

Pass labeled profiles to `InputBuffer.Bounds.tune` with the current lifetime function and capacity. In the {ref "controls-tune-a-buffer-without-changing-a-replay"}[buffer example], the base recording permits a jump lifetime of 2 or 3 ticks. The dash recording requires at least 2 ticks for a dash. Starting at 8 and 0 respectively gives 3 and 2. Capacity drops from 4 to 1 to preserve the overflow.

`InputBuffer.Bounds.tune` checks capacity first, then action lifetimes in order of first occurrence across the profiles. An unconstrained action keeps its current lifetime, so sprint stays at 6 ticks.

The late jump recording requires at least 4 ticks, while the base recording requires fewer than 4. The error contains the affected setting and both incompatible ranges. Read each range's `output` for the recording label. Use distinct labels to tell the sources apart. A capacity conflict returns `.capacity` in place of `.lifetime action`.

`Bounds.tune_spec` proves that a successful result satisfies every supplied profile and minimizes the absolute change to each setting independently. A conflict rules out every configuration. For other independent natural-number settings, `Band.fit` takes a list of key and range pairs and a function giving the current value for each key.

`Band.fit` needs hashable keys. It groups the restrictions, computes one range per key and stores the fitted values. A query for an absent key calls your target function directly. Keys follow their first occurrence in the input.

Import `Gamelib.Logic.Bands.Repair`.

```lean
namespace ControlsExamples.FitLifetimes
open Gamelib

def limits : List (String × Band Unit) :=
  [("jump",⟨"base",2,some 4,()⟩),("dash",⟨"dash",2,none,()⟩)]
def current (key : String) := if key == "jump" then 8 else 0

private def fitted : Bool :=
  match Band.fit limits current with
  | .ok values => values "jump" == 3 && values "dash" == 2 && values "other" == 0
  | .error _ => false
#guard fitted

def shortDash := limits ++ [("dash",⟨"expire",0,some 2,()⟩)]
def longDash := shortDash ++ [("dash",⟨"extend",5,none,()⟩)]
def combined := longDash ++ [("jump",⟨"late",4,none,()⟩)]

#guard Band.singleRemovals limits == []
#guard Band.singleRemovals shortDash == [1,2]
#guard Band.singleRemovals longDash == [2]
#guard Band.singleRemovals combined == []

private def jumpConflict : Bool :=
  match Band.fit combined current with
  | .error (key,a,b) => key == "jump" && a.label == "late" && b.label == "base"
  | .ok _ => false

#guard jumpConflict

#guard (Band.firstConflict? limits).isNone
private def dashConflict : Bool :=
  (Band.firstConflict? combined).any fun (i,key,a,b) =>
    i == 2 && key == "dash" && a.label == "dash" && a.first == 2 &&
      b.label == "expire" && b.stop == some 2

#guard dashConflict

example {i : Nat} {key : String} {a b : Band Unit}
    (hit : Band.firstConflict? combined = some (i,key,a,b)) (ticks : Nat) :
    ¬ (a.accepts ticks ∧ b.accepts ticks) :=
  (Band.firstConflict?_witness combined hit).2 ticks

example (i : Nat) (hit : i ∈ Band.singleRemovals longDash) :
    Band.Feasible (longDash.eraseIdx i) :=
  ((Band.mem_singleRemovals_iff longDash i).mp hit).2
end ControlsExamples.FitLifetimes
```

`Band.fit` reports jump because it appears first and has incompatible limits. To find the first row that makes a setting impossible, use `Band.firstConflict?`. Row 2 (counting from zero) requires a dash lifetime below 2 ticks. Row 1 already requires at least 2. The reported pair excludes the later five-tick minimum. {name Gamelib.Band.firstConflict?_spec}`Band.firstConflict?_spec` proves that the earlier rows admit a solution and adding this row rules out every solution. {name Gamelib.Band.firstConflict?_witness}`Band.firstConflict?_witness` shows that the pair contains this row and that no value satisfies both limits.

Use {name Gamelib.Band.singleRemovals}`Band.singleRemovals` to find each row whose removal would restore a solution for all keys. The indices start at zero and appear in ascending order. In `shortDash`, removing either row 1 or row 2 works. After the five-tick minimum, only removing row 2 works. Once jump also conflicts, no single removal suffices.

You also get an empty list when the original constraints already admit a solution, as in `limits`. Check `Band.firstConflict?` to tell the two cases apart. {name Gamelib.Band.mem_singleRemovals_iff}`Band.mem_singleRemovals_iff` gives the exact conditions for an index to appear.

When no single deletion works, choose which rows to keep. Start by counting each row once, then mark deadlines that must hold.

Import `Gamelib.Logic.Bands.Priority`.

```lean
namespace ControlsExamples.RequiredLifetimes
open Gamelib

def combined : List (String × Band Unit) :=
  [("jump",⟨"base",2,some 4,()⟩), ("dash",⟨"dash",2,none,()⟩),
   ("dash",⟨"expire",0,some 2,()⟩), ("dash",⟨"extend",5,none,()⟩),
   ("jump",⟨"late",4,none,()⟩)]

#guard (Band.bestSettings combined).runMany ["jump","dash","other","jump"] == [2,5,0,2]
#guard Band.minimumRemovals combined == [2,4]
#guard Band.rejectedIndices combined (fun _ => 5) == [0,2]

example (values : String → Nat) :
    (Band.minimumRemovals combined).length ≤ (Band.rejectedIndices combined values).length :=
  Band.minimumRemovals_le combined values

#guard (Band.maximumFeasible combined).map (·.2.label) == ["base","dash","extend"]

example : Band.maximumFeasible combined = eraseIndices combined (Band.minimumRemovals combined) :=
  Band.maximumFeasible_eq combined

example : Band.Feasible (Band.maximumFeasible combined) :=
  Band.maximumFeasible_feasible combined

example {kept : List (String × Band Unit)} (sub : kept.Sublist combined) (ok : Band.Feasible kept) :
    kept.length ≤ (Band.maximumFeasible combined).length :=
  Band.maximumFeasible_longest combined sub ok

def required := eraseIndices combined [0,1,3]
def preferences := Band.maximumFeasible combined ++ [("dash",⟨"grace",1,none,()⟩)]

private def preserveDeadlines : Bool :=
  match Band.fitRequired required preferences with
  | .ok values => values.runMany ["jump","dash"] == [4,1] &&
      Band.rejectedIndices preferences values.run == [0,1,2]
  | .error _ => false

#guard preserveDeadlines

private def conflictLabels {A : Type} (result : Except (String × Band Unit × Band Unit) A) :=
  match result with
  | .error (key,a,b) => some (key,a.label,b.label)
  | .ok _ => none

#guard conflictLabels (Band.fitRequired combined preferences) == some ("jump","late","base")
#guard conflictLabels (Band.fitRequired combined preferences) ==
  conflictLabels (Band.fit combined (fun _ => 0))
end ControlsExamples.RequiredLifetimes
```

{name Gamelib.Band.bestSettings}`Band.bestSettings` caches the smallest value per key that satisfies the most rows. A five-tick dash meets both minimums. Jump can satisfy either recording, so the tie goes to two ticks. {name Gamelib.Memoized.runMany}`Memoized.runMany` preserves the order and duplicates in a batch of queries. The unlisted key `other` gets zero.

{name Gamelib.Band.minimumRemovals}`Band.minimumRemovals` rejects rows 2 and 4. Setting both lifetimes to five ticks rejects rows 0 and 2 instead. {name Gamelib.Band.minimumRemovals_le}`Band.minimumRemovals_le` proves that no settings reject fewer rows. Each restriction costs one, even when several come from the same recording.

{name Gamelib.Band.maximumFeasible}`Band.maximumFeasible` keeps `base`, `dash` and `extend` in order. Apply {name Gamelib.eraseIndices}`eraseIndices` once to the original positions for the same result. Removing row 2 first would shift row 4 to position 3. The last two proofs show that these rows can hold together and no longer feasible sublist exists.

To protect `expire` and `late`, pass them to {name Gamelib.Band.fitRequired}`Band.fitRequired` as requirements. Jump must last at least four ticks. Dash must expire before two ticks. A one-tick dash meets `grace` and rejects rows 0, 1 and 2 of `preferences`. {name Gamelib.Band.fitRequired_spec}`Band.fitRequired_spec` guarantees the fewest optional rejections among legal settings.

If some preferences matter more than others, give each one a point value.

Import `Gamelib.Logic.Bands.WeightedFit`.

```lean
namespace ControlsExamples.WeightedLifetimes
open Gamelib

def required : List (String × Band Unit) :=
  [("jump",⟨"late",4,none,()⟩), ("dash",⟨"expire",0,some 2,()⟩)]
def dashTrials : List (String × Band Nat) :=
  [("dash",⟨"turn",0,some 1,1⟩), ("dash",⟨"stop",0,some 1,1⟩),
   ("dash",⟨"dodge",1,some 2,3⟩), ("dash",⟨"extend",2,none,10⟩)]

def tiedTrials := dashTrials ++ [("dash",⟨"brake",0,some 1,1⟩), ("jump",⟨"extra",7,none,0⟩)]

#guard (Band.fitWeighted (fun _ => 1) required dashTrials).toOption.any fun result =>
  result.runMany ["jump","dash"] == [4,0] && Band.satisfiedWeight id dashTrials result.run == 2

private def scores : Bool := Id.run do
  let .ok prepared := Band.prepareWeighted (id : Nat → Nat) required | return false
  let [first,tied] := prepared.runMany [dashTrials,tiedTrials] | return false
  return first.runMany ["jump","dash"] == [4,1] && tied.runMany ["jump","dash"] == [4,0] &&
    Band.satisfiedWeight id dashTrials first.run == 3 && Band.satisfiedWeight id tiedTrials tied.run == 3

#guard scores
#guard Band.satisfiedWeight id tiedTrials (fun key => if key == "jump" then 7 else 1) == 3

example (result : Memoized String Nat) :
    Band.fitWeighted id required.reverse tiedTrials.reverse = .ok result ↔
      Band.fitWeighted id required tiedTrials = .ok result :=
  Band.fitWeighted_perm id (List.reverse_perm required) (List.reverse_perm tiedTrials) result

def incompatible := required ++ [("dash",⟨"extend",5,none,()⟩), ("jump",⟨"base",2,some 4,()⟩)]

private def conflict (rows : List (String × Band Unit)) :=
  match Band.fitWeighted id rows dashTrials with
  | .error (key,a,b) => some (key,a.label,b.label)
  | .ok _ => none

#guard conflict incompatible == some ("jump","late","base")
#guard conflict (incompatible.drop 1 ++ incompatible.take 1) == some ("dash","extend","expire")

example {O : Type} (weight : O → Nat) (rows : List (String × Band O))
    (bad : String × Band Unit × Band Unit) :
    Band.fitWeighted weight incompatible rows = .error bad ↔
      Band.feasibleRanges incompatible = .error bad :=
  Band.fitWeighted_error_iff weight incompatible rows bad
end ControlsExamples.WeightedLifetimes
```

For `dashTrials`, each row stores its point value in `output`. With unit weights, a zero-tick dash wins by satisfying `turn` and `stop`. Using the point values instead gives a one-tick dash that satisfies `dodge` for three points. The ten-point `extend` trial needs at least two ticks, which `expire` forbids.

Use {name Gamelib.Band.prepareWeighted}`Band.prepareWeighted` to check the required rows once. Here `id` reads each optional row’s point value. The call to `prepared.runMany` fits `dashTrials` and `tiedTrials` in that order. {name Gamelib.Band.prepareWeighted_ok}`Band.prepareWeighted_ok` proves that each result agrees with a separate call to {name Gamelib.Band.fitWeighted}`Band.fitWeighted`.

{name Gamelib.Band.satisfiedWeight}`Band.satisfiedWeight` sums the points for satisfied optional rows. {name Gamelib.Band.fitWeighted_spec}`Band.fitWeighted_spec` proves that a successful fit meets every requirement and achieves the highest possible score under those requirements.

Adding `brake` brings a zero-tick dash up to three points, tying a one-tick dash. The seven-tick jump preference has zero weight. {name Gamelib.Band.fitWeighted_le_of_eq}`Band.fitWeighted_le_of_eq` shows that the fitter picks the smallest value for each key among all legal settings with the best score. Here it picks four ticks for jump and zero for dash.

{name Gamelib.Band.fitWeighted_perm}`Band.fitWeighted_perm` preserves the entire successful result when you reorder either list or both.

Adding `extend` and `base` makes both keys infeasible. The fitter checks keys in order of first appearance, so it reports the jump conflict even though dash becomes infeasible sooner. {name Gamelib.Band.fitWeighted_error_iff}`Band.fitWeighted_error_iff` proves that the error matches the required range check for any optional rows and weights. The compiled fitter skips optional scoring when this check fails. Moving the first row of `incompatible` to the end puts dash first, so the fitter reports `extend` and `expire` instead.

# Show legal settings before the player chooses a value
%%%
tag := "controls-show-legal-settings"
%%%

A jump buffer must last at least two ticks and expire before tick five. A dash buffer needs at least one tick. Read the ranges before choosing a default or setting the endpoints of a slider.

Import `Gamelib.Logic.Bands.Conflict`.

```lean
namespace ControlsExamples.BufferRanges
open Gamelib

def rules : List (String × Band Unit) :=
  [("jump",⟨"early press",2,none,()⟩),
   ("dash",⟨"minimum",1,none,()⟩),
   ("jump",⟨"expired press",0,some 5,()⟩)]

def choices := Band.feasibleRanges rules
def endpoints := choices.toOption.map fun ranges =>
  ranges.map fun (entry : String × Band Unit) =>
    (entry.1,entry.2.first,entry.2.stop)

#guard endpoints == some [("jump",2,some 5),("dash",1,none)]

def conflict := Band.feasibleRanges (rules ++ [("jump",⟨"late press",5,none,()⟩)])
private def reportsConflict : Bool :=
  match conflict with
  | .error (key,a,b) => key == "jump" && a.label == "late press" && b.label == "expired press"
  | .ok _ => false
#guard reportsConflict
end ControlsExamples.BufferRanges
```

The jump slider can offer 2, 3 and 4. The dash rules supply no upper bound. Choose a display limit if the control needs one. The output lists each constrained key once, in order of first appearance. An empty input gives an empty list.

`Band.feasibleRanges` groups the rows once by hashable key. It returns the ranges or the first conflicting key with a pair of rules. By `Band.feasibleRanges_spec`, each range contains its lower endpoint and accepts exactly the values that satisfy all rules for that key. Use `Band.closest?` on a returned range to preview several candidate values. By `Band.fit_ranges_eq`, looking up the range and choosing its closest value gives the same result as `Band.fit`. Keep the target value for a key with no range.
