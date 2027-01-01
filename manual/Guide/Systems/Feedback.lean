import VersoManual
import Gamelib.Interaction.SRGB
import Gamelib.Presentation.Feedback.Plan
import Gamelib.Presentation.Feedback.Rules
import Gamelib.Presentation.RGB
import Gamelib.Simulation.Recording
import Gamelib.Time.Schedule.Quota
import Gamelib.Verification.Cues.Recording

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Feedback, contrast and playback" =>
%%%
tag := "systems-feedback-and-playback"
%%%

Check that each event gets its sign on the screen and in the sound, and that the player can see it.

# Check response delays and repeated flashes
%%%
tag := "systems-check-response-delays-and-repeated-flashes"
%%%

A pickup at tick 10 needs one flash within two ticks. The HUD also allows at most one flash in any three consecutive frames.

Import `Gamelib.Presentation.Feedback.Rules`, `Gamelib.Time.Schedule.Quota`.

```lean
namespace SystemsExamples.PickupFlash
open Gamelib

def rule : CueRule Nat String String :=
  ⟨⟨10, 7⟩, "hud", ["flash"], ⟨0, 2, by decide⟩, ⟨1, 1, by decide⟩⟩
def flash (tick : Nat) : Timed Nat (Cue Nat String String) :=
  ⟨tick, ⟨7, "hud", "flash"⟩⟩

#guard rule.satisfied [flash 12]
#guard !rule.satisfied [flash 13]
#guard !rule.satisfied [flash 10, flash 12]
#guard rule.satisfied [flash 12, flash 13]

def cap : Quota := ⟨3, ⟨0, 1, by decide⟩, by decide⟩
def frames := [false, false, true, true, false]
#guard cap.violations id frames == [1, 2]
#guard cap.blocks id frames == []
#guard cap.blocks id [false, false, false, true, true, false] == [3]
#guard cap.violations id [true, false, false, true] == []
#guard cap.violations id [true, true] == []
def counts := [0, 0, 1, 2, 0]
#guard cap.sumViolations id counts == [1, 2]
#guard cap.sumBlocks id counts == []
end SystemsExamples.PickupFlash
```

{name Gamelib.CueRule.satisfied}`CueRule.satisfied` counts the flash at tick 12 and ignores the late flash at tick 13. The five samples in `frames` cover ticks 10 through 14. The allowed count is the closed interval from zero to one, so either count passes.

Both checks report zero-based start positions. {name Gamelib.Quota.violations}`Quota.violations` checks every complete three-frame window. The windows starting at positions 1 and 2 each contain both flashes. {name Gamelib.Quota.blocks}`Quota.blocks` checks disjoint blocks starting at positions 0, 3 and so on. The first block has one flash, and the last two frames form an incomplete block that the check skips. With six frames, a second complete block can fail at position 3.

A frame can contain more than one flash. Use {name Gamelib.Quota.sumViolations}`Quota.sumViolations` to add the counts in each complete window.
In `counts`, frame 3 contains two flashes. Both windows that include this frame exceed the limit.
{name Gamelib.Quota.sumBlocks}`Quota.sumBlocks` checks only the first three frames here. They contain one flash.

# Check a complete feedback recording
%%%
tag := "systems-check-a-complete-feedback-recording"
%%%

Import `Gamelib.Presentation.Feedback.Plan`.

```lean
namespace SystemsExamples.CheckACompleteFeedbackRecording
open Gamelib

def bell : CueRule Nat Unit Nat :=
  ⟨⟨100,7⟩,(),[1],⟨0,5,by decide⟩,⟨1,1,by decide⟩⟩
def plan : CuePlan Nat Unit Nat := ⟨⟨[(1,[()])]⟩,[bell]⟩
def sounds : Timeline Nat (Cue Nat Unit Nat) := [⟨101,7,(),1⟩,⟨106,7,(),1⟩]
#guard bell.satisfied sounds
#guard plan.issues 106 sounds == [.unexpected 1]
end SystemsExamples.CheckACompleteFeedbackRecording
```

The first bell meets the count. The second falls outside the allowed window. A closed plan requires each output to match at least one rule and every declared variant to resolve in the catalog. Multiple rules may count the same output. Use distinct trigger IDs to separate occurrences. Record through the last inclusive deadline, including for rules that forbid a cue. Error indices start at zero and refer to the original lists.

`CuePlan.issues_iff` connects the detailed report to `accepts`. For accepted recordings, `CuePlan.bound` proves that every emitted asset resolves on its channel.

# Decode linear RGB bytes
%%%
tag := "systems-linear-rgb-bytes"
%%%

Use `RGB.relativeLuminance` when the asset format specifies how to decode each byte to linear light in the sRGB primaries. For bytes already linear in intensity, divide by 255.

Import `Gamelib.Presentation.RGB`.

```lean
namespace SystemsExamples.LinearRGBBytes
open Gamelib

def linear (v : UInt8) : Rat := (v.toNat : Rat) / 255
def green : RGB := ⟨0,255,0⟩

#guard green.relativeLuminance linear == some (7152/10000)
#guard (RGB.mk 85 85 85).relativeLuminance linear == some (1/3)
#guard green.relativeLuminance (fun v => (v.toNat : Rat) / 100) == none
end SystemsExamples.LinearRGBBytes
```

The last decoder maps 255 above one. A single channel outside the closed unit interval rejects the color before weighting. `RGB.relativeLuminance_bounds` proves that every successful result lies between zero and one, inclusive.

# Check translucent sRGB colors
%%%
tag := "systems-translucent-srgb"
%%%

A half-opacity white icon on black reaches a contrast ratio of 11. Reversing the colors gives only 21/11. Both pixels have the same blended luminance, but the background changes.

Import `Gamelib.Interaction.SRGB`.

```lean
namespace SystemsExamples.TranslucentIcon
open Gamelib

def gray (v : UInt8) : RGB := ⟨v,v,v⟩
#guard SRGB.inkContrast (gray 255) (gray 0) (1/2) 11 == .pass
#guard SRGB.inkContrast (gray 0) (gray 255) (1/2) 2 == .fail
#guard SRGB.inkContrast (gray 118) (gray 255) (9/10) 3 2 == .uncertain
#guard SRGB.inkContrast (gray 118) (gray 255) (9/10) 3 == .pass
#guard SRGB.inkContrast (gray 255) (gray 0) (3/2) 2 == .invalid

-- The same pair straddles the threshold at 11 bisections.
#guard SRGB.inkContrast (gray 118) (gray 255) (9/10) (67/20) 11 == .uncertain
#guard SRGB.inkContrast (gray 118) (gray 255) (9/10) (67/20) 12 == .pass

example (ink scene : RGB) (opacity ratio : Rat)
    (ok : SRGB.inkContrast ink scene opacity ratio 6 = .pass) :
    SRGB.inkContrast ink scene opacity ratio 24 = .pass := by
  rw [SRGB.inkContrast_stable ink scene opacity ratio (show 6 ≤ 24 by decide)
    (by simp [ok]),ok]
end SystemsExamples.TranslucentIcon
```

Pass the foreground, opaque background, opacity and minimum ratio in that order. Use this check when the renderer blends in linear light. The same background luminance enters both the blend and the ratio. The minimum is inclusive. Opacity must lie between zero and one inclusive and the minimum must be at least one.

Increase the final argument to narrow the luminance intervals. The default is 24 bisections. A threshold on an interval boundary can remain uncertain. {name Gamelib.SRGB.inkContrast_spec}`inkContrast_spec` proves definite results for every rational luminance pair in the intervals. At opacity one, {name Gamelib.SRGB.inkContrast_opaque}`inkContrast_opaque` gives the same verdict as `SRGB.contrast` at the same precision.

With fixed colors, opacity and threshold, increasing precision preserves every verdict except that `uncertain` can become definite. The computed channel and luminance intervals can only shrink. See {name Gamelib.SRGB.contrast_stable}`contrast_stable` and {name Gamelib.SRGB.inkContrast_stable}`inkContrast_stable`.

For requests of 12 or more bisections, compiled checks try six first. An uncertain result triggers another comparison at the requested precision. The decoder stores intervals at six and 24 bisections for each byte on demand. For example, a request for 25 bisections starts from the 24-step interval and performs one more bisection. Lean proves that resuming and starting from scratch give the same bounds.

# Trace feedback errors to replay signals
%%%
tag := "systems-trace-feedback-errors-to-replay-signals"
%%%

Two confirmations at tick 5 each emit a confirmation signal followed by a log entry. The audio system should play one click per confirmation. Both clicks claim the second confirmation. The first rule reports a missing click for signal 0. The second reports two clicks for signal 2.

Import `Gamelib.Simulation.Recording`, `Gamelib.Verification.Cues.Recording`.

```lean
namespace SystemsExamples.TraceFeedbackErrorsToReplaySignals
open Gamelib

def menu : Gamelib.System Unit Unit String :=
  ⟨(),fun _ _ => some ⟨(),["confirm","log"]⟩⟩

def clicks : CueProgram Unit String String where
  catalog := ⟨[("click",["audio"])]⟩
  responses _ := [⟨"audio",["click"],⟨0,1,by decide⟩,⟨1,1,by decide⟩⟩]

def selectPress (s : String) := if s == "confirm" then some () else none

#guard (menu.recording.resume [⟨5,()⟩,⟨5,()⟩]).toOption.any fun r =>
  let signals := r.latest.signals
  let plan := clicks.planSignals selectPress signals
  let played := [⟨5,2,"audio","click"⟩,⟨6,2,"audio","click"⟩]
  CueProgram.occurrences selectPress signals == [⟨5,0,()⟩,⟨5,2,()⟩] &&
  plan.locate played (plan.issues 6 played) ==
    [(.count 0 0,some 0),(.count 1 2,some 2)]
end SystemsExamples.TraceFeedbackErrorsToReplaySignals
```

`CueProgram.occurrences` assigns zero-based positions before applying the selector. Return `none` to skip a signal. Pass `some` as the selector to keep every signal. Use the same positions as the cause IDs in the output trace.

For chunks, pass the number of preceding raw signals as `start`, including skipped signals. `occurrences_ordered` proves that IDs strictly increase. `mem_occurrences` identifies the original timestamp and selected event. `planSignals_append` proves that concatenating the rules from adjacent chunks gives the rules for the full stream.

`CuePlan.locate` pairs each issue with its expected trigger ID for rule errors or the reported cause ID for output errors. An unexpected output can claim an unknown ID. A rule or output index outside the supplied lists gives `none`. Use the same plan and trace that produced the issues.
