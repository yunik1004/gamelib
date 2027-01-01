import VersoManual
import Gamelib.Interaction.LaneChart
import Gamelib.Presentation.Feedback.Plan
import Gamelib.Simulation.Dynamics.Signals
import Gamelib.Time.CycleIndices
import Gamelib.Time.CycleIntersection
import Gamelib.Time.Fade.Thresholds
import Gamelib.Time.Pulse
import Gamelib.Time.Pulse.Overlap
import Gamelib.Time.Pulse.Residues
import Gamelib.Time.Pulse.Search
import Gamelib.Time.Runs.Onsets
import Gamelib.Time.Runs.Sampling
import Gamelib.Time.TrackPeak.Bookings
import Gamelib.Time.TrackPeak.Channels
import Gamelib.Time.TrackPeak.Mix
import Gamelib.Time.TrackPeak.Phases
import Gamelib.Time.TrackPeak.Search
import Gamelib.Time.Tracks
import Gamelib.Time.Transition.Cycles
import Gamelib.Time.Transition.Delay
import Gamelib.Time.Transition.Grid
import Gamelib.Time.Transition.Plan
import Gamelib.Verification.Balance.Edge
import Gamelib.Verification.Balance.Timed
import Gamelib.Verification.Observation.Reports

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Sound feedback and beats" =>
%%%
tag := "audio"
%%%

* Feedback: {ref "audio-check-feedback-on-accepted-and-rejected-inputs"}[a cue for each accepted or rejected input].
* Beats: {ref "audio-give-sound-and-effects-a-shared-period"}[a shared period] and {ref "audio-align-a-scene-change-with-musical-beats"}[a scene change on a beat].

For limits on simultaneous sounds, see {ref "audio-concurrent-sounds"}[voices and channels]. For volume, see {ref "audio-music"}[volume, fades and music]. For sounds in a world, see {ref "show-cues"}[cues].

# Check feedback on accepted and rejected inputs
%%%
tag := "audio-check-feedback-on-accepted-and-rejected-inputs"
%%%

A player can claim a reward once. The first press should play a chime. A second press should show a notice even though the game rejects the request. The UI in this example omits the notice.

Import `Gamelib.Verification.Observation.Reports`, `Gamelib.Presentation.Feedback.Plan`, `Gamelib.Simulation.Dynamics.Signals`.

```lean
namespace AudioExamples.CheckFeedbackOnAcceptedAndRejectedInputs
open Gamelib

abbrev Output := Timed Nat (Cue Nat String String)

def reward : Gamelib.System Bool Unit Output where
  initial := false
  step claimed _ :=
    if claimed then none else some ⟨true,[⟨1,0,"audio","chime"⟩]⟩

def feedback (showNotice : Bool) (_ : Bool) (_ : Unit)
    (result : Option (Change Bool Output)) : Option (CueIssue String) :=
  let (channel,asset) := if result.isSome then ("audio","chime") else ("ui","taken")
  let plan : CuePlan Nat String String :=
    ⟨⟨[("chime",["audio"]),("taken",["ui"])]⟩,
      [⟨⟨0,0⟩,channel,[asset],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩]⟩
  let trace := match result with
    | some out => out.signals
    | none => if showNotice then [⟨0,0,"ui","taken"⟩] else []
  (plan.issues 2 trace).head?

#guard reward.findInputIssue (feedback false) [()] 1 == .cutoff
#guard reward.findInputIssue (feedback false) [()] 2 == .found [(),()]
#guard reward.firstInputIssue (feedback false) false [(),()] == some (.count 0 0)
#guard reward.findInputIssue (feedback true) [()] 2 == .unreachable

def silent := reward.mapSignals (fun _ => ([] : List Output))

#guard silent.diagnoseInputIssue (feedback false) [()] 2 ==
  .failed [] false () true [] (.count 0 0)
#guard reward.diagnoseInputIssue (feedback false) [()] 2 ==
  .rejected [()] true () (.count 0 0)
#guard reward.diagnoseInputIssue (feedback true) [()] 2 == .unreachable
end AudioExamples.CheckFeedbackOnAcceptedAndRejectedInputs
```

Both failures return `.count 0 0` for the first cue requirement. {name Gamelib.System.diagnoseInputIssue}`System.diagnoseInputIssue` distinguishes the two attempts. The silent game accepts the first press, changes the claim flag from false to true and emits no signals. The original game rejects the second press after one successful claim. The missing notice is the error. Rejecting the duplicate claim is intentional.

{name Gamelib.InputReport.route}`InputReport.route` appends the failing input to the setup. {name Gamelib.System.diagnoseInputIssue_sound}`System.diagnoseInputIssue_sound` proves that the setup passes the check and reaches the reported state. The final attempt produces the reported diagnostic. An accepted failure includes only the final step’s signals.

The diagnostic receives the prior state, the attempted input and the result of `System.step`. Return `none` when the input meets the rule. A rejected input has no game events, so supply the UI response separately. Each attempt here has its own closed two-tick recording. Use {ref "systems-check-a-complete-feedback-recording"}[a complete recording] when response windows overlap across inputs.

`firstInputIssue` stops at the first issue or rejection. The search also stops that branch on a rejection, even if the rule accepts the rejection.

`findInputIssue_sound` proves that a found sequence is shortest. The limit includes the failing input. A cutoff excludes issues through that limit, and an unreachable result excludes them at every depth for the supplied inputs. An invalid certificate gives no verdict. By `findInputIssue_last`, the prefix before the last input replays successfully and the last attempt produces the reported issue.

# Count distinct pulses across layers
%%%
tag := "audio-count-distinct-pulses-across-layers"
%%%

A status light should blink twice. Three layers drive the same light. Treat it as on whenever any layer exceeds half gain.

Import `Gamelib.Time.Fade.Thresholds`, `Gamelib.Time.Runs.Onsets`.

```lean
namespace AudioExamples.CountDistinctPulsesAcrossLayers
open Gamelib

def layers : List (Fade × Window) :=
  [(⟨2,0⟩,⟨0,4,by decide⟩),({},⟨4,6,by decide⟩),({},⟨7,9,by decide⟩)]

def lit := layers.filterMap fun (fade,slot) => fade.above slot (1/2)
#guard Window.onsets lit == [2,7]
#guard (Window.runs lit).map (fun w => (w.start,w.stop)) == [(2,6),(7,9)]
#guard (Window.onsetOverloads lit 5 1).isEmpty
private def checkResult1 : Bool :=
  (Window.onsetOverloads lit 6 1).map (fun (w,ss) => (w.start,w.stop,ss)) ==
    [(7,8,[2,7])]
#guard checkResult1
end AudioExamples.CountDistinctPulsesAcrossLayers
```

The second layer takes over at tick 4 with no dark tick between layers. Tick 6 separates the two pulses. At tick 7 a five-tick window includes ticks 3 through 7. A six-tick window also includes the first start at tick 2, so the limit of one start fails for one tick.

`Window.runs` merges overlapping or touching windows. If the start ticks never decrease, the compiled function skips sorting and merges the windows in linear time. `Window.onsets` counts a run starting at tick zero. `Window.mem_onsets` characterizes each start by the current and preceding ticks. Pass the full history when a pulse can begin before the period under review.

`Window.onsetOverloads` reports half-open intervals and the start ticks responsible for each violation. A zero-width window contains no starts. `Window.onsetOverloads_iff` relates each report to the count in `Window.recentOnsets`. Group layers by the signal they control. The check uses the supplied on/off intervals and does not simulate blending or measure screen luminance.

## Sample a timeline by subdividing windows
%%%
tag := "audio-sample-a-timeline-by-subdividing-windows"
%%%

Use `Window.sampleRuns` when a cheap check can settle an entire window. Return `some true` if every tick passes, `some false` if every tick fails and `none` to request a split. A single unresolved tick uses the exact sample.

Import `Gamelib.Time.Runs.Sampling`.

```lean
namespace AudioExamples.SampleATimelineBySubdividingWindows
open Gamelib

def live (t : Nat) := decide (12 ≤ t ∧ t < 20)
def classify (w : Window) : Option Bool :=
  if w.stop ≤ 12 ∨ 20 ≤ w.start then some false
  else if 12 ≤ w.start ∧ w.stop ≤ 20 then some true
  else none

theorem sound (w : Window) (b : Bool) (h : classify w = some b)
    (t : Nat) (on : w.active t) : live t = b := by
  simp [Window.active] at on
  unfold classify at h
  split at h <;> simp [live] <;> grind

def view : Window := ⟨0,10^12,by decide⟩
#guard (Window.sampleRuns live classify view).map (fun w => (w.start,w.stop)) == [(12,20)]

example (t : Nat) :
    (∃ v ∈ Window.sampleRuns live classify view, v.active t) ↔ view.active t ∧ live t :=
  (Window.sampleRuns_spec live classify sound view).2 t
end AudioExamples.SampleATimelineBySubdividingWindows
```

`sampleRuns_spec` requires a proof that every definite classification agrees with every sample in that window. A wrong classification can skip ticks without evaluating them. Returning `none` everywhere visits every tick.

# Give sound and effects a shared period
%%%
tag := "audio-give-sound-and-effects-a-shared-period"
%%%

A flash must start by tick 1 and fire a third time by tick 9. A chime starts at tick 3 and must wait until after tick 6 to sound again. These deadlines force a four-tick period. The two tracks keep their own start times.

Import `Gamelib.Time.Tracks`.

```lean
namespace AudioExamples.GiveSoundAndEffectsASharedPeriod
open Gamelib Gamelib.Cadence

def cues : Tracks String String where
  keys := ["flash","chime"]
  schedule
    | "flash" => {byTick := [⟨"start",0,1⟩,⟨"third",2,9⟩]}
    | _ => {after := [⟨"ready",0,2⟩,⟨"second",1,6⟩],byTick := [⟨"start",0,3⟩]}

#guard (cues.fit (fun _ => 1) 8).any fun timing =>
  let events := timing.events cues.keys ⟨3,11,by decide⟩
  timing.period == 4 && events.map (fun e => (e.atTime,e.event)) ==
    [(3,"chime",0),(5,"flash",1),(7,"chime",1),(9,"flash",2)]

def late : Tracks String String :=
  {cues with schedule := fun k =>
    if k == "chime" then {after := [⟨"second",1,7⟩],byTick := [⟨"start",0,3⟩]}
    else cues.schedule k}

#guard late.conflict == some ("chime","flash")
end AudioExamples.GiveSoundAndEffectsASharedPeriod
```

`Tracks.fit` chooses the feasible period nearest the requested value, then the nearest first tick for each listed key. Each {ref "controls-constrain-a-repeating-event-by-its-deadlines"}[schedule] uses a positive first tick. Use the same unit across tracks. A shared period keeps the time difference between corresponding events constant. It allows clips to overlap. Check their durations separately when channels are limited.

`Timing.events` returns the track and its zero-based occurrence index in chronological order. It includes tick 3 and excludes tick 11. Indices count from the start of the track, even for a window late in playback. The first appearance of each key determines tie order. Duplicate keys produce no extra events.

In `late`, the chime needs a period of at least five ticks, while the flash allows at most four. `Tracks.conflict` identifies two incompatible tracks. A track that cannot satisfy its own deadlines can appear twice.

# Count channels for repeating clips across a window
%%%
tag := "audio-count-channels-for-repeating-clips-across-a-window"
%%%

A bell starts at tick 1 and repeats every four ticks. Each ring lasts six ticks. At tick 6 the first two rings are still playing. Counting starts inside the playback window would miss both.

Import `Gamelib.Time.TrackPeak.Bookings`.

```lean
namespace AudioExamples.CountChannelsForRepeatingClipsAcrossAWindow
open Gamelib Gamelib.Cadence

def timing : Timing String := ⟨4,fun k => if k == "bell" then 1 else 3,by decide⟩
def keys := ["bell","flash","tap"]
def bus (k : String) := if k == "flash" then "visual" else "audio"
def duration (k : String) := if k == "bell" then 6 else 2
def clips := timing.bookings keys bus duration ⟨6,10,by decide⟩

#guard timing.demand keys bus duration "audio" 6 == 2
#guard Capacity.activeAt "audio" clips 6 == [("bell",0),("bell",1)]
#guard Capacity.activeAt "audio" clips 7 == [("bell",1),("tap",1)]
#guard (Booking.channels "audio" clips).length == 2
#guard (Booking.channels "visual" clips).length == 1
end AudioExamples.CountChannelsForRepeatingClipsAcrossAWindow
```

`Timing.bookings` clips each occurrence to the window, including the start tick and excluding the stop tick. The task keeps its track key and original occurrence index. A zero duration produces no booking. A clip ending at the window start leaves the channel free. For a fixed channel assignment across several windows, pack their combined interval once. Separate calls can assign the same occurrence to different channels.

Use `Timing.demand` for a single tick. It counts concurrent occurrences directly from the first tick, period and duration of each distinct track. It skips elapsed cycles even when a long clip overlaps many later starts. `Timing.channels_iff` proves that the minimum channel count fits a budget exactly when demand stays within budget throughout the window. This assumes one interchangeable channel per active occurrence on the selected bus.

# Size a bus for indefinite playback
%%%
tag := "audio-size-a-bus-for-indefinite-playback"
%%%

A bell rings every four ticks, starting at tick 1. Each ring lasts ten ticks. A two-channel bus handles the first two rings. At tick 9 the third ring starts before the first one ends.

Import `Gamelib.Time.TrackPeak.Search`.

```lean
namespace AudioExamples.SizeABusForIndefinitePlayback
open Gamelib Gamelib.Cadence

def bell : Cycle := ⟨1,4,by decide⟩
#guard bell.activeCopies 10 0 == 0
#guard bell.activeCopies 10 9 == 3
#guard bell.activeCopies 10 11 == 2
#guard bell.peakCopies 10 == 3

def loopTiming : Timing String := ⟨4,fun _ => 1,by decide⟩
def bus (_ : String) := "effects"
def duration (_ : String) := 10

#guard loopTiming.peakDemand ["bell"] bus duration "effects" == 3
#guard loopTiming.firstPeakTick ["bell"] bus duration "effects" == 9
#guard loopTiming.firstDemand ["bell"] bus duration "effects" 3 == some 9
#guard loopTiming.firstOverload? ["bell"] bus duration "effects" 2 == some 9
#guard loopTiming.firstOverload? ["bell"] bus duration "effects" 3 == none

example (limit : Nat) :
    loopTiming.firstOverload? ["bell"] bus duration "effects" limit = none ↔
      loopTiming.peakDemand ["bell"] bus duration "effects" ≤ limit :=
  loopTiming.firstOverload_none ["bell"] bus duration "effects" limit
end AudioExamples.SizeABusForIndefinitePlayback
```

For one clip, {name Gamelib.Cycle.activeCopies}`Cycle.activeCopies` counts starts through the requested tick and subtracts copies that have ended. The first ring ends at tick 11, leaving the rings from ticks 5 and 9. {name Gamelib.Cycle.peakCopies_le_iff}`Cycle.peakCopies_le_iff` relates the peak to a budget at every tick. A clip with duration zero always uses zero channels.

`peakDemand` gives the minimum number of interchangeable channels that suffices for every finite playback window. Import `Gamelib.Time.TrackPeak.Channels` for `peakDemand_le_iff`, which proves this for all windows, including those that begin during a clip. The tracks share a positive period, have fixed durations and keep repeating. Each active occurrence uses one channel on its bus.

At tick 9 the third bell starts. `firstOverload?` reports tick 9 for a two-channel bus and `none` for a three-channel bus. It checks whether demand exceeds the limit. `firstDemand` checks whether demand reaches a threshold, so a threshold of zero returns tick zero even on an empty bus.

`peakTick` gives one witness to the peak. Use {name Gamelib.Cadence.Timing.firstPeakTick}`Timing.firstPeakTick` to get the earliest such tick, including zero for a silent bus.

Demand can increase only at a clip start. At a fixed position within each period, demand never decreases across successive cycles. Once the first clip of each track has ended, the count at that position repeats. The phase search checks distinct start positions and tick zero for the peak. It uses binary search over cycle numbers at each position to find the first threshold crossing.

Use the phase search directly when the tracks have few start positions. The bell starts at tick 1 and repeats every four ticks. At tick 9 the copies from ticks 1 and 5 are still active.

Import `Gamelib.Time.TrackPeak.Phases`.

```lean
namespace AudioExamples.SearchByPhase
open Gamelib Gamelib.Cadence

def clock : Timing String := ⟨4,fun _ => 1,by decide⟩
def mix := clock.toMix ["bell","bell"] (fun _ => "effects") (fun _ => 10) "effects"

#guard mix.firstActive? == some 1
#guard mix.demand mix.peakTickByPhase == 3
#guard mix.firstDemandByPhase 3 == some 9
#guard mix.firstDemandByPhase 4 == none
example (t : Nat) : mix.demand t ≤ mix.demand mix.peakTickByPhase :=
  mix.peakTickByPhase_spec t
end AudioExamples.SearchByPhase
```

`Timing.toMix` counts each key once and keeps the shared period, including the start positions of zero-duration tracks. These tracks contribute no demand. `Mix.firstActive?` returns `none` when all selected tracks are silent. The phase search can enumerate up to `mix.startCount` starts in one common period. For independent periods with many starts, use `Mix.firstDemand` to let the library choose the search.

# Combine tracks with different periods
%%%
tag := "audio-combine-tracks-with-different-periods"
%%%

A bell rings every four ticks starting at tick 1. A tap sounds every six ticks starting at tick 3. Both clips last one tick. Each needs one channel, and the first overlap occurs at tick 9.

Import `Gamelib.Time.TrackPeak.Channels`.

```lean
namespace AudioExamples.CombineTracksWithDifferentPeriods
open Gamelib Gamelib.Cadence

def rhythm (key : String) : Cycle :=
  if key == "bell" then ⟨1,4,by decide⟩ else ⟨3,6,by decide⟩
def keys := ["bell","tap"]
def bus (_ : String) := "effects"
def duration (_ : String) := 1
def mix := Mix.onBus keys rhythm bus duration "effects"

#guard mix.period == 12 && mix.startCount == 5
#guard mix.peakDemand == 2
#guard mix.firstPeakTick == 9
#guard mix.firstDemand 2 == some 9
#guard mix.firstOverload? 1 == some 9
#guard mix.firstOverload? 2 == none

def clips := Cadence.bookings rhythm keys bus duration ⟨8,11,by decide⟩
#guard Capacity.activeAt "effects" clips 9 == [("bell",2),("tap",1)]
end AudioExamples.CombineTracksWithDifferentPeriods
```

`Mix.onBus` counts each key once and drops other buses and zero-duration clips. It computes the least common multiple of the remaining periods. Compiled code computes the period, start count, demand and upper bound in separate loops. Removing duplicate keys can still take quadratic time. `Mix.peakDemand_le_iff` proves that a channel budget covers the peak exactly when it covers every finite playback window.

Check `mix.startCount` before searching a long common period. It counts starts before merging simultaneous events. Here three bell starts and two tap starts give five. The phase search checks at most `startCount + 2` candidate ticks for the peak. For a single tick, `mix.demand t` counts active clips directly. For a short interval, `Cadence.bookings` skips earlier clips that have already ended.

# Find the beat index at a tick
%%%
tag := "audio-find-the-beat-index-at-a-tick"
%%%

A metronome starts at tick 3 and plays every four ticks. Use `indexAt?` to check a single tick or `indices` to enumerate beats in a half-open window.

Import `Gamelib.Time.CycleIndices`.

```lean
namespace AudioExamples.BeatIndex
open Gamelib

def beat : Cycle := ⟨3,4,by decide⟩

#guard beat.indexAt? 2 == none
#guard beat.indexAt? 3 == some 0
#guard beat.indexAt? 6 == none
#guard beat.indexAt? 7 == some 1
#guard beat.nextTick 8 == 11
#guard beat.waitTicks 8 == 3
#guard beat.indices ⟨7,15,by decide⟩ == [1,2]
#guard beat.before 7 == 1 && beat.count 7 == 2
end AudioExamples.BeatIndex
```

At tick 7, `before` counts only the beat at tick 3. The inclusive `count` also counts the beat at tick 7. The window excludes tick 15. The theorem `Cycle.indexAt_eq_some_iff` identifies the exact tick for each index.

# Schedule two events on each pulse
%%%
tag := "audio-schedule-two-events-on-each-pulse"
%%%

A light and a chime fire together every three ticks. Give them consecutive indices so that splitting an audio buffer keeps both events on the same side of the split. The cut rule permits ticks 1 through 4.

Import `Gamelib.Time.Transition.Grid`.

```lean
namespace AudioExamples.PairedEvents
open Gamelib

def pairs : EventGrid where
  due i := 3 * (i / 2)
  firstIndex t := 2 * ((t + 2) / 3)
  firstIndex_le_iff t i := by omega

def cue := TransitionRule.during [⟨1,5,by decide⟩]

#guard pairs.indices 0 3 == [0,1]
#guard pairs.indices 3 6 == [2,3]
#guard pairs.waitTicks 1 == 2
#guard pairs.waitTicks 3 == 0
#guard cue.earliestOnEvents? pairs 0 2 == none
#guard cue.earliestOnEvents? pairs 0 3 == some 3
end AudioExamples.PairedEvents
```

For a custom schedule, prove that `firstIndex t ≤ i` exactly when event `i` falls at or after tick `t`. The schedule must provide an event for every index and reach arbitrarily late ticks. Use `Cycle.toEventGrid` for fixed periods.

The search includes both cut bounds. `EventGrid.waitTicks_le_iff` relates a wait limit to the presence of an event between the request and the deadline, including both ticks.

# Find the first simultaneous start
%%%
tag := "audio-find-the-first-simultaneous-start"
%%%

Use `Cycle.intersect` for two repeating events or `Cycle.common` for a list. The result is a cycle whose first tick is the earliest simultaneous start and whose period is the least common multiple. The first two cycles below meet at tick 9 and every 12 ticks after that. Adding a third cycle shifts the first coincidence to tick 45.

Import `Gamelib.Time.CycleIntersection`.

```lean
namespace AudioExamples.FindTheFirstSimultaneousStart
open Gamelib

def bell : Cycle := ⟨1,4,by decide⟩
def tap : Cycle := ⟨3,6,by decide⟩

#guard (bell.intersect tap).any fun c => c.first == 9 && c.period == 12
#guard (Cycle.common [bell,tap,⟨0,5,by decide⟩]).any fun c =>
  c.first == 45 && c.period == 60
#guard (Cycle.common [bell,tap,⟨0,2,by decide⟩]).isNone
end AudioExamples.FindTheFirstSimultaneousStart
```

Two cycles can meet when the difference between their first ticks is divisible by the greatest common divisor of the periods. The calculation uses the extended Euclidean algorithm and respects both first ticks. `Cycle.common_spec` proves that the result covers exactly the ticks shared by every input. An empty list allows every tick starting at zero. Compiled code reverses the list once and intersects cycles from right to left. The reversed list takes linear space, and the loop uses constant stack space with respect to the number of cycles.

`Mix.upperBound` sums the individual track peaks. Each track reaches its peak once enough copies overlap, then reaches it again at every subsequent start. When these starts coincide, `Mix.peakDemand` uses the combined peak directly. `Mix.peakTick` can return this coincidence as its witness. For clips lasting several ticks, the combined peak can occur between starts. If the starts never coincide, the clips can still share a peak while playing.

`Mix.firstDemand` handles the first active clip and thresholds above the upper bound directly. If all clips last one tick, reaching the upper bound requires a simultaneous start. That query also avoids phase enumeration. For other thresholds, the search compares the cost of checking partial overlaps with the number of starts in a common period.

# Align a scene change with musical beats
%%%
tag := "audio-align-a-scene-change-with-musical-beats"
%%%

A bell and a tap start together at ticks 9, 21 and 33. A scene change can start at tick 9, but the cue closes at tick 10. With one tick of possible delay, tick 21 is the first shared beat that leaves enough time.

Import `Gamelib.Time.Transition.Cycles`, `Gamelib.Time.Transition.Delay`.

```lean
namespace AudioExamples.AlignASceneChangeWithMusicalBeats
open Gamelib

def bell : Cycle := ⟨1,4,by decide⟩
def tap : Cycle := ⟨3,6,by decide⟩
def cue := TransitionRule.during [⟨5,10,by decide⟩,⟨20,24,by decide⟩]

#guard cue.earliestOn? bell 1 30 == some 5
#guard cue.earliestAligned? [bell,tap] 1 30 == some 9
#guard (cue.tolerate 1).earliestAligned? [bell,tap] 1 30 == some 21
#guard (cue.tolerate 1).earliestAligned? [bell,tap] 1 20 == none
#guard (cue.onCycle bell).earliest? 0 7 == some 1
end AudioExamples.AlignASceneChangeWithMusicalBeats
```

`earliestOn?` and `earliestAligned?` accept inclusive tick bounds and return an absolute tick. They align the request with a beat. The actual cut may occur later if the game delays it. Combine the cue with {ref "transitions-find-a-cut-that-fits-graphics-audio-and-cue-timing"}[loading budgets] before applying `tolerate` to require every possible cut to fit.

`onCycle` converts a tick rule to a rule on zero-based occurrence indices. In the example, bell occurrence 1 lands at tick 5. Apply `tolerate` before `onCycle` to measure delay in ticks, or after it to measure delay in occurrences.

`earliestAligned_spec` proves that the chosen tick is the first passing occurrence of every cycle in the range. Incompatible cycles give `none`. An empty list permits every tick. The search uses `Cycle.common` and maps changes in the rule to occurrence indices without enumerating every beat.

# Start preparation before a beat
%%%
tag := "audio-start-preparation-before-a-beat"
%%%

A scene can start preparing during ticks 2 through 4. The music tracks meet at tick 9, when the screen can change. With exactly five ticks of preparation, issue the request at tick 4. If the transition can take five to seven ticks, the request can start at tick 2.

Import `Gamelib.Time.Transition.Plan`.

```lean
namespace AudioExamples.StartPreparationBeforeABeat
open Gamelib

def request := TransitionRule.during [⟨2,5,by decide⟩]
def cut := TransitionRule.during [⟨8,12,by decide⟩]
def beats : List Cycle := [⟨1,4,by decide⟩,⟨3,6,by decide⟩]

#guard request.plan? cut ⟨5,5,by decide⟩ beats 8 11 == some ⟨4,9⟩
#guard request.plan? cut ⟨5,7,by decide⟩ beats 8 11 == some ⟨2,9⟩
#guard request.plan? cut ⟨1,4,by decide⟩ beats 8 11 == none
end AudioExamples.StartPreparationBeforeABeat
```

`plan?` returns the request tick followed by the actual cut tick. Its inclusive search bounds and all cycles constrain the cut. The request can precede the lower bound. Use a request rule to specify when preparation may start. The lead interval includes both endpoints. An empty cycle list removes beat alignment.

`withLead` converts a request rule into a rule on possible cuts. Use `requestFor?` to recover the earliest request for a chosen cut. `plan_spec` proves that the result minimizes the cut tick, then the request tick, and that `none` excludes every valid pair.

The scheduler chooses a duration within the lead interval. If the preparation time varies, the game can hold the result for a beat. It can also {ref "transitions-allow-for-a-delayed-scene-change"}[check the full delay range] when the cut must happen immediately upon completion.

# Hold a prepared scene until the beat
%%%
tag := "audio-hold-a-prepared-scene-until-the-beat"
%%%

Preparation takes two to four ticks. The game can start it at ticks 2, 3 or 4. To hit the shared beat at tick 9, start at tick 4 and allow up to three ticks of waiting. The fastest preparation finishes at tick 6 and waits three ticks. The slowest finishes at tick 8 and waits one.

Import `Gamelib.Time.Transition.Plan`.

```lean
namespace AudioExamples.HoldAPreparedSceneUntilTheBeat
open Gamelib

def request := TransitionRule.during [⟨2,5,by decide⟩]
def cut := TransitionRule.during [⟨8,12,by decide⟩]
def beats : List Cycle := [⟨1,4,by decide⟩,⟨3,6,by decide⟩]
def duration : Interval Nat := ⟨2,4,by decide⟩

#guard request.bufferedPlan? cut duration beats 8 11 2 == none
#guard request.bufferedPlan? cut duration beats 8 11 4 == some ⟨3,9⟩
#guard request.minimumHold? cut duration beats 8 11 == some (3,⟨4,9⟩)
#guard (List.range' 2 3).map (TransitionRule.Plan.mk 4 9).waitAfter == [3,2,1]
end AudioExamples.HoldAPreparedSceneUntilTheBeat
```

`bufferedPlan?` takes a maximum wait in ticks. It chooses the earliest feasible cut and then the earliest request. `minimumHold?` minimizes the waiting allowance first and uses the same tie order. Both methods require a single plan that works for every preparation duration in the closed interval. Use {ref "transitions-reserve-memory-while-waiting-for-a-beat"}[storage rules] to check memory during the wait. To limit clip starts and graphics memory together, {ref "transitions-schedule-a-cut-under-audio-and-memory-limits"}[combine the audio and graphics rules].

`buffered_iff` proves that checking the latest completion and the longest wait covers all possible durations. `Buffered.waitAfter` proves the wait reaches the target tick within the allowance. `minimumHold_exact` proves the shortest preparation uses the entire minimum allowance. These guarantees assume the game can trigger the cut at the chosen tick after preparation finishes.

For a custom planner, `minimumHoldFor_spec` accepts a proof that each fixed allowance yields the earliest feasible cut and request or excludes all plans. Any extra condition on the plan must be independent of the allowance. `Buffered.tighten` shows that a feasible plan stays feasible with the wait implied by the shortest preparation.

# Find the first overlap of recurring windows
%%%
tag := "audio-find-the-first-overlap-of-recurring-windows"
%%%

A light stays on for two ticks every four ticks, starting at tick 0. A chime lasts two ticks every six ticks, starting at tick 1. Their start times never coincide. Both are active at tick 1.

Import `Gamelib.Time.TrackPeak.Mix`, `Gamelib.Time.Pulse.Search`.

```lean
namespace AudioExamples.FindTheFirstOverlapOfRecurringWindows
open Gamelib Gamelib.Cadence

def light : Cycle.Pulse := ⟨⟨0,4,by decide⟩,2⟩
def chime : Cycle.Pulse := ⟨⟨1,6,by decide⟩,2⟩
#guard light.nextActive 1 == some 1
#guard light.nextActive 2 == some 4
#guard ({light with width := 0}).nextActive 0 == none
#guard (light.cycle.intersect chime.cycle).isNone
#guard !light.hasOverlapBy chime 0
#guard light.hasOverlapBy chime 1
#guard Cycle.Pulse.firstCommon [light,chime] == some 1
#guard light.nextOverlap chime 1 == some 1
#guard light.nextOverlap chime 2 == some 8
#guard (light.fromTick 5).cycle.first == 4
#guard (light.fromTick 6).cycle.first == 8
#guard light.residues.map Cycle.first == [0,1]

def clips (key : Bool) := if key then light else chime
def mix := Mix.onBus [true,false] (fun k => (clips k).cycle)
  (fun _ => ()) (fun k => (clips k).width) ()

#guard mix.alignedStarts.isNone
#guard mix.demand 1 == 2 && mix.upperBound == 2
#guard Cycle.Pulse.firstCommon mix.peakPulses == some 1
end AudioExamples.FindTheFirstOverlapOfRecurringWindows
```

Each pulse covers its start and excludes its end. The light is on at tick 1. At tick 2 it turns off, so `nextActive` returns 4. For queries on one pulse, import `Gamelib.Time.Pulse.Basic`. The theorem `nextActive_spec` proves that the answer is the earliest active tick at or after the query.

Import `Gamelib.Time.Pulse.Search` to search for a common tick. The query `light.nextOverlap chime 1` accepts tick 1 itself. Starting at tick 2 skips that overlap. The chime next plays at ticks 7 and 8, and the light turns on at tick 8.

Use `fromTick` to resume a search. At tick 5 the light is still on, so the new cycle retains the start at tick 4. At tick 6 the light is off, so the new cycle starts at tick 8. The theorem `fromTick_active` guarantees the same activity at and after the query tick. Earlier ticks can change.

Import `Gamelib.Time.Pulse.Residues` for the individual cycles. The light covers offsets 0 and 1 in each period. Check `count` before constructing `residues` for wide windows. `Gamelib.Time.Pulse.Overlap` enumerates compatible subsets. The `Gamelib.Time.Pulse` import includes all these operations.

A zero width never activates. A width at least as long as the period keeps the pulse active from its first tick onward. An empty list accepts tick zero. `Cycle.Pulse.firstCommon_spec` proves that the reported tick is the first overlap and that `none` rules out any overlap.

Use `Gamelib.Time.Pulse.Pair` when you only need a yes or no answer by a deadline. The deadline in `light.hasOverlapBy chime 1` includes tick 1. By `hasOverlapBy_iff`, a positive result means the two windows share at least one tick from zero through the deadline.

An overlap begins when one window opens while the other is active. To check each sequence of starts, `Series.hasResidue` tests the first `n` terms of `step * i + base`, starting at index zero. It asks whether any term has a remainder below `width` modulo `denom`. An empty sequence, zero width or zero modulus gives false. Otherwise a width at least as large as the modulus gives true. For smaller widths the test compares two sums of integer quotients without listing the terms.

Compiled `firstCommon` intersects two one-tick cycles directly. For other pairs it tries up to eight passes, advancing the candidate to each window's next active tick in turn. An unchanged candidate is the first shared tick. If the search still needs an answer, it uses binary search on the inclusive deadline. Once both windows have started, one common period covers every possible phase.

For three or more windows, the search tries three passes. If those passes leave the answer open, it picks two windows, favoring long periods and avoiding repeated constraints. Any shared tick must also belong to this pair. The search can skip ahead to the pair's next overlap, then recheck every window. A pair with no future overlap rules out a shared tick for the entire list.

After four such skips, the search compares the estimated number of remaining starts with the number of offset combinations. It can switch to intersections when combinations are cheaper. Long common periods and many offsets can still make both strategies expensive.

For a clip lasting ten ticks on a four-tick cycle, three copies overlap for two ticks after the third start and after each later start. `Cycle.peakPulse` describes those two-tick windows. `Mix.peakPulses_iff` proves that all tracks reach their individual peaks together exactly when the combined demand reaches `Mix.upperBound`.

`Cycle.Pulse.combinations` multiplies the number of active offsets per pulse, counting uninterrupted coverage as one offset. Compiled code multiplies the counts in one pass. The search can still visit exponentially many combinations as the number of pulses grows. For three or more tracks, `Mix.firstDemand` checks the upper bound with the window search when the product is at most `mix.startCount`. Otherwise it chooses between the subset and start phase searches.

# Size a bus when only some tracks can peak together
%%%
tag := "audio-size-a-bus-when-only-some-tracks-can-peak-together"
%%%

Two clips start on opposite tick parities and repeat every six and ten ticks. Each lasts three periods plus one tick. Once playback builds up, each track keeps three copies active. The fourth copy lasts one tick on each start. Those extra copies can never coincide, so seven channels suffice.

Import `Gamelib.Time.TrackPeak.Search`.

```lean
namespace AudioExamples.SizeABusWhenOnlySomeTracksCanPeakTogether
open Gamelib Gamelib.Cadence

def rhythm (k : Bool) : Cycle :=
  if k then ⟨0,6,by decide⟩ else ⟨1,10,by decide⟩
def mix := Mix.onBus [true,false] rhythm (fun _ => ())
  (fun k => 3 * (rhythm k).period + 1) ()

#guard mix.upperBound == 8 && mix.demand mix.peakTickByOverlap == 7
#guard mix.firstDemandByOverlap 7 == some 24
#guard mix.firstDemandByOverlap 8 == none
#guard mix.overlapCount == 4 && mix.startCount == 8
#guard mix.baseline 24 == 6
#guard Cycle.Pulse.concurrent mix.extras 24 == 1
#guard mix.peakDemand == 7 && mix.firstPeakTick == 24
#guard mix.firstOverload? 6 == some 24
#guard mix.firstOverload? 7 == none

example (t : Nat) :
    mix.demand t = mix.baseline t + Cycle.Pulse.concurrent mix.extras t :=
  mix.decomposition t
end AudioExamples.SizeABusWhenOnlySomeTracksCanPeakTogether
```

`Mix.overlapCount` bounds the number of combinations to check when any subset of tracks can peak. Each track contributes one choice for its baseline plus one for each possible peak offset. The count can grow exponentially with the number of tracks. The example calls the overlap search directly because it has four combinations and eight starts.

For two keys, `Mix.peakDemand_pair` proves that the peak equals `upperBound` if the peak windows intersect. Otherwise the peak falls short by one copy. This rule includes zero-duration tracks. Use `firstPeakTick` for the earliest peak. The witness `peakTick` keeps its original selection order and can still enumerate start phases.

For a lower threshold, compiled `firstDemand` checks when the baseline can cover the target with zero, one or two extra copies. It then finds the next tick with the required windows active. At tick 24 the baseline covers six copies and one track adds the seventh. A seven-channel bus fits that peak exactly. `Mix.peakDemand_eq_byOverlap` and `Mix.peakDemand_eq_byPhase` prove that all three searches give the same peak count even when they pick different ticks. `Mix.firstDemand_eq_byOverlap` and `Mix.firstDemand_eq_byPhase` prove that all three return the same earliest tick or all return `none`.

For recurring UI or effect windows, `Cycle.Pulse.concurrent` counts how many windows are active at a tick. It counts each window once, even when its own repetitions overlap. `Cycle.Pulse.overlaps` returns cycles paired with guaranteed counts. At each tick the largest count among the cycles firing then equals the actual count, as proved by `overlaps_spec`. Different pairs can describe the same tick, so adding their counts would overstate demand.

# Check a chart with lanes for hands, difficulty and score
%%%
tag := "modeling-lane-chart"
%%%

Notes come down in seven lanes, and two thumbs play them. The chart is legal data and fits the accents of the song. A second chart asks for a sixteenth note right after two notes, and no thumb is free for it.

Import `Gamelib.Interaction.LaneChart`.

```lean
namespace ModelingExamples.LaneChartHands
open Gamelib LaneChart

def tap (b : Rat) (l : Nat) : Note := {beat := b, lane := l}
def song : Song := {name := "Short Circuit", bpm := 150, preview := (0,16), sections := [
  ⟨"verse",16,3,[0,2]⟩,⟨"chorus",16,7,[0,1,2,3]⟩]}
def verse : List Note := [tap 0 1, tap 2 5]
def chorus : List Note := [tap 0 1, tap 0 5, tap 1 3, tap 2 2, tap 3 4]
def chart : Chart := {song, name := "easy", level := 3, notes := song.fill [[verse],[chorus]]}
/-- A sixteenth right after two notes. -/
def rushed : Chart := {chart with notes := [tap 0 1, tap 0 5, tap (1/4) 2]}

#guard chart.issues 7 == [] && chart.onAccent == 1 && chart.against == []
#guard song.previewIssues 5000 25000 == []

def phone : Screen := {name := "phone", first := 230, pitch := 190, fall := 520}
def thumb (name : String) (root low : Int) : Finger :=
  {name, root := (root,60), low, high := low+850}
def thumbs : List Finger := [thumb "left" (-50) 0,thumb "right" 1650 750]
def hands : Hands := {name := "", fingers := thumbs, speed := 450, glide := 350, again := 110, flick := 60}

#guard (plan? hands phone chart.hits).isSome
#guard stuck? hands phone rushed.hits == some 2
#guard contested 80 0 chart.hits == []

def rules : Rules := {windows := [40,65,80], worth := [100,80,50,0], harm := [0,0,20,60], keeps := 2}
def result (grades : List Nat) := tally rules [] [] (chart.hits.map (·.start)) grades
#guard (result (chart.notes.map fun _ => 0)).full
#guard (result (chart.notes.map fun _ => 3)).fell.isSome
end ModelingExamples.LaneChartHands
```

Beats are exact, and `hits` turns them into milliseconds. Lengths on the screen are tenths of a millimeter. {name Gamelib.LaneChart.plan?}`plan?` tries all assignments that the rules of the hands allow and returns one with the least load. {name Gamelib.LaneChart.plan?_none}`plan?_none` proves that a chart without a plan has no allowed assignment. The proof covers the model. Measure the reach and the speed of real hands.

Use {name Gamelib.LaneChart.Chart.rate}`Chart.rate` for a difficulty number and {name Gamelib.LaneChart.Scale.mislabeled}`Scale.mislabeled` to compare it with the shown level. The number is a model of load, so compare the order of the charts with real clear rates. Give the charts to {name Gamelib.LaneChart.tangled}`tangled` in the order of play to find two new patterns that appear together.

{name Gamelib.LaneChart.Player.perform}`Player.perform` plays a chart with a timing spread, missed notes and tired hands. The numbers of a player are assumptions. {name Gamelib.LaneChart.bestTeam?}`bestTeam?` tries all teams of cards. For the card draw and the event, {name Gamelib.Lab.Banner.worst}`Banner.worst` gives the price that always suffices and {name Gamelib.Lab.paywalled}`paywalled` lists the rewards that nobody reaches without money. To compare skill with cards, fill a {name Gamelib.Lab.Ladder}`Ladder` with a result for each player and team. {name Gamelib.Lab.Ladder.overtakes}`Ladder.overtakes` lists each weaker player whose cards beat a better player.

The accents and the strain of a section are your statements. No check hears the song, so play each chart with the music.
