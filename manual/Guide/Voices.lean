import VersoManual
import Gamelib.Presentation.CaptionTiming
import Gamelib.Time.Allocation
import Gamelib.Time.Capacity.Peak.Basic
import Gamelib.Time.Capacity.Runs
import Gamelib.Time.Channels
import Gamelib.Time.Fade.Voices
import Gamelib.Time.LoadIndex
import Gamelib.Time.Playback
import Gamelib.Time.Routing.Search
import Gamelib.Time.Schedule.Booking
import Gamelib.Time.Schedule.Debounce.Bounded
import Gamelib.Time.Schedule.Debounce.Stream
import Gamelib.Time.Segments
import Gamelib.Time.VoiceLimits.Basic
import Gamelib.Time.VoiceLimits.Repair
import Gamelib.Time.VoicePlan
import Gamelib.Time.VoiceStealing
import Gamelib.Time.VoiceStealing.Grouped
import Gamelib.Time.VoiceStealing.GroupedLimits
import Gamelib.Time.VoiceStealing.Playback
import Gamelib.Time.Voices.Durations
import Gamelib.Time.Voices.Inference
import Gamelib.Time.Voices.Measurement
import Gamelib.Time.Voices.Planning
import Gamelib.Time.Voices.Validation
import Gamelib.Time.WeightedAdmission.Planning

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Voices and channels" =>
%%%
tag := "audio-concurrent-sounds"
%%%

A device plays a limited number of sounds at the same time.

* Limits: {ref "audio-limit-overlapping-sounds-and-effects"}[overlapping sounds] and {ref "audio-debounce-sound-triggers"}[repeated sounds].
* Priorities: {ref "audio-simulate-voice-stealing-on-an-audio-bus"}[voice stealing] and {ref "audio-size-a-pool-with-protected-voices"}[protected voices].
* Channels: {ref "audio-selection-and-scheduling"}[choose sounds] and {ref "audio-routing-and-reassignment"}[route them].

# Limit overlapping sounds and effects
%%%
tag := "audio-limit-overlapping-sounds-and-effects"
%%%

Three sounds play on a bus with two voices. At tick 4 the bus needs an extra voice. Two sounds end at tick 5.

Import `Gamelib.Time.Capacity.Peak.Basic`, `Gamelib.Time.Capacity.Runs`.

```lean
namespace AudioExamples.LimitOverlappingSoundsAndEffects
open Gamelib

def bus : Capacity Nat := { limit := 2 }
def sounds : List (Booking Unit Nat) :=
  [⟨(),8,⟨0,5,by decide⟩⟩,⟨(),4,⟨3,10,by decide⟩⟩,⟨(),3,⟨4,5,by decide⟩⟩]
#guard bus.profile () sounds == [(0,1),(3,2),(4,3),(5,1),(10,0)]
#guard bus.peakPoint () sounds == (4,3)
#guard bus.peakPointDuring () sounds ⟨3,4,by decide⟩ == (3,2)
#guard bus.peakPointDuring () sounds ⟨3,5,by decide⟩ == (4,3)
#guard bus.overloads () sounds == [4]
#guard (bus.overloadSpans () sounds).map (fun w => (w.start,w.stop)) == [(4,5)]
private def checkResult1 : Bool :=
  (bus.overloadWindows () sounds).map (fun (w,ids) => (w.start,w.stop,ids)) ==
    [(4,5,[8,4,3])]
#guard checkResult1
#guard bus.select (Capacity.activeAt () sounds 4) [ascending id] == [3,4]

def solo := { bus with limit := 1 }
def review : Window := ⟨2,8,by decide⟩
#guard (solo.overloadSpans () sounds).map (fun w => (w.start,w.stop)) == [(3,4),(4,5)]
#guard (solo.overloadRuns () sounds review).map (fun w => (w.start,w.stop)) == [(3,5)]
#guard solo.overloadTicks () sounds review == 2
#guard solo.overloadTicks () sounds ⟨4,8,by decide⟩ == 1
#guard Window.continuous (solo.overloadRuns () sounds review) 2
end AudioExamples.LimitOverlappingSoundsAndEffects
```

Use one owner per resource pool. Each task costs one unit unless you supply a cost function. `peak` gives the smallest limit that covers every tick. `peak_spec` proves that `peakTime` returns the first tick with that load, including tick zero when all loads are zero. The search checks booking boundaries, so a long silence adds no work.

`peakPoint` returns the earliest peak tick and its load in one scan of the profile. `peakPointDuring` restricts the scan to a window and counts sounds already active at its start. Use {name Gamelib.Capacity.peakTimeDuring}`Capacity.peakTimeDuring` to locate the first maximum inside a window. The window from tick 3 up to tick 4 excludes the third sound. Extending the stop to tick 5 includes it. A silent window peaks at its start.

Use `profile` for a timeline of (tick, load) pairs. The sweep sorts starts and stops, then records one sample after all changes at each boundary. `mem_profile` and `profile_order` prove that each boundary appears once, in increasing order, with the same load as `loadAt`.

Use `overloads` for start ticks or `overloadSpans` for half-open windows. Each window includes its start and excludes its stop. `overloadSpans_iff` proves that the windows cover exactly the ticks where demand exceeds capacity. A boundary splits a window even when one task replaces another at the same cost.

With one voice, the bus exceeds its limit at ticks 3 and 4. The third sound starts at tick 4, so `overloadSpans` splits the report there. Use `overloadRuns` to keep those ticks together. Both `overloadRuns` and `overloadTicks` clip the result to the review window. Starting the review at tick 4 leaves one overloaded tick. `overloadTicks_eq` proves agreement with a tick-by-tick count.

Request `overloadWindows` when you also need the active tasks in booking order, including duplicates. This report can grow quadratically if many tasks stay active across many boundaries. Use `overloadSpans` to avoid building those lists.

`overloadWindows_iff` proves that the report covers exactly the ticks above the limit and lists the tasks active at each tick. `overloadWindows_unique` rules out distinct windows covering the same tick. `peak_le_iff` connects the budget check to an empty list of overloads.

Use `select` at each scheduling decision. Equal ranks retain input order. Tasks that exceed the remaining budget leave room for later tasks. The caller decides whether a skipped effect can resume.

# Suppress repeated sounds before booking voices
%%%
tag := "audio-debounce-sound-triggers"
%%%

Allow one footstep per runner every four ticks. Two surfaces request different clips for Ada at tick 10.
Keep the first request and let Bo play a sound on the same tick.

Import `Gamelib.Time.Schedule.Debounce.Stream`, `Gamelib.Time.Schedule.Booking`.

```lean
namespace AudioExamples.Footsteps
open Gamelib

def steps : Timeline Nat (String × String) :=
  [⟨14,"Ada","sand"⟩, ⟨10,"Ada","wood"⟩, ⟨10,"Bo","stone"⟩,
   ⟨10,"Ada","metal"⟩, ⟨13,"Ada","grass"⟩]

def accepted := Timeline.debounce Prod.fst 4 steps
#guard accepted == [⟨10,"Ada","wood"⟩, ⟨10,"Bo","stone"⟩, ⟨14,"Ada","sand"⟩]

def bookings : List (Booking Unit String) :=
  accepted.map fun e => ⟨(),e.event.2,Window.mk e.atTime (e.atTime + 2) (by omega)⟩
#guard bookings.map Booking.task == ["wood","stone","sand"]
end AudioExamples.Footsteps
```

{name Gamelib.Timeline.debounce}`Timeline.debounce` sorts requests by tick and preserves input order at ties.
Ada's suppressed step at tick 13 leaves her cooldown unchanged. Her next step qualifies at tick 14, exactly four ticks after the wood sound.
The two-tick bookings control playback duration independently of the cooldown.

For live playback, send requests in chronological order. Carry the returned state into the next frame.
Here the requests at tick 10 span two batches.

Continue in the same file.

```lean
namespace AudioExamples.Footsteps
open Gamelib

def start : Timeline.Debouncer String := {}
def runner (sound : String × String) := sound.1
#guard (start.push runner 4 steps).isNone

def firstFrame : Timeline Nat (String × String) := [⟨10,"Ada","wood"⟩]
def secondFrame : Timeline Nat (String × String) :=
  [⟨10,"Bo","stone"⟩, ⟨10,"Ada","metal"⟩, ⟨13,"Ada","grass"⟩]
def frames := do
  let (a,first) ← start.push runner 4 firstFrame
  let (b,second) ← a.push runner 4 secondFrame
  return (b,first ++ second)

private def orderedFootsteps : Bool :=
  frames.any fun (state,played) =>
    state.through == some 13 &&
      (state.push runner 4 [⟨12,"Bo","sand"⟩]).isNone &&
      (state.push runner 4 [⟨14,"Ada","sand"⟩]).any fun (_,last) =>
        played ++ last == accepted
#guard orderedFootsteps
end AudioExamples.Footsteps
```

{name Gamelib.Timeline.Debouncer.push}`push` rejects decreasing ticks within a batch or across batches. Equal ticks keep arrival order.
The suppressed grass sound advances `through` to 13, so a request at tick 12 now fails even for Bo.
Ada's cooldown still runs from tick 10, and her sand sound plays at tick 14.

At tick 14, Bo's last step reaches the four-tick boundary just as Ada starts another cooldown.
Remove Bo's timestamp and compare the next batch with and without cleanup.

Continue in the same file.

```lean
namespace AudioExamples.Footsteps
open Gamelib

def atBoundary := do
  let (state,_) ← frames
  let (next,_) ← state.push runner 4 [⟨14,"Ada","sand"⟩]
  return next

def nextSteps : Timeline Nat (String × String) := [⟨14,"Bo","wood"⟩, ⟨15,"Ada","grass"⟩]
def play (state : Timeline.Debouncer String) (gap : Nat) :=
  (state.push runner gap nextSteps).map Prod.snd

#guard atBoundary.any fun state =>
  let clean := state.prune 4
  state.size == 2 && clean.size == 1 &&
    clean.through == some 14 &&
    clean.lastAccepted? "Bo" == none &&
    clean.lastAccepted? "Ada" == some 14 &&
    play clean 4 == play state 4 &&
    play clean 4 == some [⟨14,"Bo","wood"⟩] &&
    play clean 5 != play state 5

private def batchedFootsteps : Bool :=
  (start.pushBatches runner 4 [firstFrame,secondFrame,[⟨14,"Ada","sand"⟩]]).any fun (s,played) =>
    played == accepted && s.through == some 14 && s.size == 1
#guard batchedFootsteps
end AudioExamples.Footsteps
```

{name Gamelib.Timeline.Debouncer.prune}`prune` scans the table and leaves the input clock unchanged.
Run it between batches when many keys have expired.
Later batches can use the same gap or a shorter one. With a five-tick gap, Bo's step at tick 10 would still block the wood sound at tick 14.

{name Gamelib.Timeline.Debouncer.pushBatches}`pushBatches` prunes after each batch. An empty list of batches leaves the state unchanged.
{name Gamelib.Timeline.Debouncer.pushBatches_output}`pushBatches_output` proves that one `push` on the concatenated input agrees on acceptance and emitted events.

# Change footstep cooldowns during play
%%%
tag := "audio-vary-footstep-cooldown"
%%%

Allow a footstep every two ticks while running and every five ticks while walking.
Keep five ticks of history so that switching to walking still accounts for the last running step.
{ref "audio-debounce-sound-triggers"}[Pruning at the current gap] would discard Ada's tick 10 at tick 12.

Import `Gamelib.Time.Schedule.Debounce.Bounded`.

```lean
namespace AudioExamples.FootstepCooldown
open Gamelib

def start := Timeline.Debouncer.Bounded.start (K := String) 5
def running := start.push id 2 [⟨10,"Ada"⟩,⟨12,"Bo"⟩]

private def runningTracksBothKeys : Bool :=
  running.toOption.any fun (s,_) =>
    s.through == some 12 && s.lastAccepted? "Ada" == some 10
#guard runningTracksBothKeys

def walking := do
  let (s,_) ← running
  s.push id 5 [⟨14,"Ada"⟩,⟨15,"Ada"⟩]

private def walkingKeepsRecentKeys : Bool :=
  walking.toOption.any fun (s,played) =>
    played == [⟨15,"Ada"⟩] &&
      (s.push id 2 [⟨17,"Ada"⟩]).toOption.any fun (next,out) =>
        out == [⟨17,"Ada"⟩] && next.size == 1 && next.lastAccepted? "Bo" == none
#guard walkingKeepsRecentKeys

def errorAt (gap : Nat) (steps : Timeline Nat String) :=
  match walking.bind (fun pair => pair.1.push id gap steps) with
  | .error issue => some issue
  | .ok _ => none

#guard errorAt 5 [⟨14,"Bo"⟩] == some .backward
#guard errorAt 6 [⟨14,"Bo"⟩] == some (.overLimit 6 5)
#guard errorAt 6 [] == some (.overLimit 6 5)
end AudioExamples.FootstepCooldown
```

Ada's first walking step at tick 14 falls inside the new gap. The step at tick 15 plays.
When Ada runs again at tick 17, Bo's last step is five ticks old and expires.
{name Gamelib.Timeline.Debouncer.Bounded.push}`push` checks the gap against the fixed limit before inspecting timestamps, even for an empty batch.

Compare this stream with a reference that keeps every key's last accepted tick.
{name Gamelib.Timeline.Debouncer.Bounded.start_matches}`start_matches` establishes the comparison for two empty streams.
Their input clocks agree. For every key, the bounded stream returns the same timestamp or absence as the reference after pruning at the fixed limit.

For any gap within the limit, {name Gamelib.Timeline.Debouncer.Bounded.push_matches}`push_matches` proves that if the reference accepts a batch, the bounded stream emits the same events in the same order.
It keeps the limit unchanged and preserves the comparison for the next batch, even if the gap changes.

# Compare extra reservations on one timeline
%%%
tag := "audio-compare-extra-reservations-on-one-timeline"
%%%

A bus already carries two sounds at tick 4. Adding one sound there reaches the limit of three. Adding two would exceed it. Compare both proposals from the same index.

Import `Gamelib.Time.LoadIndex`.

```lean
namespace AudioExamples.CompareExtraReservationsOnOneTimeline
open Gamelib

def bus : Capacity String := {limit := 3}
def sounds : List (Booking Unit String) :=
  [⟨(),"wind",⟨0,6,by decide⟩⟩,⟨(),"chime",⟨4,8,by decide⟩⟩]
def original := LoadIndex.build bus () sounds 12
def overlap : Window := ⟨4,6,by decide⟩
def oneMore := original.add overlap 1
def proposed : List (Booking Unit String) :=
  [⟨(),"click",overlap⟩,⟨(),"echo",overlap⟩]
def twoMore := original.addBookings bus () proposed

example : twoMore = LoadIndex.build bus () (sounds ++ proposed) 12 :=
  (LoadIndex.build_append bus () sounds 12 proposed).symm

#guard original.peakDuring overlap == 2
#guard oneMore.peakDuring overlap == bus.limit
#guard twoMore.peakDuring overlap == 4
#guard oneMore.firstExcess ⟨0,12,by decide⟩ bus.limit == none
#guard twoMore.firstExcess ⟨0,12,by decide⟩ bus.limit == some (4,4)
#guard twoMore.firstExcess ⟨5,8,by decide⟩ bus.limit == some (5,4)
#guard twoMore.peakDuring ⟨6,8,by decide⟩ == 1
#guard twoMore.peakDuring ⟨12,20,by decide⟩ == 0
#guard twoMore.peakPointDuring? ⟨0,12,by decide⟩ == some (4,4)
#guard twoMore.peakPointDuring? ⟨9,20,by decide⟩ == some (9,0)
#guard twoMore.peakPointDuring? ⟨12,20,by decide⟩ == none

def short := LoadIndex.build bus () sounds 4
#guard short.peakPointDuring? ⟨0,8,by decide⟩ == some (0,1)
#guard original.peakPointDuring? ⟨0,8,by decide⟩ == some (4,2)

example (w : Window) (inside : w.stop ≤ 12) :
    original.peakDuring w = bus.peakDuring () sounds w :=
  (LoadIndex.build_represents bus () sounds 12).peakDuring_eq bus () sounds w
    (by simpa using inside)

#guard bus.firstOverload? () sounds == none
#guard bus.firstExcess () sounds ⟨0,4,by decide⟩ 1 == none
#guard bus.firstExcess () sounds ⟨0,8,by decide⟩ 1 == some (4,2)
#guard bus.firstExcessAfter () sounds 5 1 == some (5,2)
#guard (LoadIndex.build bus () sounds 4).firstExcess ⟨0,8,by decide⟩ 1 == none

example (w : Window) (limit : Nat) (inside : w.stop ≤ 12) :
    original.firstExcess w limit = bus.firstExcess () sounds w limit :=
  (LoadIndex.build_represents bus () sounds 12).firstExcess_eq bus () sounds w limit
    (by simpa using inside)
end AudioExamples.CompareExtraReservationsOnOneTimeline
```

Use `Capacity.firstOverload?` to check the configured limit over the whole recording. The original bus stays under three voices. To preview a limit of one, use `Capacity.firstExcess` for a window or `Capacity.firstExcessAfter` for all ticks from a cut onward. The wind and chime first overlap at tick 4. An index ending at tick 4 misses that overlap. `Represents.firstExcess_filter` proves that the index retains the first excess exactly when its tick precedes the index end.

`LoadIndex.firstExcess` returns the first tick above the limit inside the query and the load at that tick. A query starting during an overload reports its own start. Equality passes. The search skips spans whose peak fits the limit. `Represents.firstExcess_spec` proves the reported load and excludes earlier failures in the query. `Represents.firstExcess_none` equates a clean result with a passing peak check.

The last argument of `build` is the exclusive stop tick. `peakPointDuring?` returns the earliest peak tick and its load. The index ending at tick 4 sees only the wind, so its peak is one voice at tick 0. The longer index sees both sounds at tick 4. {name Gamelib.LoadIndex.Represents.peakPointDuring_clip}`Represents.peakPointDuring_clip` proves agreement with the calendar after clipping the window to the index horizon.

A silent window starting at tick 9 still contains three indexed ticks. Its first peak is `some (9,0)`. A window starting at tick 12 contains no indexed ticks. Both `peakPointDuring?` and `peakTimeDuring?` return `none` there, while `peakDuring` returns zero.

Use `LoadIndex.empty stop` to start without bookings. `add` reserves a nonnegative amount over one window. `addBookings` adds each matching booking at its assigned cost, including repeated entries. Both operations preserve earlier versions and record demand above the limit. `build_append` proves that adding a batch gives the same index as building the concatenated schedule. Each individual reservation or query visits a logarithmic number of nodes in the horizon.

`build_represents` relates the index to the chosen owner's scheduled load. `Represents.add` describes the updated cost at every indexed tick. `Represents.peakDuring_iff` proves that a peak fits a budget exactly when every indexed tick in the query fits.

# Simulate voice stealing on an audio bus
%%%
tag := "audio-simulate-voice-stealing-on-an-audio-bus"
%%%

A warning interrupts a long ambient sound on a bus with one voice. A second ambient request arrives while the warning plays. The bus falls silent when the warning ends because neither ambient request resumes.

Import `Gamelib.Time.Voices.Durations`.

```lean
namespace AudioExamples.SimulateVoiceStealingOnAnAudioBus
open Gamelib

def bus : VoicePool String :=
  ⟨1,fun clip => if clip == "warning" then 10 else 1⟩

def sounds : List (Booking String String) := [
  ⟨"effects","wind",⟨0,10,by decide⟩⟩,
  ⟨"effects","warning",⟨3,5,by decide⟩⟩,
  ⟨"effects","wind",⟨4,8,by decide⟩⟩]

#guard VoicePool.required "effects" sounds == 3
#guard (bus.firstLoss "effects" sounds).map (·.tick) == some 3
#guard bus.capacity.peakTime "effects" sounds == 4

def schedule := VoicePool.prepare "effects" sounds
#guard (schedule.firstLoss {bus with limit := 2}).map (·.tick) == some 4
#guard (schedule.firstLoss {bus with limit := 3}).isNone

def trace := schedule.frames bus
#guard trace.map (·.tick) == [0,3,4]
#guard trace.map (fun f => f.interrupted.map (·.index)) == [[],[0],[]]
#guard trace.map (fun f => f.rejected.map (·.index)) == [[],[],[2]]
#guard (VoicePool.snapshot trace 4).map (·.task) == ["warning"]
#guard (VoicePool.snapshot trace 5).isEmpty

def playback := VoicePool.indexTrace trace
#guard (playback.frameAt 5).map (·.tick) == some 4
#guard (playback.snapshot 5).isEmpty
#guard (playback.snapshot 2).map (·.task) == ["wind"]
#guard ((bus.playbackIndex "effects" sounds).snapshot 4).map (·.task) == ["warning"]

private def checkResult1 : Bool :=
  (bus.durations "effects" sounds).map (fun (v,n) => (v.index,n)) ==
    [(0,3),(1,2),(2,0)]
#guard checkResult1
end AudioExamples.SimulateVoiceStealingOnAnAudioBus
```

Use `VoicePool.required` to size the bus before choosing priorities. All three original windows overlap at tick 4, so preserving every sound takes three voices. `required_iff` proves that this minimum works for any priority function.

Use `bus.firstLoss` to inspect the earliest interruption or rejection without processing later batches. Here the first loss happens at tick 3, before peak demand. `firstLoss_spec` proves that the original demand first exceeds the limit at this tick. Later demand still counts interrupted clips until their scheduled stops, so a later overload need not cause another loss.

Use `VoicePool.prepare` once when testing several limits or priority functions on the same bus. It indexes bookings by start tick and preserves input order within each batch. `schedule.frames bus` returns the same trace as `bus.frames "effects" sounds`. The theorem `prepared_firstLoss` proves that both ways of finding the first loss agree.

Each booking takes one voice. `VoicePool.frames` groups starts on the selected bus by tick. It releases expired voices before ranking the remaining voices and new requests together. Higher scores win. Equal scores preserve the incumbent first, then the earlier input occurrence. Indices start at zero in the original booking list across all buses.

Each frame lists the voices still playing after the decision. `started` selects new admissions. `lost` combines interrupted voices and rejected arrivals. Natural endings never appear in `lost`. Use `playingAt` for a single query or `VoicePool.snapshot` if you already have a trace.

For repeated queries, keep the result of `VoicePool.indexTrace trace` or build it from bookings with `bus.playbackIndex "effects" sounds`. The index takes logarithmic time to find the last frame in input order whose tick is at or before the query. Its `snapshot` then checks each voice in that frame for expiration. At tick 5 the last frame is still tick 4, but the warning has ended. The theorem `indexTrace_snapshot` proves agreement with the list scan even for unsorted traces and duplicate ticks.

Use `durations` to check how much of each sound plays. The first wind plays for three ticks, the warning plays for two and the rejected wind plays for zero. The result follows booking order on the selected bus. `duration_iff` proves that an occurrence with duration `n` appears in `playingAt` exactly from its scheduled start up to, but excluding, `start + n`. The calculation visits start batches and indexes losses by booking number, so it does not need to sample every tick.

`frames_valid` proves that every arrival appears once, a loss requires a full pool, and no lost voice outranks a survivor. `no_resumption` excludes lost occurrences from all later frames. A new booking of the same clip can play again. The model assumes fixed priority and immediate cuts. It does not model fades or virtual playback.

## Validate a recorded voice trace
%%%
tag := "audio-validate-voice-trace"
%%%

A bell replaces a spoken line at tick 6. The recording must list the interrupted line in `lost`. Omitting it would make duration calculations treat the line as playing until tick 9.

Import `Gamelib.Time.Voices.Validation`, `Gamelib.Presentation.CaptionTiming`.

```lean
namespace AudioExamples.ValidateVoiceTrace
open Gamelib VoicePool

def clips : List (Booking Unit String) :=
  [⟨(),"line",⟨1,9,by decide⟩⟩, ⟨(),"bell",⟨6,8,by decide⟩⟩]
def line : Voice String := ⟨0,"line",⟨1,9,by decide⟩⟩
def bell : Voice String := ⟨1,"bell",⟨6,8,by decide⟩⟩
def first : Frame String := ⟨1,[line],[]⟩
def trace : List (Frame String) := [first,⟨6,[bell],[line]⟩]

#guard traceIssue () clips [first] == some (.missingFrame 6)
#guard traceIssue () clips [first,⟨6,[bell],[]⟩] == some (.accounting 6)
#guard traceIssue () clips trace == none

def text (v : Voice String) := if v.task == "line" then some "Stop!" else none
def fade (_ : Voice String) : Fade := {}
def level (_ : Voice String) : Rat := 1
def rows := Caption.timeTrace () clips text String.length fade level 0 0 trace

#guard rows.map (fun c => (c.slot.start,c.slot.stop)) == [(1,6)]
example : (Caption.auditGainTrace rows () clips fade level
    (fun v => (text v).isSome) 0 0 trace).ok := by
  have path := (traceIssue_eq_none_iff () clips trace).mp (by decide)
  exact Caption.timeTrace_audit () clips text String.length fade level 0 0 trace path
end AudioExamples.ValidateVoiceTrace
```

Import `Gamelib.Time.Voices.Validation` alone for the recording check. Supply one frame per distinct start tick on the selected bus, in ascending order. Use the original booking indices across all buses. Each surviving or arriving voice must appear exactly once across `playing` and `lost`. Order within each list is unrestricted. Omit voices that end naturally at or before the tick.

`traceIssue` stops at the first mismatch. It reports an early end, extra trailing frame, wrong tick or accounting error. The check compares the index, task and both window endpoints. It requires decidable task equality. A result of `none` proves `Follows` for this schedule. The recording may still exceed a channel limit or disregard priorities. Use {ref "audio-compare-voice-policy"}[the policy comparison] to check those decisions.

## Compare a recording with a voice policy
%%%
tag := "audio-compare-voice-policy"
%%%

A line starts before an alert on a single channel. Both clips have the same score. The incumbent keeps the channel at tick 3. A recording that replaces the line accounts for both voices but chooses the wrong survivor.

Import `Gamelib.Time.Voices.Validation`, `Gamelib.Time.Voices.Measurement`.

```lean
namespace AudioExamples.CompareVoicePolicy
open Gamelib VoicePool

def clips : List (Booking Unit String) :=
  [⟨(),"line",⟨0,5,by decide⟩⟩,⟨(),"alert",⟨3,6,by decide⟩⟩]
def line : Voice String := ⟨0,"line",⟨0,5,by decide⟩⟩
def alert : Voice String := ⟨1,"alert",⟨3,6,by decide⟩⟩
def pool : VoicePool String := ⟨1,fun _ => 0⟩
def expected := pool.frames () clips
def recording (last : Frame String) : List (Frame String) :=
  [⟨0,[line],[]⟩,last]

def replaced := recording ⟨3,[alert],[line]⟩
#guard traceIssue () clips replaced == none
#guard allocationIssue expected replaced == some (.selection 3 [0] [1])
#guard allocationIssue expected (recording ⟨3,[line,alert],[]⟩) == some (.playingCount 3 1 2)
#guard allocationIssue expected (recording ⟨3,[line],[alert]⟩) == none

example (recorded : List (Frame String)) (ok : allocationIssue expected recorded = none) :
    traceDurations () clips recorded = pool.durations () clips := by
  have same := (allocationIssue_eq_none_iff ..).mp ok
  exact (same.traceDurations_eq () clips).symm
end AudioExamples.CompareVoicePolicy
```

Pass the reference frames first. Use `pool.frames` for fixed priorities or `policy.rule.frames` for a replacement policy. A match preserves the playing and lost groups separately, including repeated occurrences. The order inside each group may differ. Use frame equality if order matters.

At the first mismatch, `.trace` reports a tick or accounting error. If both frames contain the same voices, `.playingCount` reports the expected and recorded counts, or `.selection` lists the expected and recorded survivors by booking index. A count mismatch can mean too few or too many voices.

`SameAllocation.follows` transfers a valid reference's accounting proof to the recording. `SameAllocation.snapshot_perm` preserves playback membership at every tick. If the reference itself comes from an external recording, {ref "audio-validate-voice-trace"}[check its accounting] first. Two matching recordings alone cannot establish which policy produced them.

## Infer the channel count from a recording
%%%
tag := "audio-infer-channel-count"
%%%

A warning interrupts an ambient loop. The recording lists one survivor and one loss at tick 3. A fixed priority policy can reproduce that decision with exactly one channel. If both sounds survive instead, the recording only establishes a minimum of two channels.

Import `Gamelib.Time.Voices.Inference`.

```lean
namespace AudioExamples.InferChannelCount
open Gamelib VoicePool

def sounds : List (Booking Unit String) :=
  [⟨(),"loop",⟨0,8,by decide⟩⟩, ⟨(),"warning",⟨3,5,by decide⟩⟩]
def loopVoice : Voice String := ⟨0,"loop",⟨0,8,by decide⟩⟩
def warning : Voice String := ⟨1,"warning",⟨3,5,by decide⟩⟩
def start : Frame String := ⟨0,[loopVoice],[]⟩
def cut : Frame String := ⟨3,[warning],[loopVoice]⟩
def both : Frame String := ⟨3,[loopVoice,warning],[]⟩
def ranked : VoicePool.Allocation String := .priority fun clip =>
  if clip == "warning" then 1 else 0
def protectedLoop : VoicePool.Allocation String := .stealing fun _ _ => none

#guard (ranked.inferCapacity () sounds [start,cut]).toOption == some (.exact 1)
#guard (ranked.inferCapacity () sounds [start,both]).toOption == some (.atLeast 2)

def mismatch (rule : VoicePool.Allocation String) : Option AllocationIssue :=
  match rule.inferCapacity () sounds [start,cut] with
  | .error issue => some issue
  | .ok _ => none

#guard mismatch protectedLoop == some (.selection 3 [0] [1])
end AudioExamples.InferChannelCount
```

The second policy protects the loop. With one channel it rejects the warning. With two or more it admits both sounds. No capacity can reproduce the interruption under that policy.

`inferCapacity` replays the schedule once at the largest recorded survivor count. Both policies fill the pool before dropping a voice. If a loss occurs, the count at that tick fixes the capacity. Without losses, any larger pool preserves the same decisions. An empty trace on an empty bus gives `.atLeast 0`. Rejecting every request on a nonempty bus gives `.exact 0` when the recording matches the schedule.

`inferCapacity_spec` proves that `CapacityMatch.accepts` describes every matching capacity. An error rules out all capacities and reports the first mismatch at the tested count. Use {ref "audio-compare-voice-policy"}[the policy comparison] to inspect a particular capacity.

## Share one channel count across recordings
%%%
tag := "audio-shared-recorded-capacity"
%%%

Two scenes use the same sound schedule. In the first recording a warning cuts off the loop. In the second both play. The first recording requires exactly one channel and the second requires at least two. Each recording is possible on its own.

Import `Gamelib.Time.Voices.Inference`, `Gamelib.Time.VoiceLimits.Basic`.

```lean
namespace AudioExamples.SharedRecordedCapacity
open Gamelib VoicePool

inductive Scene where
  | intro | arena | menu
  deriving DecidableEq, Repr

open Scene

def clips : List (Booking Unit Nat) :=
  [⟨(),1,⟨0,8,by decide⟩⟩, ⟨(),2,⟨3,5,by decide⟩⟩]
def ambient : Voice Nat := ⟨0,1,⟨0,8,by decide⟩⟩
def warning : Voice Nat := ⟨1,2,⟨3,5,by decide⟩⟩
def start : Frame Nat := ⟨0,[ambient],[]⟩
def policy : VoicePool.Allocation Nat := .priority id

def infer (scene : Scene) :=
  match scene with
  | intro => policy.inferCapacity () clips [start,⟨3,[warning],[ambient]⟩]
  | arena => policy.inferCapacity () clips [start,⟨3,[ambient,warning],[]⟩]
  | menu => policy.inferCapacity () (clips.take 1) [start]

def conflict :=
  match CapacityMatch.shared infer [menu,intro,arena] with
  | .error issue => some issue
  | .ok _ => none

#guard conflict == some (.conflict intro (.exact 1) arena (.atLeast 2))

def compatible := (CapacityMatch.shared infer [menu,arena]).toOption
#guard compatible == some (.atLeast 2)

def limits : VoicePool.Limits := ⟨#[false,true,false],true⟩
#guard limits.minimum == some 1
#guard compatible.bind limits.minimumMatching == some 3
end AudioExamples.SharedRecordedCapacity
```

`CapacityMatch.shared` visits scenes in order. A failed replay returns `.invalid` with the scene and its original error. A conflict identifies two scenes whose results cannot hold together. Equal constraints keep their earliest source. With no scenes, every size qualifies. Use `shared_accepts` with `Allocation.inferCapacity_accepts` to relate a shared result to every recording.

The separate gameplay check passes at one channel and at three or more. The menu and arena require at least two, so three is the smallest compatible setting. `Limits.minimumMatching` tests an exact count once. For a lower bound it skips smaller capacities and checks the constant tail at most once. A result of `none` rules out every capacity that satisfies both constraints.

These scenes run separately. If the clips compete for channels at the same time, combine their bookings before simulating playback.

## Diagnose conflicting voice limits across scenes
%%%
tag := "audio-repair-voice-limits"
%%%

Three scenes need one shared channel count. The menu accepts 1 or 2, the arena accepts 2 or 3, and the replay accepts 1 or 3. Each pair has a solution. No count works for all three.

In each `Limits` table, the array starts at capacity 0. The final Boolean applies to every capacity beyond the array. The {ref "audio-shared-recorded-capacity"}[recording constraint] defaults to `.atLeast 0` and stays fixed when you remove a check.

Import `Gamelib.Time.VoiceLimits.Repair`.

```lean
namespace AudioExamples.RepairVoiceLimits
open Gamelib VoicePool

def menu : Limits := ⟨#[false, true, true], false⟩
def arena : Limits := ⟨#[false, false, true, true], false⟩
def replay : Limits := ⟨#[false, true, false, true], false⟩
def scenes := [menu, arena, replay]

#guard Limits.feasible? [menu, arena] == some 2
#guard Limits.feasible? [arena, replay] == some 3
#guard Limits.feasible? [menu, replay] == some 1
#guard (Limits.singleRepairs? [menu, arena]).isNone
#guard (Limits.feasible? scenes).isNone
#guard Limits.conflict? scenes == some [0, 1, 2]
#guard Limits.singleRepairs? scenes == some [0, 1, 2]
#guard Limits.bestRepair scenes (.atLeast 0) == (1, [1])
#guard Limits.singleRepairs? scenes (.exact 2) == some [2]
#guard Limits.bestRepair scenes (.exact 2) == (2, [2])

def credits : Limits := ⟨#[false, false, false, false, true], false⟩
def extended := scenes ++ [credits]

#guard Limits.conflict? extended == some [0, 1, 2]
#guard (Limits.feasible? [menu, credits]).isNone
#guard Limits.singleRepairs? extended == some []
#guard Limits.failedAt extended 1 == [1, 3]
#guard Limits.bestRepair extended (.atLeast 0) == (1, [1, 3])

end AudioExamples.RepairVoiceLimits
```

Read the indices from zero in scene order. Removing any one of the first three checks resolves the original conflict. By {name Gamelib.VoicePool.Limits.bestRepair_spec}`Limits.bestRepair_spec`, `bestRepair` minimizes the number of removals across the entire list and breaks ties by choosing the smallest permitted capacity. At capacity 1, only the arena fails. If the recording fixes the count at 2, only the replay fails.

The credits require exactly four channels. `conflict?` still reports the first three checks because it reduces the first failing prefix to an irreducible set. Every member matters within that set. A smaller conflict exists later because the menu and credits alone disagree.

For the extended list, `singleRepairs?` returns `some []` because no single removal suffices. It returns `none` when the original list already passes. At capacity 1, the arena and credits checks both fail.

Require at least two channels for overlapping dialogue. Pass this rule separately so that only the scene checks can fail.

Continue in the same file.

```lean
namespace AudioExamples.RepairVoiceLimits
open Gamelib VoicePool

def dialogue : Limits := ⟨#[false, false], true⟩

#guard Limits.bestRepairKeeping scenes dialogue == some (2, [2])
#guard Limits.bestRepairKeeping scenes dialogue (.exact 3) == some (3, [0])
#guard (Limits.bestRepairKeeping scenes dialogue (.exact 1)).isNone

end AudioExamples.RepairVoiceLimits
```

Both 2 and 3 channels fail one scene, so `bestRepairKeeping` chooses 2 and reports the replay at index 2 in `scenes`. A recording that requires exactly 3 channels leaves the menu at index 0 as the only failure. With exactly 1 channel, no capacity satisfies both mandatory constraints, even if you remove every scene check.

## Guarantee a minimum playback time
%%%
tag := "audio-guarantee-a-minimum-playback-time"
%%%

A wind loop starts at tick 0. A higher-priority warning arrives at tick 3 and lasts two ticks. A second wind request arrives at tick 4. Keeping every clip requires three voices, but one voice can play the first two ticks of wind and the entire warning.

Import `Gamelib.Time.Voices.Planning`.

```lean
namespace AudioExamples.GuaranteeAMinimumPlaybackTime
open Gamelib

def sounds : List (Booking Unit String) := [
  ⟨(),"wind",⟨0,10,by decide⟩⟩,
  ⟨(),"warning",⟨3,5,by decide⟩⟩,
  ⟨(),"wind",⟨4,8,by decide⟩⟩]

def priority (clip : String) := if clip == "warning" then 10 else 1

def need (v : VoicePool.Voice String) :=
  if v.task == "warning" then v.slot.stop - v.slot.start
  else if v.index == 0 then 2 else 0

#guard VoicePool.required () sounds == 3
private def checkResult1 : Bool :=
  match VoicePool.minimumFor () sounds need priority with
    | .ok n => n == 1
    | .error _ => false
#guard checkResult1

def bus : VoicePool String := ⟨1,priority⟩
#guard (bus.shortfalls () sounds need).isEmpty
private def checkResult2 : Bool :=
  (bus.shortfalls () sounds (fun _ => 1)).map (fun (v,n) => (v.index,n)) == [(2,0)]
#guard checkResult2
end AudioExamples.GuaranteeAMinimumPlaybackTime
```

The minimum counts consecutive ticks from the scheduled start. Zero allows a request to be rejected. All requests still compete for voices until their scheduled end or interruption. A minimum changes the check without changing playback.

`shortfalls` returns the missed occurrences and their actual durations in booking order. `shortfalls_empty_iff` connects an empty report to playback at every required tick. `minimumFor_spec` proves the smallest passing pool size for the supplied priorities. An `.error` identifies a request whose minimum exceeds its entire booking, which no pool size can fix.

The search reuses the start batches while testing sizes below peak demand. If every clip must finish, the answer follows directly from peak demand.

## Choose priorities for a fixed voice limit
%%%
tag := "audio-choose-priorities-for-a-fixed-voice-limit"
%%%

The effects bus has one voice. Keeping the wind playing costs two missed warning ticks and four missed ticks of the second wind. Interrupting the wind for the warning costs seven ticks of the first wind and four of the second. The interruption becomes cheaper when each missed warning tick costs six points.

Import `Gamelib.Time.Voices.Planning`.

```lean
namespace AudioExamples.ChoosePrioritiesForAFixedVoiceLimit
open Gamelib

def sounds : List (Booking Unit String) := [
  ⟨(),"wind",⟨0,10,by decide⟩⟩,
  ⟨(),"warning",⟨3,5,by decide⟩⟩,
  ⟨(),"wind",⟨4,8,by decide⟩⟩]

def need (v : VoicePool.Voice String) := v.slot.stop - v.slot.start
def weight (warningCost : Nat) (v : VoicePool.Voice String) :=
  if v.task == "warning" then warningCost else 1
def priority (favored clip : String) := if clip == favored then 1 else 0
def choose (warningCost : Nat) :=
  VoicePool.bestPriority () sounds need (weight warningCost) 1 ["wind","warning"] priority

#guard choose 1 == some ("wind",6)
#guard choose 6 == some ("warning",11)
def winner : VoicePool String := ⟨1,priority "warning"⟩
#guard winner.shortfallCost () sounds need (weight 6) == 11
private def checkResult1 : Bool :=
  (winner.shortfalls () sounds need).map (fun (v,n) => (v.index,n)) == [(0,3),(2,0)]
#guard checkResult1
end AudioExamples.ChoosePrioritiesForAFixedVoiceLimit
```

`shortfallCost` charges each occurrence for the ticks missing from its requested minimum. Extra playback earns no credit. A zero weight waives the charge while the sound still competes for a voice. With positive weights, `shortfallCost_zero_iff` proves that a zero score means every occurrence meets its minimum and conversely.

`bestPriority` groups starts once and simulates each supplied policy. It returns the first policy with the lowest cost and its score, or `none` for an empty candidate list. `bestPriority_spec` proves optimality for this bus, booking list, voice limit and set of candidates. An impossible minimum still incurs a charge. Use `minimumFor` to check whether the requested durations are possible.

## Share one priority policy across scenes
%%%
tag := "audio-share-one-priority-policy-across-scenes"
%%%

A short notification and a longer voice line start together on a bus with one voice. In the lobby, missing the notification costs one point and losing the line costs three. The tutorial requires the notification to play. Its minimum rules out the cheaper lobby policy.

Import `Gamelib.Time.VoicePlan`.

```lean
namespace AudioExamples.ShareOnePriorityPolicyAcrossScenes
open Gamelib Gamelib.VoicePool

def lobby : Scenario Unit String where
  bus := ()
  bookings := [⟨(),"notice",⟨0,1,by decide⟩⟩,⟨(),"line",⟨0,3,by decide⟩⟩]
  limit := 1
  frequency := 4

def tutorial : Scenario Unit String :=
  { lobby with
    frequency := 1
    minimum := fun v => if v.task == "notice" then 1 else 0 }

def choose (scenes : List (Scenario Unit String)) :=
  bestAcross scenes ["line","notice"] fun favored clip => if clip == favored then 1 else 0

#guard choose [lobby] == some ("line",4)
#guard choose [lobby,tutorial] == some ("notice",15)
#guard choose [lobby,{tutorial with minimum := fun _ => 1}] == none
end AudioExamples.ShareOnePriorityPolicyAcrossScenes
```

Each `Scenario` simulates its own bookings from silence. Use separate limits for different devices or buses. A policy must meet every `minimum`, even in scenes with zero frequency. For passing policies, multiply each scene's `shortfallCost` by its `frequency` and sum the results. By default the minimum is zero, the target is the full booking and both weight and frequency are one.

`bestAcross_spec` proves that the winning policy meets every minimum and minimizes this total among the supplied candidates. Ties favor the first candidate. An empty scene list gives every candidate a score of zero. The result is `none` if no candidate passes, including when the candidate list is empty.

For repeated comparisons, `scene.prepareScore` returns a function from priorities to an optional score. A failed minimum yields `none`. Use `VoicePool.prepareDurations` to reuse the same booking index when comparing actual playback times across pools.

## Carry playback across scene transitions
%%%
tag := "audio-carry-playback-across-scene-transitions"
%%%

A music cue starts at tick 1 in a three-tick intro. A line of dialogue starts when the next scene opens at tick 3. The music can continue until tick 9. With one voice, equal priorities leave the music playing and reject the line. A policy that favors speech plays the full line and cuts the music after two ticks.

Import `Gamelib.Time.Segments`, `Gamelib.Time.VoicePlan`.

```lean
namespace AudioExamples.CarryPlaybackAcrossSceneTransitions
open Gamelib Gamelib.Booking Gamelib.VoicePool

def introScene : Segment Unit String where
  duration := 3
  bookings := [⟨(),"music",⟨1,9,by decide⟩⟩]
  carry := fun b => b.task == "music"

def conversation : Segment Unit String where
  duration := 2
  bookings := [⟨(),"speech",⟨0,2,by decide⟩⟩]

def rank (favorSpeech : Bool) (clip : String) :=
  if favorSpeech && clip == "speech" then 1 else 0

private def checkResult1 : Bool :=
  match Segment.compile [introScene,conversation] with
    | .error _ => false
    | .ok bs =>
      let run : Scenario Unit String := {
        bus := (), bookings := bs, limit := 1
        minimum := fun v => if v.task == "speech" then 2 else 0 }
      bestAcross [run] [false,true] rank == some (true,6)
#guard checkResult1
end AudioExamples.CarryPlaybackAcrossSceneTransitions
```

`Booking.Segment.compile` adds each segment's duration to the next start time. A booking ends at the segment boundary if it would overrun and `carry` is false. A carried booking keeps its original duration even past the final segment. It still competes for a voice and can be interrupted. Use one pool limit and priority policy for the entire run on each bus.

A booking must start before the end of its own segment. A start at the boundary belongs at tick zero of the next segment. The first invalid start returns a `StartError` with zero-based segment and local booking indices, local start and duration. The optional offsets for time and segment numbering both default to zero.

`compile_iff` characterizes successful compilation. `compile_length` and `compile_at` prove that every booking keeps its position in concatenated input order, including bookings on other buses. `place_active` relates global playback windows to local ticks and the exit rule.

# Require playback above a gain threshold
%%%
tag := "audio-require-playback-above-a-gain-threshold"
%%%

The intro starts at tick 1 and takes four ticks to reach full gain. At tick 3 its gain reaches one half. A higher-priority cue starts at tick 4. With one voice the intro gets just one tick at or above half gain. Two voices let it play all five qualifying ticks.

Import `Gamelib.Time.Fade.Voices`, `Gamelib.Time.Voices.Planning`.

```lean
namespace AudioExamples.RequirePlaybackAboveAGainThreshold
open Gamelib

def tracks : List (Booking Unit Nat) := [
  ⟨(),0,⟨1,8,by decide⟩⟩,⟨(),1,⟨4,10,by decide⟩⟩]
def fade (v : VoicePool.Voice Nat) : Fade := if v.task == 0 then ⟨4,2⟩ else {}
def threshold (_ : VoicePool.Voice Nat) : Rat := 1/2
def requirement (n : Nat) :=
  VoicePool.gainMinimum fade threshold (fun v => if v.task == 0 then n else 0)

#guard ((VoicePool.mk 1 id).gainDurations () tracks fade threshold).map Prod.snd == [1,6]
private def checkResult1 : Bool :=
  match VoicePool.minimumFor () tracks (requirement 2) id with
    | .ok 2 => true
    | _ => false
#guard checkResult1
private def checkResult2 : Bool :=
  match VoicePool.minimumFor () tracks (requirement 6) id with
    | .error v => v.index == 0
    | _ => false
#guard checkResult2
end AudioExamples.RequirePlaybackAboveAGainThreshold
```

`gainDurations` counts consecutive qualifying ticks for each occurrence in booking order. It uses the scheduled ramps even if playback ends early. `gainDurations_iff` identifies the exact ticks when the voice is playing and its gain reaches the threshold. A threshold of zero includes silent ticks. A threshold above one yields zero ticks.

Use `gainMinimum` with `minimumFor` or `Scenario.minimum`. The conversion includes time spent below the threshold during the rise. If the requested count exceeds what the full window can provide, `Fade.requiredTicks` returns one tick more than the booking length. Then the check fails for any pool size. `meets_gainMinimum_iff` proves the conversion for all bookings on the bus.

For a single sound or effect, `fade.gainTicks window level played` computes the count from the number of ticks played. It rounds the rising threshold up to the first qualifying tick and includes the last qualifying tick on the falling ramp. The calculation uses exact rational arithmetic without sampling each tick.

# Protect dialogue and replace the oldest ambience
%%%
tag := "audio-protect-dialogue-and-replace-the-oldest-ambience"
%%%

Keep two voices on the effects bus. When another sound arrives, replace wind first, then music. Protect every other sound. If both voices are protected, reject the arrival.

Import `Gamelib.Time.VoiceStealing.Playback`.

```lean
namespace AudioExamples.ProtectDialogueAndReplaceTheOldestAmbience
open Gamelib VoicePool

def policy : Stealing String where
  limit := 2
  score _ v := match v.task with
    | "wind" => some 0
    | "music" => some 1
    | _ => none

def sounds : List (Booking String String) :=
  [⟨"fx","wind",⟨0,9,by decide⟩⟩, ⟨"fx","wind",⟨1,9,by decide⟩⟩,
   ⟨"fx","alert",⟨2,6,by decide⟩⟩, ⟨"fx","dialogue",⟨3,8,by decide⟩⟩,
   ⟨"fx","music",⟨4,9,by decide⟩⟩]

def trace := policy.rule.frames (prepare "fx" sounds)
#guard trace.map (fun f => f.lost.map Voice.index) == [[],[],[0],[1],[4]]
#guard (snapshot trace 4).map Voice.task == ["alert","dialogue"]
#guard (snapshot trace 6).map Voice.task == ["dialogue"]
end AudioExamples.ProtectDialogueAndReplaceTheOldestAmbience
```

`score incoming incumbent` returns `none` to protect a voice or `some n` to allow replacement. The lowest score goes first. Ties favor removing the earliest start, then the earliest booking. To require a more important arrival, return `none` whenever the incumbent has equal or higher priority.

At each start tick the policy releases expired voices, then handles arrivals in booking order. A later arrival can displace one from the same tick. The frame lists only the final survivors in start order and records losses in decision order. Interrupted sounds never resume. Use {ref "text-end-captions-when-a-voice-is-replaced"}[the resulting durations to check captions]. For simultaneous selection by fixed priority, use {ref "audio-simulate-voice-stealing-on-an-audio-bus"}[the batch policy].

`Stealing.victim_spec` and `replace_oldest` characterize the removed voice and the order of survivors. `keep_protected` proves that one admission preserves protected voices. `frames_bound` proves that no frame exceeds the limit.

# Limit overlapping footsteps on a shared bus
%%%
tag := "audio-grouped-voices"
%%%

Give the bus four voices and allow one voice per group. Put both feet in the same group. Protect the spoken line and give wind the lowest replacement score.

Import `Gamelib.Time.VoiceStealing.Grouped`.

```lean
namespace AudioExamples.GroupedVoices
open Gamelib VoicePool

def bus : Stealing String where
  limit := 4
  score _ v := match v.task with
    | "line" => none
    | "wind" => some 0
    | _ => some 1

def mix : Grouped String String where
  pool := bus
  group task := if task == "left" || task == "right" then "steps" else task
  limit _ := 1

def clips : List (Booking Unit String) :=
  [⟨(), "line", ⟨0, 8, by decide⟩⟩, ⟨(), "wind", ⟨1, 8, by decide⟩⟩,
   ⟨(), "left", ⟨2, 7, by decide⟩⟩, ⟨(), "right", ⟨3, 7, by decide⟩⟩,
   ⟨(), "line", ⟨4, 6, by decide⟩⟩]

def trace := mix.rule.frames (prepare () clips)
#guard trace.map (fun f => f.lost.map Voice.index) == [[], [], [], [2], [4]]
#guard (snapshot trace 3).length < bus.limit
#guard mix.count (snapshot trace 3) "steps" == 1
#guard (snapshot trace 4).map Voice.task == ["line", "wind", "right"]
#guard (snapshot trace 7).map Voice.task == ["line", "wind"]
#guard (mix.rule.durations () clips).map Prod.snd == [8, 7, 1, 4, 0]
#guard (mix.rule.shortfalls () clips (fun _ => 1)).map (fun row => row.1.index) == [4]

example (tick : Nat) : mix.Valid (snapshot trace tick) :=
  mix.snapshot_valid (prepare () clips) tick

end AudioExamples.GroupedVoices
```

At tick 3 the right footstep cuts off the left footstep after one tick. Wind keeps playing despite its lower score because a full group can replace only one of its own voices. At tick 4 the dialogue group is full and the first line is protected. The second line gets zero ticks even with a free voice on the bus. Only that booking, at index 4, misses the one-tick minimum.

The right footstep plays for four ticks starting at tick 3. At tick 7 only dialogue and wind remain. By {name Gamelib.VoicePool.Admission.duration_iff}`Admission.duration_iff`, a booking plays exactly when `start ≤ tick < start + duration`. {name Gamelib.VoicePool.Grouped.snapshot_valid}`Grouped.snapshot_valid` proves the capacity bounds at any tick, even when no new clip starts.

When the incoming group has room, the {ref "audio-protect-dialogue-and-replace-the-oldest-ambience"}[bus policy] applies. {name Gamelib.VoicePool.Grouped.frames_valid}`Grouped.frames_valid` proves that every frame respects the bus limit and each group limit. {name Gamelib.VoicePool.Admission.follows_frames}`Admission.follows_frames` accounts for playback and losses against the original bookings.

# Size a shared pool with fixed group limits
%%%
tag := "audio-grouped-capacity"
%%%

Protect a spoken line and allow one footstep at a time. The second step starts one tick after the first. Find the smallest shared pool that gives each clip at least one tick, then raise the requirement to two ticks.

Import `Gamelib.Time.VoiceStealing.GroupedLimits`.

```lean
namespace AudioExamples.GroupedCapacity
open Gamelib VoicePool

def mix : Grouped String String where
  pool := ⟨1, fun _ v => if v.task == "line" then none else some 0⟩
  group := id
  limit _ := 1

def clips : List (Booking Unit String) :=
  [⟨(), "line", ⟨0, 5, by decide⟩⟩, ⟨(), "step", ⟨1, 5, by decide⟩⟩,
   ⟨(), "step", ⟨2, 5, by decide⟩⟩]
def audible (rows : List (Voice String × Nat)) := rows.all fun row => row.2 > 0

#guard mix.minimumFor () clips (fun _ => 1) == some 2
#guard mix.leastForDurations () clips audible == some 2
#guard (List.range 4).map (mix.limits () clips audible).passes == [false, false, true, true]
#guard ((mix.withCapacity 1000).rule.durations () clips).map Prod.snd == [5, 1, 3]
#guard (mix.minimumFor () clips (fun _ => 2)).isNone

def twoSteps := { mix with limit := fun g => if g == "step" then 2 else 1 }
#guard twoSteps.minimumFor () clips (fun _ => 2) == some 3
#guard ((twoSteps.withCapacity 3).rule.durations () clips).map Prod.snd == [5, 4, 3]

end AudioExamples.GroupedCapacity
```

Two voices give each clip at least one tick. Even with 1000 voices, the second footstep cuts the first short. By {name Gamelib.VoicePool.Grouped.minimumFor_spec}`Grouped.minimumFor_spec`, `none` rules out every shared capacity for the two-tick requirement with these group limits. Allowing two footsteps raises the number of simultaneous voices to three and lets all three clips play in full.

Use `limits` to inspect individual capacities or `leastForDurations` to find the first passing one. Neither search assumes that a larger pool preserves a passing result. At peak demand and above, {name Gamelib.VoicePool.Grouped.frames_stable}`Grouped.frames_stable` proves that further increases leave playback unchanged.

# Find a warning that disappears with more voices
%%%
tag := "audio-grouped-warning"
%%%

At tick 0, request a spoken hint, a bell and a spoken warning in that order. Allow one voice for speech and one for the bell. The warning can replace the bell but cannot interrupt the hint. Check whether the warning plays through its last tick.

Import `Gamelib.Time.VoiceStealing.GroupedLimits`.

```lean
namespace AudioExamples.GroupedWarning
open Gamelib VoicePool

def mix : Grouped String Bool where
  pool := ⟨1, fun incoming old =>
    if incoming.task == "warning" && old.task == "hint" then none else some 0⟩
  group task := task != "bell"
  limit _ := 1

def clips : List (Booking Unit String) :=
  ["hint", "bell", "warning"].map fun task => ⟨(), task, ⟨0, 3, by decide⟩⟩
def heard (frames : List (Frame String)) := (snapshot frames 2).any (·.index == 2)
def sizes := mix.frameLimits () clips heard

#guard (List.range 4).map sizes.passes == [false, true, false, false]
#guard sizes.minimum == some 1
#guard sizes.safeFrom.isNone
#guard mix.minimumFor () clips (fun v => if v.index == 2 then 3 else 0) == some 1

end AudioExamples.GroupedWarning
```

With one voice, the bell replaces the hint and the warning replaces the bell. With two or more, the hint survives the bell and blocks the warning. Only capacity 1 passes, so `safeFrom` returns `none`.

{name Gamelib.VoicePool.Grouped.frameLimits_passes}`Grouped.frameLimits_passes` relates each verdict to the frame test at that capacity. Here the warning starts at tick 0 and cannot resume after a loss. Hearing booking 2 at tick 2 means it played all three ticks, as required by `minimumFor`.

# Size a pool with protected voices
%%%
tag := "audio-size-a-pool-with-protected-voices"
%%%

Music starts first. An alert can replace it, but the dialogue that follows cannot replace the alert. One voice drops the dialogue at tick 3. Two voices play the alert and dialogue in full. Preserving the music too would require three.

Import `Gamelib.Time.VoiceStealing`.

```lean
namespace AudioExamples.SizeAPoolWithProtectedVoices
open Gamelib VoicePool

def clips : List (Booking Unit String) :=
  [⟨(),"music",⟨0,9,by decide⟩⟩,⟨(),"alert",⟨2,6,by decide⟩⟩,
   ⟨(),"dialogue",⟨3,8,by decide⟩⟩]

def replaceMusic (_ incumbent : Voice String) : Option Nat :=
  if incumbent.task == "music" then some 0 else none

def need (v : Voice String) :=
  if v.task == "music" then 0 else v.slot.stop - v.slot.start

def one : Stealing String := ⟨1,replaceMusic⟩

#guard (one.rule.shortfalls () clips need).map (fun row => (row.1.task,row.2)) ==
  [("dialogue",0)]
#guard (Stealing.minimumFor () clips need replaceMusic).toOption == some 2
#guard required () clips == 3
private def checkResult1 : Bool :=
  match Stealing.minimumFor () clips (fun _ => 5) replaceMusic with
    | .error v => v.index == 1
    | .ok _ => false
#guard checkResult1

-- Preserve an intentional cut in the music at tick 3.
#guard Stealing.leastForDurations () clips replaceMusic
  (fun rows => rows.map Prod.snd == [3,4,5]) == some 2
end AudioExamples.SizeAPoolWithProtectedVoices
```

`Admission.shortfalls` pairs each missed booking with its actual playback length. A zero minimum waives the requirement while the booking still competes for a voice. A protected voice can still fail to start if the pool is full.

`Stealing.minimumFor_spec` proves that the returned capacity is the smallest one that keeps every required tick in the playback snapshots. An error identifies the first booking whose minimum exceeds its duration, in input order on the chosen bus. The check measures time occupying a voice. Use {ref "audio-require-playback-above-a-gain-threshold"}[gain thresholds] for volume requirements.

Use `Stealing.leastForDurations` for a condition that can fail again at higher capacity. Here three voices let the music play past the intended cut. The search reuses the same arrival batches and tests capacities from zero through peak demand. `Stealing.durations_full` proves that larger pools have identical durations, so `none` rules out every capacity.

# Selection and scheduling
%%%
tag := "audio-selection-and-scheduling"
%%%

## Choose effects under a shared budget
%%%
tag := "audio-choose-effects-under-a-shared-budget"
%%%

Use `Capacity.select` when the first effect in priority order must play if it fits. Use `Capacity.allocate` when you want the greatest total value across the effects you play together.

This pool has ten units. Each pair gives the cost and value of one effect. The first effect costs six and scores nine. The other two fit together and score fourteen.

Import `Gamelib.Time.Allocation`.

```lean
namespace AudioExamples.ChooseEffectsUnderASharedBudget
open Gamelib

def effects : List (Nat × Int) := [(6,9),(5,7),(5,7)]
def pool : Capacity (Nat × Int) := ⟨10,Prod.fst⟩

#guard pool.select effects == [(6,9)]
#guard (pool.allocate Prod.snd effects).tasks == [(5,7),(5,7)]

def options := pool.frontier Prod.snd effects
#guard options.map (fun p => (p.used,p.score)) == [(0,0),(5,7),(6,9),(10,14)]
#guard (Capacity.Allocation.atMost options 7).tasks == [(6,9)]
end AudioExamples.ChooseEffectsUnderASharedBudget
```

Each occurrence can play once. The result keeps input order and reports `tasks`, `used` and `score`. Equal scores favor lower cost. If both match, the first differing input goes to the selection that includes it. This can include a free effect worth zero. Values are signed integers and costs are natural numbers.

For several budgets, compute `frontier` once at the largest limit. It lists the cheapest way to reach each improvement in score. Pass that list in order to `Allocation.atMost`. The search merges candidates by cost and discards choices that cannot improve the score. Its work depends on how many cost and score combinations survive each step. Large numbers of distinct tradeoffs can still make the search expensive.

`allocate_optimal` proves the budget, maximum score and minimum cost at that score. `frontier_optimal` gives the same guarantees for every smaller budget. `select_le_allocate` compares the score with any priority ordering. These guarantees cover one decision with additive values. For successive decisions, decide which tasks may stop or resume before building the next candidate list.

## Schedule uninterrupted clips on one channel
%%%
tag := "audio-schedule-uninterrupted-clips-on-one-channel"
%%%

Use `Booking.schedule` when every selected clip must play from its fixed start to its fixed stop. The recap occupies the whole eight-tick window and scores eight. The intro and exit share a boundary at tick four and score nine together.

Import `Gamelib.Time.Playback`.

```lean
namespace AudioExamples.ScheduleUninterruptedClipsOnOneChannel
open Gamelib

abbrev Clip := Booking String (String × Int)
def queue : List Clip := [
  ⟨"voice",("exit",5),⟨4,8,by decide⟩⟩,
  ⟨"voice",("intro",4),⟨0,4,by decide⟩⟩,
  ⟨"voice",("recap",8),⟨0,8,by decide⟩⟩,
  ⟨"music",("theme",20),⟨0,8,by decide⟩⟩
]

def value (clip : Clip) := clip.task.2
def chosen := Booking.schedule value "voice" queue
#guard chosen.entries.map (·.task.1) == ["intro","exit"]
#guard chosen.score == 9

example (t : Nat) : (Capacity.activeAt "voice" chosen.entries t).length ≤ 1 :=
  Booking.schedule_single value "voice" queue t
end AudioExamples.ScheduleUninterruptedClipsOnOneChannel
```

Pass a signed value per booking and the owner of the resource. You can supply bookings in any order. The result lists the selected occurrences in playback order. Use separate calls for independent channels. Each channel allows one active booking at a time.

The scheduler sorts the start and stop events and scans backward. At each start, it compares skipping the clip with taking it plus the best schedule available at its stop. On equal totals it skips the current candidate. For equal starts the scan visits later input entries first. An empty schedule scores zero.

`Booking.schedule_optimal` proves that the result uses available occurrences, respects every selected window and scores at least as much as any compatible subset for the owner. `Booking.schedule_single` bounds the active count at every tick.

When all clips have equal value and the bus has a fixed number of channels, use {ref "modeling-fit-the-most-requests-into-a-fixed-number-of-slots"}[`Window.select`]. Pass `Booking.slot` and filter the input to one bus before selection. Use `Booking.channels` to assign the retained clips to channels.

## Maximize playback value across a fixed channel pool
%%%
tag := "audio-maximize-playback-value-across-a-fixed-channel-pool"
%%%

Use `Booking.scheduleWithin` when each clip has a score and can use any channel on its bus. Each selected clip needs one channel throughout its window.

With two channels, assigning the opening and closing cues to the first channel scores 16. The middle cues overlap, so the second channel can play only one of them for another 4. Planning both channels together scores 24. Put the opening and the second middle cue on one channel, then the first middle cue and the closing on the other.

Import `Gamelib.Time.WeightedAdmission.Planning`.

```lean
namespace AudioExamples.MaximizePlaybackValueAcrossAFixedChannelPool
open Gamelib

abbrev Cue := Booking String (String × Int)
def clips : List Cue := [
  ⟨"fx", ("opening", 8), {start := 0, stop := 2}⟩,
  ⟨"fx", ("middle A", 4), {start := 1, stop := 3}⟩,
  ⟨"fx", ("middle B", 4), {start := 2, stop := 4}⟩,
  ⟨"fx", ("closing", 8), {start := 3, stop := 5}⟩,
  ⟨"fx", ("ambience", 1), {start := 0, stop := 5}⟩
]

def score (b : Cue) := b.task.2
def chosen := Booking.scheduleWithin score 2 "fx" clips
def tracks := Booking.channels "fx" chosen.entries
#guard chosen.score == 24
#guard tracks.length == 2
#guard (Booking.scheduleWithin score 3 "fx" clips).score == 25

example : tracks.length ≤ 2 :=
  (Booking.scheduleWithin_channels score 2 "fx" clips).1

example : (Booking.scheduleWithin score 1 "fx" clips).score =
    (Booking.schedule score "fx" clips).score :=
  Booking.scheduleWithin_one_score score "fx" clips

example : chosen.score ≤ (Booking.scheduleWithin score 3 "fx" clips).score :=
  Booking.scheduleWithin_score_mono score "fx" clips (by decide)
end AudioExamples.MaximizePlaybackValueAcrossAFixedChannelPool
```

The scheduler ignores other buses and clips with nonpositive scores. A zero-channel pool scores zero. Use `Booking.channels` for playback order. The entry order and the choice among tied maxima are unspecified.

`scheduleWithin_optimal` proves the score is maximal over all feasible subsets, including repeated occurrences. `scheduleWithin_channels` proves that the channel assignment uses each selected occurrence once, respects the channel count and plays each row in chronological order.

Adding channels cannot lower the best score. With one channel, `scheduleWithin` and `schedule` agree on the score even when they choose different clips. If every occurrence earns one point, import `Gamelib.Time.WeightedAdmission` for `scheduleWithin_unit_score`. It equates the score to the number of clips that `Window.select` keeps after filtering by bus.

When all positive clips fit, the scheduler keeps them all. Otherwise it starts a new group whenever all earlier clips end at or before the next start. If every clip in a group shares a tick, the scheduler takes the highest scores up to the channel limit.

For other groups, it keeps the best score for each distinct list of active end times. The number of lists can grow exponentially when many overlapping clips have different end times. For one channel, use {ref "audio-schedule-uninterrupted-clips-on-one-channel"}[the single-channel scheduler]. For equal scores, use {ref "modeling-fit-the-most-requests-into-a-fixed-number-of-slots"}[maximum-count selection].

## Play every clip with the fewest channels
%%%
tag := "audio-play-every-clip-with-the-fewest-channels"
%%%

Use `Booking.channels` when each booking needs one interchangeable channel for its whole window. In this queue, the chime overlaps both lines. The two lines can reuse the same channel because one ends when the next begins.

Import `Gamelib.Time.Channels`.

```lean
namespace AudioExamples.PlayEveryClipWithTheFewestChannels
open Gamelib

def queue : List (Booking String String) := [
  ⟨"dialogue","second line",⟨4,6,by decide⟩⟩,
  ⟨"dialogue","chime",⟨1,5,by decide⟩⟩,
  ⟨"dialogue","first line",⟨0,4,by decide⟩⟩,
  ⟨"music","theme",⟨0,8,by decide⟩⟩
]

def tracks := Booking.channels "dialogue" queue
#guard tracks.map (fun row => row.map Booking.task) ==
  [["first line","second line"],["chime"]]
#guard tracks.length == ({limit := 2} : Capacity String).peak "dialogue" queue
end AudioExamples.PlayEveryClipWithTheFewestChannels
```

Each inner list gives one channel in playback order. The algorithm processes bookings by decreasing stop time, visiting equal stops in reverse input order. It uses the first channel with room before its earliest booking and opens a channel only when all existing channels are busy. For an empty pool you get an empty list.

`channels_packing` proves that every occurrence for the owner appears exactly once, including duplicates. `channels_order` proves chronological order. `channels_minimal` rules out a packing with fewer channels. Use `channels_fit_iff` to check an existing channel limit against the unit-cost overload report. Use `channels_le_iff_fits` to express the same limit as `Window.Fits` on the bookings for that owner. For one channel, `fits_one_iff` reduces the condition to pairwise compatibility. These guarantees assume fixed windows, one channel per booking and no restrictions on which channel can play a clip.

# Routing and reassignment
%%%
tag := "audio-routing-and-reassignment"
%%%

## Route clips to eligible channels
%%%
tag := "audio-route-clips-to-eligible-channels"
%%%

Two channels can carry two clips at once. A long clip can use either channel, but it must keep that channel throughout playback. A short clip needs the left channel in the first half and another needs the right channel in the second half. The long clip has nowhere to play.

Import `Gamelib.Time.Routing.Search`.

```lean
namespace AudioExamples.RouteClipsToEligibleChannels
open Gamelib

abbrev Clip := Booking Unit String
def long : Clip := ⟨(), "line", ⟨0,4,by decide⟩⟩
def early : Clip := ⟨(), "early", ⟨0,2,by decide⟩⟩
def late : Clip := ⟨(), "late", ⟨2,4,by decide⟩⟩
def extra : Clip := ⟨(), "extra", ⟨4,5,by decide⟩⟩

def allowed (clip : Clip) :=
  match clip.task with
  | "early" => ["left"]
  | "late" => ["right"]
  | _ => ["left","right"]

#guard (Booking.routeChannels allowed [long,early]).map (·.map Prod.snd) ==
  some ["right","left"]
#guard Booking.channelOptions allowed [long,early] 0 == some ["right"]
#guard Booking.channelOptions allowed [long,early,late] 0 == some []
#guard Booking.channelOptions allowed [long,early] 2 == none
#guard Booking.channelOptionsWith allowed [long,long] [(0,"left")] 1 == some ["right"]
#guard Booking.channelOptionsWith allowed [long,long] [(0,"left"),(1,"left")] 1 == some []
#guard Booking.channelOptionsWith allowed [long,long] [(0,"left")] 2 == none
#guard (Booking.routeOn allowed [long,long] 0 "right").map (·.map Prod.snd) ==
  some ["right","left"]
#guard (Booking.routeChannels allowed [long,early,late]).isNone
def blockedClips :=
  match Booking.routeChannelsOrConflict allowed [extra,long,early,late] with
  | .ok _ => []
  | .error core => core.map Booking.task
#guard blockedClips == ["line","early","late"]

def restricted (clip : Clip) :=
  if clip.task == "extra" then [] else allowed clip

#guard (Booking.channelConflict restricted [extra,long,early,late]).map
  (List.map Booking.task) == some ["line","early","late"]
#guard (Booking.channelConflict restricted [long,early,late,extra]).map
  (List.map Booking.task) == some ["extra"]

private def checkResult1 : Bool :=
  match Booking.routePinned allowed [long,long,extra]
      [(2,"right"),(0,"left"),(1,"left")] with
    | .conflict pins => pins == [(0,"left"),(1,"left")]
    | _ => false
#guard checkResult1
end AudioExamples.RouteClipsToEligibleChannels
```

List eligible channels in preference order. `routeChannels` returns one booking and channel pair per input occurrence in input order. A channel can start another clip at the previous clip's stop. Equal channel IDs refer to the same resource across the entire input. For independent pools, include the pool ID in the channel ID or pass separate queues.

Use `channelOptions` to check which channels a booking can use in a complete routing. The long clip allows either channel on its own. With the early clip present, only the right channel works. A missing index gives `none`. An existing index in an impossible queue gives `some []`. Indices start at zero and distinguish repeated bookings.

Use {name Gamelib.Booking.channelOptionsWith}`Booking.channelOptionsWith` to keep fixed assignments while querying a booking. Pinning the first copy to the left leaves only the right channel for the second. Pinning both to the left gives `some []` for either copy. Querying a third copy gives `none`.

Use `routeOn` to pin one occurrence and get a complete routing. The theorem `channelOptions_routeOn` proves that every listed channel has such a witness and that no other channel works. Options at different indices may require different routings. Use `classifyChannels` for the whole queue. It returns `.impossible`, `.unique pairs` or `.multiple first second` with two distinct routings.

Use `routePinned` to fix several channels at once. It keeps all bookings and isolates conflicting (index, channel) requests. Here the first two clips overlap. Both need the left channel under the requested pins. The third clip can keep its requested channel. `routePinned_sound` proves the guarantees for each result.

`routeChannels_valid` proves eligibility and freedom from overlaps. `routeChannels_none_iff` rules out every assignment when the search returns `none`. Use `routeChannelsOrConflict` to get the same assignment on success or the same failing sublist as `channelConflict` on failure. It tries the full queue once, then reuses the eligible channels when testing smaller queues. Here the extra clip starts after the conflict ends, so the diagnosis omits it. By `channelConflict_minimal`, removing any occurrence from it restores feasibility. Other conflicts may remain in the full queue. The sublist can depend on input order and can be larger than another conflict.

With `restricted`, the extra clip has no eligible channel. Put it first and the three later clips still conflict, so the diagnosis reports those three. Put it last and the diagnosis reports just the extra clip. In general, isolation skips the requests before the last empty row. If the remaining suffix fits, the empty row alone explains the failure. Otherwise the suffix determines the conflict. See `Assignment.conflict_of_empty_row`.

Compiled `routeChannels` tries each clip’s first eligible channel together. With clips in start order, this check compares only overlapping clips. If those first choices conflict, the search tries alternatives in preference order. The same shortcut applies to `channelConflict` and `routeChannelsOrConflict`. Stable routing must preserve channels across gaps, so it uses the full search.

For other choices, use `Assignment.solve compatible rows`. Supply a list of candidates for each row. The predicate receives the earlier choice first for each pair. The search removes incompatible candidates from later rows and backtracks if necessary. Worst-case work grows exponentially. Conflict isolation can repeat the search once per input. For interchangeable channels, use {ref "audio-play-every-clip-with-the-fewest-channels"}[`Booking.channels`].

## Keep channel changes within budget
%%%
tag := "audio-keep-channel-changes-within-budget"
%%%

A four-second line overlaps two consecutive two-second cues. All three prefer the left channel. Moving the line costs five points. Moving both cues costs six. A final cue starts when the line ends and must stay on the left.

Import `Gamelib.Time.Routing.Search`.

```lean
namespace AudioExamples.KeepChannelChangesWithinBudget
open Gamelib

abbrev Clip := Booking Unit String
def clips : List Clip :=
  [⟨(),"line",⟨0,4,by decide⟩⟩, ⟨(),"early",⟨0,2,by decide⟩⟩,
   ⟨(),"late",⟨2,4,by decide⟩⟩, ⟨(),"final",⟨4,5,by decide⟩⟩]
def channels (_ : Clip) := ["left","right"]
def cost (request : Nat × String) := if request.1 == 0 then 5 else 3
def fixed := [(3,"left")]
def prefs := [(0,"left"),(1,"left"),(2,"left")]

private def checkResult1 : Bool :=
  match Booking.routePreferred channels cost clips fixed prefs with
    | .assigned pairs missed total =>
      pairs.map Prod.snd == ["right","left","left","left"] &&
      missed == [(0,"left")] && total == 5
    | _ => false
#guard checkResult1
#guard (Booking.routeWithin channels cost clips fixed prefs 4).isNone
#guard (Booking.routeWithin channels cost clips fixed prefs 5).map Prod.snd == some 5
end AudioExamples.KeepChannelChangesWithinBudget
```

Use zero-based booking indices for both lists. Each missed preference incurs its own cost. A channel outside a booking's eligible list makes a fixed pin impossible. As a preference it always incurs its cost. An out-of-range index in either list gives `.invalidRow` before the feasibility check. For `.impossible`, use `routePinned` with the fixed pins to diagnose the conflict.

`routePreferred_sound` proves that the routing keeps all bookings and fixed pins, reports the exact missed preferences and minimizes their total cost. Use `routeWithin` to start the search with an inclusive budget. It returns `some (pairs, total)` for a minimum-cost routing or `none` for invalid indices, infeasibility or insufficient budget. The theorems `routeWithin_valid` and `routeWithin_iff` cover these guarantees.

See {ref "text-check-captions-against-audible-playback"}[caption timing] to compare subtitles with actual playback after interruptions.
