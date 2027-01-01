import VersoManual
import Gamelib.Core.Slider
import Gamelib.Time.Ducking
import Gamelib.Time.Fade.Basic
import Gamelib.Time.Fade.Voices
import Gamelib.Time.GainMix
import Gamelib.Time.GainMix.Balance
import Gamelib.Time.GainMix.Live
import Gamelib.Time.Segments
import Gamelib.Time.SnapshotLog.Basic
import Gamelib.Time.SnapshotLog.Index

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Volume, fades and music" =>
%%%
tag := "audio-music"
%%%

* Fades: {ref "audio-crossfade-two-clips"}[two clips] and {ref "audio-change-volume-during-a-fade"}[a volume change during a fade].
* Mix: {ref "audio-duck-music-during-playback"}[ducking], {ref "audio-keep-dialogue-above-background-music"}[clear dialogue] and {ref "audio-fit-a-mix-to-a-gain-limit"}[a gain limit].

# Find the clip at a playback tick
%%%
tag := "audio-find-clip"
%%%

A playlist contains two copies of a cue. An empty slot separates them.
Use {name Gamelib.segmentAt?}`segmentAt?` to find the slot, the clip and its local tick.
The first argument reads the duration from each clip.

Import `Gamelib.Time.Segments`.

```lean
namespace AudioExamples.FindClip
open Gamelib

def playlist : List (String × Nat) := [("intro",3),("marker",0),("intro",3)]
#guard segmentBoundaries Prod.snd playlist == [0,3,3,6]
#guard segmentAt? Prod.snd playlist 2 == some (0,("intro",3),2)
#guard segmentAt? Prod.snd playlist 3 == some (2,("intro",3),0)
#guard segmentAt? Prod.snd playlist 6 == none

end AudioExamples.FindClip
```

Use {name Gamelib.segmentBoundaries}`segmentBoundaries` for all start ticks and the exclusive end.
The marker and the following clip both start at tick 3.
Slots and ticks start at zero. The marker keeps its slot and consumes no time.
At tick 3, the second copy starts. The playlist ends before tick 6.
This lookup covers consecutive clips. Use {ref "audio-crossfade-two-clips"}[overlapping bookings] for a crossfade.

# Crossfade two clips
%%%
tag := "audio-crossfade-two-clips"
%%%

The outgoing track runs from tick 1 to tick 8. The next track starts at tick 4 and ends at tick 10. The four-tick overlap sets the length of both ramps. To schedule this across a scene boundary at tick 4, mark the outgoing track for carry and start the incoming track at local tick zero.

Import `Gamelib.Time.Fade.Voices`.

```lean
namespace AudioExamples.CrossfadeTwoClips
open Gamelib

def first : Window := ⟨1,8,by decide⟩
def second : Window := ⟨4,10,by decide⟩
def tracks : List (Booking Unit String) := [⟨(),"intro",first⟩,⟨(),"loop",second⟩]

def playback (limit : Nat) :=
  let pool : VoicePool String := ⟨limit,fun t => if t == "loop" then 1 else 0⟩
  pool.playbackIndex () tracks

def levels (idx : VoicePool.PlaybackIndex String) (tick : Nat) : List (String × Rat) :=
  match Fade.crossfade first second with
  | none => []
  | some (outgoing,incoming) =>
    let fade := fun (v : VoicePool.Voice String) =>
      if v.index == 0 then outgoing else incoming
    (idx.gains fade tick).map fun (v,g) => (v.task,g)

def twoVoices := playback 2
#guard levels twoVoices 5 == [("loop",1/4),("intro",3/4)]
#guard levels twoVoices 8 == [("loop",1)]
#guard levels (playback 1) 4 == [("loop",0)]
#guard ((Fade.mk 4 0).above second (1/2)).map (fun w => (w.start,w.stop)) == some (7,10)
end AudioExamples.CrossfadeTwoClips
```

`Fade.crossfade` requires the second window to start during the first window or at its end and finish at or after the first end. Adjacent windows switch immediately. A gap or reversed endpoints yield `none`. During the overlap, `crossfade_gains` gives the exact linear fractions and `crossfade_sum` proves that the scheduled gains sum to one. This describes gain coefficients. Perceived loudness depends on the signals.

Keep the playback index to sample several ticks. `VoicePool.indexTrace_gains` proves that each indexed query returns the same voices and gains in the same order as `VoicePool.gains` on the trace. A voice at zero gain still occupies a channel. With one voice the higher-priority loop interrupts the intro at tick 4 and starts at zero gain. Playback minimums measure time occupying a voice, including silent ticks.

A zero-tick fade completes immediately. A zero-length slide keeps its starting pose. For positive durations, both use the same fraction of elapsed ticks.

Import `Gamelib.Time.Fade.Basic`.

```lean
namespace AudioExamples.FadeProgress
open Gamelib

#guard Fade.progress 3 1 == 1/3
#guard Fade.progress 0 0 == 1
#guard Ramp.fraction 0 0 == 0

example (d n : Nat) (pos : 0 < d) : Fade.progress d n = Ramp.fraction d n :=
  Fade.progress_eq_fraction pos n
end AudioExamples.FadeProgress
```

For an individual sound or visual effect, sample `Fade.gain` with independent `rise` and `fall` durations in ticks. Each duration defaults to zero and is capped at the window length. Overlapping ramps use the smaller value, so a short clip can stay below full gain. Outside the half-open window the gain is zero.

`Fade.above` returns the window where scheduled gain strictly exceeds a cap, or `none` if no tick qualifies. The incoming clip reaches half gain at tick 6 and exceeds it at tick 7. The result stays within the scheduled window even for a negative cap. If playback ends early, restrict the result to the ticks actually played.

# Index a fixed history
%%%
tag := "audio-index-a-fixed-history"
%%%

A log keeps one state per tick, such as the music of each scene. Supply the start tick as a function. This log stores a scene name at each change. The final command at tick 12 replaces the earlier one.

Pass updates to `extend?` in chronological order. A rewind rejects the whole batch. The resulting `entries` list runs from newest to oldest and keeps one state per tick.

Import `Gamelib.Time.SnapshotLog.Basic`.

```lean
namespace AudioExamples.RestoreScenes
open Gamelib

def initial : SnapshotLog (fun row : Nat × String => row.1) := .start (3,"menu")

#guard (initial.extend? [(12,"map"),(12,"port")]).any fun log =>
  log.entries == [(12,"port"),(3,"menu")] &&
  (SnapshotLog.ofEntries? log.entries log.entries_ordered).any fun restored =>
    restored.snapshot? 11 == some (3,"menu")

#guard (initial.extend? [(12,"map"),(8,"menu")]).isNone
end AudioExamples.RestoreScenes
```

`ofEntries?` takes a proof that the ticks strictly decrease. It returns `none` for an empty list. The theorem `ofEntries_entries` proves that restoring a log from its own entries recovers the original log.

The query `idx.before stop` returns states in the same newest-first order and excludes the stop tick.

Import `Gamelib.Time.SnapshotLog.Index`.

```lean
namespace AudioExamples.IndexAFixedHistory
open Gamelib

def scenes : Option (SnapshotLog (fun row : Nat × String => row.1)) := do
  let log : SnapshotLog (fun row : Nat × String => row.1) := .start (3,"menu")
  let log ← log.push? (12,"map")
  log.push? (12,"port")

#guard scenes.any fun log =>
  log.withIndex fun idx =>
    idx.before 12 == [(3,"menu")] &&
    [2,3,11,12,50].map (fun t => (idx.snapshot? t).map Prod.snd) ==
      [none,some "menu",some "menu",some "port",some "port"]
end AudioExamples.IndexAFixedHistory
```

`SnapshotLog.withIndex` builds the index once outside the query loop. Each array entry points to an existing suffix of the history. For *n* snapshots, construction takes linear time and space. With constant-time start lookups, a point query takes constant time at or after the latest snapshot and logarithmic time for earlier ticks. Import `Gamelib.Time.SnapshotLog` for interval events. An interval query visits the intersecting snapshots. It needs a binary search only when the latest snapshot starts at or after the exclusive end. Reading and joining the events adds to this cost. `index_snapshot` and `index_events` prove equality with the direct queries for every tick and range.

# Find the peak combined gain
%%%
tag := "audio-find-the-peak-combined-gain"
%%%

A steady loop plays under a cue that rises for four ticks and falls for six. The cue lasts only eight ticks, so the ramps overlap. The combined gain peaks at tick 5, between the start and end of both clips.

Import `Gamelib.Time.GainMix`.

```lean
namespace AudioExamples.FindThePeakCombinedGain
open Gamelib VoicePool

def clips : List (Booking Unit String) :=
  [⟨(),"loop",⟨0,12,by decide⟩⟩, ⟨(),"cue",⟨2,10,by decide⟩⟩]
def pool : VoicePool String := ⟨2,fun _ => 0⟩
def ds := pool.durations () clips
def curve (v : Voice String) : Fade := if v.task == "cue" then ⟨4,6⟩ else {}
def query : Window := ⟨0,12,by decide⟩

#guard GainMix.peakTick ds curve (fun _ => 1) query == 5
#guard GainMix.peak ds curve (fun _ => 1) query == 7/4
#guard GainMix.peak ds curve (fun _ => 1/2) query == 7/8

def playback := pool.playbackIndex () clips
#guard playback.totalGain curve (fun _ => 1) 5 == 7/4
#guard playback.totalGain curve (fun _ => 1) 10 == 1
#guard playback.totalGain curve (fun _ => 1) 12 == 0
end AudioExamples.FindThePeakCombinedGain
```

Pass the durations from either voice policy. Each occurrence contributes its linear fade gain times its constant volume until playback ends. A cut stops the contribution immediately. Nonpositive volumes contribute zero. This sum measures a gain budget. Actual sample peaks depend on the source waveforms, phase and mixer processing. The calculation omits time-varying ducking.

For repeated point queries, `playback.totalGain` looks up the frame and visits its playing voices. `VoicePool.Follows.totalGain_eq` proves equality with `GainMix.total` on the recorded durations for any trace that accounts for all arrivals and losses.

`GainMix.total_trace` relates the sum to the voices playing at the sampled tick. `peakTick_spec` proves that the selected tick is the earliest maximum in the half-open query window. `peak_le_iff` proves that checking this peak against a limit covers every tick.

The search splits at starts and actual ends. Between those boundaries the sum has nonincreasing increments, so binary search locates the first maximum. Each sample visits the supplied voices. Restrict the input to the buses and occurrences of interest for large schedules.

# Duck music during playback
%%%
tag := "audio-duck-music-during-playback"
%%%

Use one request list per target mix. Give each source a positive reduction in decibels and set attack and release in playback ticks. At each tick, subtract the largest current reduction from the target level in dB. Each request has its own ramp, so overlapping requests never add their depths.

Import `Gamelib.Time.Ducking`.

```lean
namespace AudioExamples.DuckMusicDuringPlayback
open Gamelib

def pool : VoicePool Nat := ⟨1,id⟩
def clips : List (Booking Nat Nat) :=
  [⟨0,1,⟨0,10,by decide⟩⟩,⟨0,2,⟨3,9,by decide⟩⟩]

def requests := pool.ducks 0 clips fun v =>
  if v.task == 1 then some {depth := 4, attack := 9, release := 2} else none

#guard (List.range 6).map (Duck.attenuation requests) == [0,2,4,4,2,0]
#guard Duck.firstGap requests ⟨2,6,by decide⟩ 3 == some 4

def fixed := requests.filterMap Duck.Request.fixedAttack
#guard (List.range 6).map (Duck.attenuation fixed) == [0,4/9,8/9,8/9,4/9,0]
#guard Duck.firstGap fixed ⟨2,6,by decide⟩ 3 == some 2

#guard Duck.firstExcess requests ⟨4,8,by decide⟩ 0 == some 4
#guard Duck.firstExcessWithValue requests ⟨4,8,by decide⟩ 0 == some (4,2)
#guard Duck.firstExcess requests ⟨4,8,by decide⟩ 2 == none
#guard Duck.firstExcess requests ⟨5,8,by decide⟩ 0 == none
end AudioExamples.DuckMusicDuringPlayback
```

The default ramp uses the known playback length. Clip 2 takes the only voice at tick 3. Clip 1 reaches 4 dB on its last audible tick, tick 2, because the attack shortens to fit playback. Release starts at full depth on tick 3 and ends at zero on tick 5. A zero release drops to zero at the cut. Rejected clips and clips whose rule returns `none` produce no request.

Use `fixedAttack` to model interruptions that the mixer cannot predict. The attack still takes 9 ticks to reach 4 dB, so playback ends with only 8/9 dB of attenuation. Release starts from that value. A one-tick clip with a nonzero attack never lowers the mix and produces no request. `Request.fixedAttack_active` proves that during playback the reduction depends only on the original rule and elapsed time. `Request.fixedAttack_stable` guarantees that repeating the conversion preserves the result.

`Duck.firstGap` merges the intervals that meet the threshold without visiting every tick. It returns the first tick below the threshold or `none` if the entire window passes. Nonpositive thresholds always pass. `Duck.firstGap_spec` proves both outcomes.

To check recovery, pass the deadline and the end of the monitoring period as a window to `Duck.firstExcess`. At tick 4 the mix still carries 2 dB of attenuation. A cap of 2 dB passes, but a requirement to restore the original level fails until tick 5. The check includes new triggers anywhere in the window. A negative cap fails at the start even with no requests. `Duck.firstExcess_spec` proves that the result is the earliest violation or that the whole window passes.

# Change volume during a fade
%%%
tag := "audio-change-volume-during-a-fade"
%%%

A clip fades in over eight ticks. The player mutes it at tick 2 and restores the volume at tick 6. The fade continues during mute, so the gain at tick 6 is already `3/4`. The voice loses its channel at tick 10. Raising the volume then cannot bring it back.

Import `Gamelib.Time.GainMix.Live`.

```lean
namespace AudioExamples.ChangeVolumeDuringAFade
open Gamelib VoicePool GainMix

def clip : Voice String := ⟨0,"rain",⟨0,12,by decide⟩⟩
def played := [(clip,10)]
def ramp (_ : Voice String) : Fade := ⟨8,4⟩
def volume (level : Rat) (_ : Voice String) := level
def changes : Timeline Nat Rat := [⟨2,0⟩,⟨6,1⟩,⟨10,2⟩]

#guard liveTotal played ramp volume 1 changes 6 == 3/4
#guard liveTotal played ramp volume 1 changes 10 == 0
#guard livePeak played ramp volume 1 changes clip.slot == (8,1)
#guard liveFirstExcess played ramp volume 1 changes clip.slot (fun _ => 3/4) == some 7
end AudioExamples.ChangeVolumeDuringAFade
```

Pass the original voices and their played durations. The initial setting applies until the first change. Each assignment takes effect at its tick, with the last input winning ties. The setting can be a record of bus levels. The volume function chooses a level for each voice and the cap function chooses the limit for the current setting.

`livePeak_spec` proves the returned pair gives the earliest peak tick and its gain. `liveFirstExcess_spec` covers every tick in the half-open window. Equality with the cap is allowed. The checks divide the query at setting changes while preserving the original fade windows and interruption times. They assume volume changes leave channel allocation unchanged.

For a custom rule, use `Timed.firstFailure?` to take the minimum of the absolute ticks returned by the per-window checks. If each check reports its first failure or returns `none` when the rule holds, `Timed.firstFailure_spec` lifts that guarantee to the full query.

Use `Timed.firstFailureWithin?` when you can prove that every reported tick lies inside its own window. Both compiled searches partition the query and advance a cursor through the assignments. Even a write that repeats the current value starts a new part at an interior tick. The unrestricted search checks every part because a later callback can report an earlier tick. With the range proof, the search stops calling the check after the first hit. `Timed.firstFailureWithin?_eq` proves that both searches return the same result. A range proof alone does not establish that the check finds the first failure within a window.

The gain cap, mix balance and caption frame checks use this search. The gain checks reuse the same voice boundaries across setting changes.

# Require uninterrupted playback across volume changes
%%%
tag := "audio-require-uninterrupted-playback-across-volume-changes"
%%%

A cue plays for ten ticks. The player mutes it at tick 3, restores half volume at tick 7 and raises it to full volume at tick 8. The cue meets a gain threshold of `1/2` for six ticks in total. Neither run lasts four ticks.

Import `Gamelib.Time.GainMix.Live`.

```lean
namespace AudioExamples.RequireUninterruptedPlaybackAcrossVolumeChanges
open Gamelib VoicePool GainMix

def cue : Voice String := ⟨0,"alert",⟨0,12,by decide⟩⟩
def changes : Timeline Nat Rat := [⟨3,0⟩,⟨7,1/2⟩,⟨8,1⟩]
def spans := liveRuns (fun _ => {}) (fun level _ => level)
  1 changes (cue,10) (1/2) cue.slot

#guard spans.map (fun s => (s.start,s.stop)) == [(0,3),(7,10)]
#guard Window.totalTicks spans == 6
#guard Window.continuous spans 3
#guard !Window.continuous spans 4
#guard Window.meetsDuration spans 6 3
#guard !Window.meetsDuration spans 6 4
#guard !Window.meetsDuration spans 7 3
end AudioExamples.RequireUninterruptedPlaybackAcrossVolumeChanges
```

`liveRuns` clips each qualifying interval to the query window and the actual playback duration. It merges adjacent intervals, so raising the volume at tick 8 preserves the second run. A positive threshold excludes silence. A zero threshold includes muted ticks while the voice is playing. The check measures the individual voice's linear gain. It does not model masking by other sounds.

`liveTicks_eq` proves that summing the run lengths gives the same count as checking each tick. `liveContinuous_iff` characterizes the existence of a qualifying stretch of the requested length. Use `Window.meetsDuration spans total uninterrupted` to require both limits. Each zero limit passes independently. For raw windows from other sources, call `Window.runs` first to merge overlaps and touching intervals.

# Keep dialogue above background music
%%%
tag := "audio-keep-dialogue-above-background-music"
%%%

Require the dialogue gain to be at least twice the combined background gain. Music rises from zero to full gain in six ticks, then fades out. At tick 3 the music reaches `1/2`, which still passes. At tick 4 it reaches `2/3`. The dialogue gain is 1, leaving a deficit of `1/3`.

Import `Gamelib.Time.GainMix.Balance`.

```lean
namespace AudioExamples.KeepDialogueAboveBackgroundMusic
open Gamelib VoicePool GainMix

def scene : Window := ⟨0,12,by decide⟩
def speech : Voice String := ⟨0,"speech",scene⟩
def music : Voice String := ⟨1,"music",scene⟩
def fade (v : Voice String) : Fade := if v.task == "music" then ⟨6,6⟩ else {}
def levels (s : Rat) (v : Voice String) := if v.task == "music" then s else 1
def rule (_ : Rat) : Balance := {ratio := 2}
def check := firstDeficit fade [(speech,12)] [(music,12)] levels

#guard check 1 [] rule scene == some 4
#guard deficit fade [(speech,12)] [(music,12)] levels rule 1 4 == 1/3
#guard check 1 [⟨4,1/2⟩,⟨9,1⟩] rule scene == none
end AudioExamples.KeepDialogueAboveBackgroundMusic
```

The required foreground gain is `floor + ratio * background`. Use a positive floor to require a minimum even during silence. Supply separate lists of foreground and background voices paired with their actual played durations. Each entry contributes once, including duplicates. Both the rule and the levels can depend on the current setting.

`firstDeficit_spec` covers every tick of the half-open query, including gaps after an interruption. Restrict the query to the time when the dialogue must be present. The check compares linear gains. It cannot predict speech intelligibility or perceptual masking.

`Fade.knots` locates changes in ramp slope, including where overlapping ramps switch. `Fade.gain_linear` proves equal increments between those cuts inside an active slot. The search also splits at starts, stops and setting changes. For custom gain curves, `firstAbove_spec` requires a proof of discrete concavity between the supplied cuts.

# Find the loudest safe background mix
%%%
tag := "audio-find-the-loudest-safe-background-mix"
%%%

The dialogue gain is 1. Reserve a floor of `1/3` and require twice the background gain on top of that. Music peaks at 1, so a background multiplier of `1/3` uses the full allowance.

Import `Gamelib.Time.GainMix.Balance`.

```lean
namespace AudioExamples.FindTheLoudestSafeBackgroundMix
open Gamelib VoicePool GainMix

def scene : Window := ⟨0,12,by decide⟩
def speech : Voice String := ⟨0,"speech",scene⟩
def music : Voice String := ⟨1,"music",scene⟩
def fade (v : Voice String) : Fade := if v.task == "music" then ⟨6,6⟩ else {}
def levels (_ : Unit) (_ : Voice String) : Rat := 1
def rule (_ : Unit) : Balance := {floor := 1/3, ratio := 2}
def fit (played : Nat) :=
  backgroundRange fade [(speech,played)] [(music,12)] levels () [] rule scene

#guard (fit 12).toOption.map (fun r => (r.first,r.last)) == some (0,1/3)
private def checkResult1 : Bool :=
  match fit 5 with
    | .error (_,tick) => 5 ≤ tick && tick < 12
    | .ok _ => false
#guard checkResult1
end AudioExamples.FindTheLoudestSafeBackgroundMix
```

Use `range.last` for the loudest safe background setting. The same multiplier applies to every background voice after each volume assignment. Foreground levels and channel allocation stay fixed. When the speech ends at tick 5, even muting the music leaves the foreground below its floor.

`backgroundRange_spec` covers all rational multipliers from 0 to 1, including both endpoints. An error gives two ticks whose requirements cannot both hold. They can coincide. Use `firstDeficit` to find the earliest failure for a specific mix.

`balanceLimits` checks the first and last tick of each interval with constant gain slopes. Each tick contributes a linear inequality. `LinearLimit.solve` also works on other design parameters. Supply a closed interval and rows of the form `⟨id, coefficient, cap⟩` to require `coefficient * x ≤ cap`. The result gives the full feasible interval or a conflicting pair of rows.

# Map a safe range to slider positions
%%%
tag := "audio-map-a-safe-range-to-slider-positions"
%%%

A menu divides full volume into nine equal steps. A background limit of `1/2` allows positions 0 through 4. The loudest allowed position gives `4/9`. Rounding up to 5 would exceed the limit.

Import `Gamelib.Time.GainMix.Balance`.

```lean
namespace AudioExamples.MapASafeRangeToSliderPositions
open Gamelib VoicePool GainMix

def window : Window := ⟨0,10,by decide⟩
def speech : Voice String := ⟨0,"speech",window⟩
def music : Voice String := ⟨1,"music",window⟩
def menu := backgroundSlider (fun _ => {}) [(speech,10)] [(music,10)]
  (fun _ _ => 1) () [] (fun _ => {ratio := 2}) window 9

#guard menu == .positions 0 4
#guard (Slider.unit 9).value 4 == 4/9
end AudioExamples.MapASafeRangeToSliderPositions
```

`backgroundSlider_spec` distinguishes three outcomes.

:::table +header
*
  * Result
  * Meaning
*
  * `.positions lo hi`
  * Every menu index from lo through hi passes. All other indices are excluded.
*
  * `.between low high`
  * The rational interval is feasible, but the menu offers no value inside it.
*
  * `.conflict a b`
  * No multiplier from 0 to 1 meets both ticks' requirements, regardless of slider resolution.
:::

`Slider.unit n` offers positions 0 through n. With zero steps, the only position is mute. `Slider.value` clamps inputs above the last position. `positions` returns only actual menu indices.

If the scale has changed since the last save, {ref "controls-restore-a-setting-after-changing-slider-steps"}[restore the saved value]. For a custom scale, supply the origin, positive increment and step count. This speed control runs from `1/2` to `3/2` in increments of `1/8`. Preserve the player's saved position if possible. Otherwise move the fewest steps to reach an allowed speed.

Import `Gamelib.Core.Slider`.

```lean
namespace AudioExamples.MapASafeRangeToSliderPositions2
open Gamelib

def speed : Slider := ⟨1/2,1/8,8,by decide +kernel⟩
def allowed : Interval Rat := ⟨2/3,4/3,by decide +kernel⟩
def exact : Interval Rat := ⟨2/3,2/3,by decide +kernel⟩

#guard (speed.positions allowed).map (fun r => (r.first,r.last)) == some (2,6)
#guard speed.closest allowed 7 == some 6
#guard speed.value 6 == 5/4
#guard speed.closest allowed 4 == some 4
#guard speed.closest exact 4 == none
end AudioExamples.MapASafeRangeToSliderPositions2
```

`positions_spec` proves the range includes exactly the allowed positions. `closest_spec` proves that every other permitted position requires more movement. Both operations use rational bounds and integer rounding, so the menu size does not determine the number of positions examined.

# Fit a mix to a gain limit
%%%
tag := "audio-fit-a-mix-to-a-gain-limit"
%%%

The design allows a combined linear gain of 5/4. At tick 3 the mix equals the limit. It first exceeds the limit at tick 4 and peaks at tick 5. Reduce both volumes by the same factor to keep their ratio.

Import `Gamelib.Time.GainMix`.

```lean
namespace AudioExamples.FitAMixToAGainLimit
open Gamelib VoicePool

def clips : List (Booking Unit String) :=
  [⟨(),"loop",⟨0,12,by decide⟩⟩, ⟨(),"cue",⟨2,10,by decide⟩⟩]
def ds := (VoicePool.mk 2 (fun _ => 0)).durations () clips
def fade (v : Voice String) : Fade := if v.task == "cue" then ⟨4,6⟩ else {}
def volume (_ : Voice String) : Rat := 1
def query : Window := ⟨0,12,by decide⟩

#guard GainMix.firstExcess ds fade volume query (5/4) == some 4
#guard GainMix.firstExcessWithValue ds fade volume query (5/4) == some (4,3/2)
#guard GainMix.peakTick ds fade volume query == 5
def factor := GainMix.fit ds fade volume query (5/4)
#guard factor == some (5/7)
#guard factor.map (fun k => GainMix.peak ds fade (fun v => volume v * k) query) == some (5/4)
end AudioExamples.FitAMixToAGainLimit
```

`fit` returns the largest multiplier from zero through one that meets the budget at every tick in the window. A silent mix keeps its original settings even with a zero budget. A negative limit returns `none`. `GainMix.fit_spec` proves that any larger multiplier up to one would exceed the limit at the original peak tick.

`firstExcess` searches progressively longer prefixes for the first strict violation. The gain itself can rise and fall repeatedly. Once a prefix contains a violation, all longer prefixes contain one too. `GainMix.firstExcess_spec` proves that all earlier ticks pass, or that the whole window passes when the result is `none`.

# Keep dialogue fixed while reducing music
%%%
tag := "audio-keep-dialogue-fixed-while-reducing-music"
%%%

A loud opening plays alone. Later, dialogue and music overlap. Keep dialogue at its original volume and adjust both music cues with a ten-step slider. The opening peaks at tick 0. Once the music is quieter, the overlap at tick 6 sets the limit.

Import `Gamelib.Time.GainMix`.

```lean
namespace AudioExamples.KeepDialogueFixedWhileReducingMusic
open Gamelib VoicePool

def clips : List (Booking Unit String) :=
  [⟨(),"opening",⟨0,4,by decide⟩⟩, ⟨(),"line",⟨6,10,by decide⟩⟩,
   ⟨(),"music",⟨6,9,by decide⟩⟩]
def ds := (VoicePool.mk 2 (fun _ => 0)).durations () clips
def flat (_ : Voice String) : Fade := {}
def volume (v : Voice String) : Rat :=
  match v.task with
  | "opening" => 2
  | "line" => 1
  | _ => 1/2
def fixed (v : Voice String) := v.task == "line"
def query : Window := ⟨0,12,by decide⟩

#guard GainMix.peakTick ds flat volume query == 0
private def checkResult1 : Bool :=
  GainMix.fitSlider ds flat volume fixed 10 query (6/5) matches .ok 4
#guard checkResult1
def adjusted := GainMix.sliderVolume volume fixed 10 4
#guard GainMix.peakTick ds flat adjusted query == 6
#guard GainMix.peak ds flat adjusted query == 6/5
private def checkResult2 : Bool :=
  GainMix.fitSlider ds flat volume fixed 10 query (9/10) matches .error 6
#guard checkResult2
end AudioExamples.KeepDialogueFixedWhileReducingMusic
```

Settings run from zero through the supplied step count. At setting 4, the opening contributes 4/5. The later overlap contributes 1 from dialogue and 1/5 from music. A budget of 9/10 is impossible because the dialogue alone reaches 1.

`fitSlider` searches the settings by binary search and recomputes the peak for each candidate. `fitSlider_spec` proves that every setting up to the returned value fits and every higher setting in range fails. An error gives a tick where every setting exceeds the budget. Zero steps leaves only the mute setting for adjustable voices. Playback decisions remain fixed, so muted sounds still occupy their channels.

# Find the range that preserves required sounds
%%%
tag := "audio-find-the-range-that-preserves-required-sounds"
%%%

A warning must reach a gain of 3/20 for three ticks while dialogue plays at gain 1. The mix must stay at or below 6/5. Settings 3 and 4 work. Raising the warning threshold to 1/4 would require setting 5, which breaks the budget at tick 6.

Import `Gamelib.Time.GainMix`.

```lean
namespace AudioExamples.FindTheRangeThatPreservesRequiredSounds
open Gamelib VoicePool

def clips : List (Booking Unit String) :=
  [⟨(),"line",⟨6,10,by decide⟩⟩, ⟨(),"warning",⟨6,9,by decide⟩⟩]
def ds := (VoicePool.mk 2 (fun _ => 0)).durations () clips
def fixed (v : Voice String) := v.task == "line"
def volume (v : Voice String) : Rat := if fixed v then 1 else 1/2
def need (v : Voice String) := if fixed v then 0 else 3
def settings (threshold limit : Rat) :=
  GainMix.sliderRange ds (fun _ => {}) volume fixed 10 (fun _ => threshold)
    need ⟨6,10,by decide⟩ limit

#guard settings (3/20) (6/5) == .range 3 4
#guard settings (1/4) (6/5) == .tooQuiet 4 1 (some 6)
#guard settings 1 2 == .tooQuiet 10 1 none
#guard settings 0 (9/10) == .overBudget 6
end AudioExamples.FindTheRangeThatPreservesRequiredSounds
```

`sliderRange` checks the budget inside the query window. It counts qualifying ticks across each entire played occurrence, including ticks outside that window. Supply a duration entry for every required booking, even when it played for zero ticks. A zero requirement skips the duration check for that booking. A zero threshold counts silent playback.

`sliderRange_spec` proves both endpoints are inclusive and every valid setting lies between them. In `.tooQuiet high index next`, booking `index` misses its duration at every budget-safe setting. The optional tick shows where the next step exceeds the budget. It is absent when even full volume falls short. An `.overBudget` tick exceeds the limit at every setting.
