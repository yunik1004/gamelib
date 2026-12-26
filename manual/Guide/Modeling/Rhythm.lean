import VersoManual
import Gamelib.Interaction.Rhythm.Calibration
import Gamelib.Interaction.Consumption
import Gamelib.Interaction.Rhythm.Cues
import Gamelib.Interaction.Rhythm.Playability
import Gamelib.Interaction.Rhythm.Tempo
import Gamelib.Interaction.LaneChart
import Gamelib.Verification.Balance.Edge
import Gamelib.Verification.Balance.Timed

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Beat charts and tempo changes" =>

# Give each press to one prompt
%%%
tag := "modeling-give-each-press-to-one-prompt"
%%%

Import `Gamelib.Interaction.Consumption`.

```lean
namespace ModelingExamples.GiveEachPressToOnePrompt
open Gamelib

def cue : Prompt Nat := { key := 1, start := 2, target := ⟨4,6,by decide⟩, stop := 8 }
def traceKeys : Timeline Nat (KeyChange Nat) := [⟨4,1,true⟩,⟨5,1,true⟩]
#guard (Prompt.judge [cue,cue] traceKeys 8).results == [(.hit,some 0),(.missed,none)]
end ModelingExamples.GiveEachPressToOnePrompt
```

Pass the full trace and the keys held before it started. Event IDs are zero-based positions in this trace. Presses follow timestamp order with source order breaking ties. A repeated down event needs an intervening release to count again.

Prompts claim presses in list order. Each takes the earliest unused press of its key between start and stop, including both endpoints. An early or late press consumes the attempt. The target includes both endpoints. A prompt without a press stays pending until its stop tick. The result lists unused fresh presses observed by the supplied tick. `Judgments.unique` proves that assigned IDs never repeat.

For long charts, list prompts by increasing start time when that matches the intended priority. `Prompt.judge` can then skip presses that fall before every remaining prompt. It stops searching at the current prompt’s deadline and tracks used IDs across overlapping windows. Out-of-order starts still work. They can require another scan of earlier presses. Keep the original event order to preserve IDs and break ties.

Use `KeyChange.quiet` for a rest. A key held on entry fails the rest even if the first event at the boundary releases it. Check the complete interval before awarding a rest.

# Judge inputs in beats
%%%
tag := "modeling-judge-inputs-in-beats"
%%%

At 137 BPM, beat 4 falls between milliseconds 1751 and 1752. A quarter beat of tolerance on either side accepts milliseconds 1643 through 1861. The observation span runs from beat 3 through beat 5, so a press at 1642 consumes the attempt as an early input.

Import `Gamelib.Interaction.Rhythm.Cues`.

```lean
namespace ModelingExamples.JudgeInputsInBeats
open Gamelib

def song : Tempo := { bpm := 137, ticksPerMinute := 60000 }
def cue := song.prompt? "tap" (Tempo.around 4 1) (Tempo.around 4 (1/4))
def inputs : Timeline Nat (KeyChange String) :=
  [⟨1642,"tap",true⟩,⟨1643,"tap",false⟩,⟨1752,"tap",true⟩]

#guard cue.map (fun p => (p.target.first,p.target.last)) == some (1643,1861)
#guard (Prompt.judge cue.toList inputs 2200).results == [(.early,some 0)]
#guard song.due 137 == 60000
end ModelingExamples.JudgeInputsInBeats
```

`Tempo` uses a constant BPM and zero-based beats. Set `origin` to the signed tick position of beat zero. For a 48 kHz sample clock use 2,880,000 ticks per minute. `Tempo.ofBpm?` rejects nonpositive tempos and zero resolution. `timeAt` returns the exact rational tick position. `due` rounds up once at the requested beat and clips negative results to zero.

`window?` converts a closed beat span to the nonnegative ticks inside it. Use the result with `KeyChange.quiet` for a rest. A span between samples or entirely before tick zero yields `none`. `prompt?` also rejects targets that extend outside the observation span. Check for `none` when loading a chart so an invalid cue cannot silently disappear. `prompt_iff` proves these acceptance conditions and `prompt_spec` relates both tick ranges to the original beat spans.

# Calibrate recorded hits
%%%
tag := "modeling-calibrate-recorded-hits"
%%%

Pair each press with its target before you adjust the timing. Add the same
offset to each recorded tick. The first press needs a correction of −4 through −2
ticks. The second press leaves only −2. The third press requires a positive offset.

Import `Gamelib.Interaction.Rhythm.Calibration`.

```lean
namespace ModelingExamples.Calibration
open Gamelib

def settings : Interval Int := ⟨-5, 5, by decide⟩
def first : TimingSample := ⟨104, ⟨100, 102, by decide⟩⟩
def second : TimingSample := ⟨202, ⟨200, 201, by decide⟩⟩
def third : TimingSample := ⟨299, ⟨300, 302, by decide⟩⟩
#guard TimingSample.offsets? [first, second] settings == some ⟨-2, -2, by decide⟩
#guard TimingSample.offsets? [first, second, third] settings == none

end ModelingExamples.Calibration
```

{name Gamelib.TimingSample.offsets?_iff}`TimingSample.offsets?_iff` proves that the range contains every setting
that fits all pairs and excludes every setting that fails a pair or exceeds the limits.
If the offset changes which press a prompt consumes, check the new recording again.

# Change tempo inside a judgment window
%%%
tag := "modeling-change-tempo-inside-a-judgment-window"
%%%

The song slows from 120 to 60 BPM at beat 4. The quarter beat before the change lasts 125 ms. The quarter beat after it lasts 250 ms. A symmetric tolerance in beats therefore gives an asymmetric window in milliseconds.

Import `Gamelib.Interaction.Rhythm.Cues`.

```lean
namespace ModelingExamples.ChangeTempoInsideAJudgmentWindow
open Gamelib

def intro : Tempo := { bpm := 120, ticksPerMinute := 60000 }
def chart := (intro.toMap.change 4 60).change 6 240
def tap := chart.prompt? "tap" (Tempo.around 4 1) (Tempo.around 4 (1/4))

#guard chart.timeAt 4 == 2000
#guard tap.map (fun p => (p.target.first,p.target.last)) == some (1875,2250)
#guard chart.beatAt 4250 == 7
def changes : Timeline Rat Rat := [⟨6,240⟩,⟨4,135⟩,⟨4,60⟩]
#guard (intro.toMap.schedule changes).toOption.map (·.due 7) == some 4250
private def checkResult1 : Bool :=
  match intro.toMap.schedule [⟨4,0⟩,⟨4,60⟩] with
    | .error bad => bad == [⟨4,0⟩]
    | .ok _ => false
#guard checkResult1
end ModelingExamples.ChangeTempoInsideAJudgmentWindow
```

`TempoMap.change` keeps the exact time of the supplied beat and replaces the tempo from there onward. Apply changes in beat order to keep earlier segments. Fractional beats and BPMs work even when a change falls between ticks. `timeAt` and `beatAtTime` are exact inverses. Use `due` when you need a whole tick for playback. `TempoMap.le_floor_timeAt_iff` relates a tick at or before the rounded-down time of a beat to its position on the beat map.

Pass beat/BPM pairs to `schedule` in any order. The last row at beat 4 sets the tempo to 60 BPM, so the two beats from 4 to 6 take 2000 ticks. The change at beat 6 sets the next beat’s duration to 250 ticks. `schedule_before` preserves the original timing through the first change. `schedule_segment` gives the exact time from a change through the next one, including both endpoints. `schedule_clock` preserves the number of ticks per minute.

`schedule_ok` requires every BPM to be positive. A later valid row at the same beat cannot hide an invalid one. `schedule_error_iff` proves that the error contains all invalid rows in input order, including duplicates.

For long charts, call `schedule` once and reuse its result. Compiled code sorts the changes and builds a balanced tree. Building the tree takes extra work up front. Both `timeAt` and `beatAtTime` follow one branch per level, making `O(log(n + 1))` comparisons for `n` new changes. This bound excludes the cost of rational arithmetic and any lookup in the original map. Applying `change` repeatedly by hand can leave a linear chain of lookups.

# Schedule bars and subdivisions across tempo changes
%%%
tag := "modeling-schedule-bars-and-subdivisions-across-tempo-changes"
%%%

Use `BeatGrid` to start a layer on the next bar or emit a click for each subdivision in an audio buffer. Set `first` and `step` in beats. Here each bar has four beats. The tempo drops to 60 BPM at beat 4 and rises to 240 BPM at beat 6.

Import `Gamelib.Interaction.Rhythm.Tempo`.

```lean
namespace ModelingExamples.ScheduleBarsAndSubdivisionsAcrossTempoChanges
open Gamelib

def intro : Tempo := { bpm := 120, ticksPerMinute := 60000 }
def song := (intro.toMap.change 4 60).change 6 240
def bars : BeatGrid := { step := 4 }
def triplets : BeatGrid := { step := 1/3 }

#guard bars.nextTick song 2000 == 2000
#guard bars.nextTick song 2001 == 4500
#guard bars.waitTicks song 2000 == 0
#guard bars.waitTicks song 2001 == 2499
#guard (triplets.events song 2000 3001).map (fun e => (e.atTime,e.event)) ==
  [(2000,12),(2334,13),(2667,14),(3000,15)]
end ModelingExamples.ScheduleBarsAndSubdivisionsAcrossTempoChanges
```

Index `i` falls on beat `first + i * step`. Indices start at zero and `step` must be positive. Each position uses the tempo map’s exact beat time, rounded up once and clamped to tick zero. `firstIndex` finds the first position due at or after the requested tick. `nextTick_spec` proves that no earlier playback tick meets the request.

`events` includes the start tick and excludes the stop tick. Each event carries its grid index. Positions that round to the same tick keep their index order, including positions clamped to zero. `events_append` proves that splitting a buffer preserves the entire list. Empty and reversed ranges produce no events.

Use `count` to size a buffer or `indices` to get just the indices. Both compute the boundaries directly without scanning earlier beats. Only `indices` and `events` allocate a list of positions.

# Judge presses and rests in one chart
%%%
tag := "modeling-judge-presses-and-rests-in-one-chart"
%%%

A rest checks the key state across its entire span. In this example, releasing the key at tick 900 leaves it up before the rest starts at tick 1000.

Import `Gamelib.Interaction.Rhythm.Cues`.

```lean
namespace ModelingExamples.JudgePressesAndRestsInOneChart
open Gamelib

def music : Tempo := { bpm := 120, ticksPerMinute := 60000 }
def rows : List (BeatCue String) :=
  [.press "tap" (Tempo.around 1 (1/2)) (Tempo.around 1 (1/4)),
   .rest "tap" ⟨2,3,by decide⟩]
def inputs : Timeline Nat (KeyChange String) := [⟨500,"tap",true⟩,⟨900,"tap",false⟩]

private def checkResult1 : Bool :=
  match BeatCue.compile music.toMap rows with
    | .error _ => false
    | .ok cs =>
      (InputCue.judge cs inputs 1499).results == [(.hit,some 0),(.pending,none)] &&
      (InputCue.judge cs inputs 1500).results == [(.hit,some 0),(.hit,none)]
#guard checkResult1
end ModelingExamples.JudgePressesAndRestsInOneChart
```

`BeatCue.compile` returns every invalid row index in input order, starting at zero. A valid chart produces one cue per row. You can also construct `InputCue.press` and `InputCue.rest` directly in ticks.

Pass the full trace, current tick and any initially held keys to `InputCue.judge`. If you already have observed presses, `Prompt.judgePresses` assigns them in the supplied order. Give each press a unique ID and exclude future presses before calling it. A rest fails as soon as the key is held on entry or pressed during the observed part of the rest. It succeeds only after observing the final tick. Rests consume no presses. If two cues overlap, the same press can fail a rest and satisfy a press prompt. `press_ids` proves that adding rests preserves the sequence of assigned press IDs.

# Diagnose invalid beat rows
%%%
tag := "modeling-diagnose-invalid-beat-rows"
%%%

Use `BeatCue.diagnostics` to inspect all problems in one pass. At two ticks per beat, the clock samples beats 0 and 1/2. The target from 1/8 through 3/8 falls between those ticks and extends beyond both ends of the observation span.

Import `Gamelib.Interaction.Rhythm.Cues`.

```lean
namespace ModelingExamples.DiagnoseInvalidBeatRows
open Gamelib

def song : Tempo := { bpm := 60, ticksPerMinute := 120 }
def target := Tempo.around (1/4) (1/8)
def rows : List (BeatCue String) :=
  [.press "tap" (Tempo.around (1/4) 0) target,
   .rest "tap" (Tempo.around (1/2) 0),
   .rest "tap" target]

#guard BeatCue.diagnostics song.toMap rows ==
  [(0,[.hitStartsEarly,.hitEndsLate,.noHitTick]),(2,[.noRestTick])]
end ModelingExamples.DiagnoseInvalidBeatRows
```

Each invalid row appears once with its zero-based index. `BeatCue.issues` checks a single row. For presses, it checks the start and end against the observation span in beats, then checks whether any nonnegative tick falls inside the hit span. For rests, it checks the rest span for a tick. All endpoints are inclusive.

`compile_error_rows` proves that the indices match the compiler’s error list in order. `diagnostics_empty_iff` connects an empty report to successful compilation. `compile_row` proves that each compiled cue retains its source position. These checks concern individual rows. Use the {ref "modeling-find-a-playable-tap-schedule"}[tap planner] to test whether a sequence is playable.

# Find the first unplayable beat row
%%%
tag := "modeling-find-the-first-unplayable-beat-row"
%%%

The clock runs at 480 ticks per minute. At beat 1 the tempo doubles, so beats 1 and 2 land at ticks 4 and 6. A one-tick hold and two ticks of recovery require three ticks between presses on the same key. Moving the second press to beat 5/2 gives the player exactly enough time.

Import `Gamelib.Interaction.Rhythm.Playability`.

```lean
namespace ModelingExamples.FindTheFirstUnplayableBeatRow
open Gamelib

def intro : Tempo := { bpm := 120, ticksPerMinute := 480 }
def song := intro.toMap.change 1 240
def timing (_ : String) : InputCue.Timing := { hold := 1, recovery := 2 }
def tap (beat : Rat) : BeatCue String :=
  .press "tap" (Tempo.around beat 0) (Tempo.around beat 0)

private def checkResult1 : Bool :=
  match BeatCue.planHeld song timing [tap 1,tap 2] with
    | .error (.blocked i) => i == 1
    | _ => false
#guard checkResult1

def rows := [tap 1,tap (5/2)]
private def checkResult2 : Bool :=
  match BeatCue.planHeld song timing rows, BeatCue.compile song rows with
    | .ok taps, .ok cues =>
      taps == [⟨4,"tap"⟩,⟨7,"tap"⟩] &&
        (InputCue.review timing cues (InputCue.heldTrace timing taps)).passed
    | _, _ => false
#guard checkResult2
end ModelingExamples.FindTheFirstUnplayableBeatRow
```

`BeatCue.planHeld` validates the entire chart first. An `invalid` error carries {ref "modeling-diagnose-invalid-beat-rows"}[all row diagnostics], even when an earlier group of valid rows already conflicts. For valid charts, `blocked i` means the first `i` rows are playable and adding row `i` makes the prefix impossible. Indices start at zero and include rests. A later rest can rule out earlier taps, so several edits may resolve the same failure.

The result gives key-down ticks in chart order. `BeatCue.planHeld_spec` proves that replaying the generated trace passes every judgment and timing check with no unused presses. The model starts with all keys up and uses {ref "modeling-plan-hold-and-release-times"}[per-key timing]. It does not model which fingers the player can use.

`BeatCue.planHeld_toOption` proves that discarding diagnostics gives the same taps as compiling the chart and running the tick planner.

For charts already in ticks, use `InputCue.planHeldChecked`. It calls `planHeld` once on success. On failure it uses binary search to find the first infeasible prefix. `HeldFits.sublist` proves that removing rows preserves feasibility, and `planHeldChecked_spec` characterizes every prefix on failure.

# Isolate conflicting beat rows
%%%
tag := "modeling-isolate-conflicting-beat-rows"
%%%

Three presses on key 0 must fit between ticks 4 and 7 inclusive. With three ticks between presses, any two fit at ticks 4 and 7. The third makes the chart unplayable. The press on key 1 is independent.

Import `Gamelib.Interaction.Rhythm.Playability`.

```lean
namespace ModelingExamples.IsolateConflictingBeatRows
open Gamelib

def music : Tempo := { bpm := 120, ticksPerMinute := 480 }
def timing (_ : Nat) : InputCue.Timing := { hold := 1, recovery := 2 }
def target : Interval Rat := ⟨1,7/4,by grind⟩
def tap (k : Nat) : BeatCue Nat := .press k target target
def rows := [tap 0,tap 1,tap 0,tap 0]

#guard (BeatCue.heldConflict music.toMap timing rows).toOption == some (some [0,2,3])
#guard (BeatCue.heldConflict music.toMap timing [tap 0,tap 0]).toOption == some none
end ModelingExamples.IsolateConflictingBeatRows
```

`BeatCue.heldConflict` returns `.error` with {ref "modeling-diagnose-invalid-beat-rows"}[row diagnostics] for invalid input and `.ok none` for a playable chart. Otherwise it returns one conflicting subsequence in chart order. Each index refers to the original chart, so identical rows remain distinguishable. The last index is the {ref "modeling-find-the-first-unplayable-beat-row"}[first blocking row].

`BeatCue.heldConflict_spec` proves the reported rows cannot be played together and every proper subsequence can. Another conflict may contain fewer rows. Removing one row from this group can leave a different conflict in the full chart.

Use `InputCue.heldConflict?` for tick-based charts. The planner first locates the failing prefix, then tries removing each row in that prefix once. Each removal can require another planning call. Use `planHeldChecked` when only the blocking index matters.

# Find every single-row repair
%%%
tag := "modeling-find-every-single-row-repair"
%%%

Use `BeatCue.heldRepairs` to check which single deletions make the entire chart playable. In the example below, deleting either of the first two presses fixes their conflict. A third press at the same beat leaves a conflict after any single deletion.

Import `Gamelib.Interaction.Rhythm.Playability`.

```lean
namespace ModelingExamples.FindEverySingleRowRepair
open Gamelib

def music : Tempo := { bpm := 120, ticksPerMinute := 480 }
def timing (_ : Nat) : InputCue.Timing := { hold := 1, recovery := 2 }
def tap : BeatCue Nat := .press 0 (Tempo.around 1 0) (Tempo.around 1 0)
def repairs := BeatCue.heldRepairs music.toMap timing

#guard (repairs [tap]).toOption == some none
#guard (repairs [tap,tap]).toOption == some (some [0,1])
#guard (repairs [tap,tap,tap]).toOption == some (some [])
end ModelingExamples.FindEverySingleRowRepair
```

Invalid charts return `.error` with {ref "modeling-diagnose-invalid-beat-rows"}[row diagnostics]. For valid charts, `.ok none` means the chart already plays. Otherwise `.ok (some ids)` lists all zero-based row indices whose individual deletion allows a plan, in source order. An empty list means no single deletion works. The caller chooses whether to edit the chart.

Every successful deletion must remove a row from the {ref "modeling-isolate-conflicting-beat-rows"}[reported conflict]. The planner checks the full remaining chart once per candidate in that conflict. Use `InputCue.heldRepairs?` for tick-based charts. Both `heldRepairs_spec` theorems prove that the list contains exactly the successful deletions. For valid charts, `BeatCue.compile_eraseIdx` proves that deleting a row before compilation gives the same result as deleting it afterward.

# Repair a beat chart within budget
%%%
tag := "modeling-repair-a-beat-chart-within-budget"
%%%

A press on key 0 conflicts with two rests. Removing the press costs 3. Removing both rests costs 2. Row 1 is a required press on key 1.

Import `Gamelib.Interaction.Rhythm.Playability`.

```lean
namespace ModelingExamples.RepairABeatChartWithinBudget
open Gamelib

def music : Tempo := { bpm := 120, ticksPerMinute := 480 }
def timing (_ : Nat) : InputCue.Timing := { hold := 1, recovery := 2 }
def target := Tempo.around 1 0
def rows : List (BeatCue Nat) :=
  [.press 0 target target, .press 1 target target, .rest 0 target, .rest 0 target]
def editable (i : Nat) := i != 1
def cost (i : Nat) := if i == 0 then 3 else 1
def repair := BeatCue.repairHeld music.toMap timing editable cost

#guard (repair 1 rows).toOption == some none
#guard (repair 2 rows).toOption == some (some [2,3])
#guard (BeatCue.planHeld music.toMap timing (BeatCue.removeRows rows [2,3])).toOption.isSome
end ModelingExamples.RepairABeatChartWithinBudget
```

Use the original zero-based indices for both functions. Return `false` from `editable` to lock a row. Assign cost 1 to every row to minimize the number of deletions. On ties, the search keeps the earliest row where two choices differ.

`BeatCue.repairHeld` reports {ref "modeling-diagnose-invalid-beat-rows"}[invalid rows] before considering deletions. For valid charts, `.ok none` means no allowed deletion set works within the inclusive budget. An already playable chart returns `.ok (some [])`. Apply the returned indices together with `BeatCue.removeRows` to avoid shifting later indices.

`BeatCue.repairHeld_spec` proves that a successful result respects the locks and budget, admits a tap plan and minimizes total cost. The planner compiles a valid chart once. It first checks whether the original chart plays. If it fails, the planner tests the locked rows alone. A conflict there rules out every allowed repair.

During the search, keeping a row makes it mandatory for that branch. The planner skips the branch if the mandatory rows alone conflict or if its cost cannot beat the best repair so far. The worst case still takes exponentially many checks. Use {ref "modeling-find-every-single-row-repair"}[single-row repairs] when one deletion is the limit.

# Stop scoring after an audio failure
%%%
tag := "modeling-audio-loss"
%%%

The player completes one rest. The audio stops during the next rest.
A silent recording through tick 8 would give the player two hits.

Import `Gamelib.Interaction.Consumption`.

```lean
namespace ModelingExamples.AudioLoss
open Gamelib

def rests : List (InputCue Nat) := [.rest 0 ⟨0,3,by decide⟩,.rest 0 ⟨5,8,by decide⟩]
def partialScore := InputCue.judge rests [] 6
#guard partialScore.results == [(.hit,none),(.pending,none)]
#guard partialScore.missPending.results == [(.hit,none),(.missed,none)]
#guard (InputCue.judge rests [] 8).results == [(.hit,none),(.hit,none)]
end ModelingExamples.AudioLoss
```

Judge the recording through the last audible tick.
Use {name Gamelib.Judgments.missPending}`Judgments.missPending` to close the remaining cues.
The result keeps the original press IDs and the number of hits.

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
