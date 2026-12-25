import VersoManual
import Gamelib.Space.ShakeReview.Settings
import Gamelib.Time.Capacity.Overload
import Gamelib.Time.Capacity.Peak
import Gamelib.Time.Order
import Gamelib.Time.Order.Index
import Gamelib.Time.Runs.Basic
import Gamelib.Time.Runs.Bookings
import Gamelib.Time.Runs.Difference
import Gamelib.Time.Runs.Duration
import Gamelib.Time.Runs.Gaps
import Gamelib.Time.Runs.Index
import Gamelib.Time.Runs.Merge
import Gamelib.Time.Settings.Basic
import Gamelib.Time.Settings.Bookings
import Gamelib.Time.Settings.Compact
import Gamelib.Time.Settings.Cursor
import Gamelib.Time.Settings.Index
import Gamelib.Time.Settings.Replay
import Gamelib.Time.Settings.Sampling
import Gamelib.Time.Settings.Windows

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Settings and display schedules" =>

# Change settings during a camera move
%%%
tag := "modeling-change-settings-during-a-camera-move"
%%%

At tick 5 the player turns shake off. The next hold begins at tick 6 while shake is hidden. Turning it back on at tick 8 reveals the second hold for its two remaining ticks.

Import `Gamelib.Space.ShakeReview.Settings`.

```lean
namespace ModelingExamples.ChangeSettingsDuringACameraMove
open Gamelib Gamelib.CameraRig Gamelib.CameraShake

def plan := play 0 4 [(2,(0,2)),(4,(1,0))]
def changes : Timeline Nat Bool := [⟨5,false⟩,⟨8,true⟩]
def visible := withSettings plan true changes

#guard offset 0 visible 4 == (0,2)
#guard offset 0 visible 5 == (0,0)
#guard offset 0 visible 8 == (1,0)
#guard offset 0 visible 10 == (0,0)
#guard firstExcess? 0 visible 1 == some 4

def rig : CameraRig := ⟨⟨0,0,20,15⟩,(10,5)⟩
def runner : Target Nat := ⟨1,⟨8,5,1,1⟩,rig.screen⟩
def safeAt (y : Nat) :=
  checkAllSettings 0 plan ⟨4,10,by decide⟩ ⟨{value := 1},(3,4)⟩ ⟨{value := 1},(5,4)⟩
    rig [runner] [⟨5,y,1,1⟩] {pan := some 2}

#guard safeAt 4
#guard !safeAt 3
end ModelingExamples.ChangeSettingsDuringACameraMove
```

Pass `visible` to `review` to check this schedule. To cover all schedules, call {name}`Gamelib.CameraShake.checkAllSettings`. At tick 4, shake moves the runner down two pixels onto the panel at row 3. Moving the panel to row 4 keeps the runner clear.

The checker tests two constant settings, off and on. By {name}`Gamelib.CameraShake.checkAllSettings_iff`, both checks pass exactly when `review` passes for either initial setting and every finite sequence of changes. Switching takes effect immediately, including at the final tick. Hiding shake leaves its clock running.

`Timed.valueAt` uses the initial setting until the first assignment. Assignments apply on their tick, even at tick zero. The last input at a tied tick wins. `Booking.selectBy` accepts any setting type and a predicate on the setting, owner and task. It splits bookings at changes. `activeAt_selectBy` guarantees the same active tasks in the same order as filtering at each tick, including duplicate tasks. Use this for sustained effects. A system that treats each booking start as a trigger would retrigger on split boundaries.

Compiled `Booking.selectBy` builds an index, seeks to each booking's start and scans changes up to its end. Equal-time assignments produce one cut. An assignment that repeats the current value still splits a hold.

When several effects share the same setting, prepare the history once. Here a reduced-motion setting replaces a moving highlight with a stationary outline. The two effects use the same timing but opposite predicates.

Import `Gamelib.Time.Settings.Bookings`.

```lean
namespace ModelingExamples.SharedMotionSetting
open Gamelib

def reduced := Timed.prepare false [⟨5,true⟩,⟨8,false⟩]
def effect (name : String) : List (Booking Unit String) :=
  [⟨(),name,Window.mk 4 10⟩]

def moving := reduced.selectBy (fun on _ _ => !on) (effect "highlight")
def still := reduced.selectBy (fun on _ _ => on) (effect "outline")

#guard moving.map (fun b => (b.slot.start,b.slot.stop)) == [(4,5),(8,10)]
#guard still.map (fun b => (b.slot.start,b.slot.stop)) == [(5,8)]
end ModelingExamples.SharedMotionSetting
```

`Timed.SettingIndex.selectBy_prepare` proves that reusing the index returns the same fragments as `Booking.selectBy`. By `Timed.SettingIndex.selectBy_append`, you can process batches separately and concatenate their results in input order.

# Seek through setting changes
%%%
tag := "modeling-seek-through-setting-changes"
%%%

For one lookup, `Timed.latest?` returns the assignment in effect, including its tick. At tick 2 no write has taken effect. At tick 4 the player has set the volume to its initial value of 5. Both reads return 5 with `Timed.valueAt`, but only the second has a timestamp.

Import `Gamelib.Time.Settings.Basic`.

```lean
namespace ModelingExamples.LatestSetting
open Gamelib

def changes : Timeline Nat Nat := [⟨9,4⟩,⟨3,2⟩,⟨3,5⟩]
#guard Timed.latest? changes 2 == none
#guard Timed.latest? changes 4 == some ⟨3,5⟩
#guard Timed.valueAt 5 changes 2 == Timed.valueAt 5 changes 4

example (t : Nat) : Timed.valueAt 5 changes t =
    ((Timed.latest? changes t).map Timed.event).getD 5 :=
  Timed.valueAt_eq_latest 5 changes t
end ModelingExamples.LatestSetting
```

`Timed.latest_eq_some_iff` identifies the last input at the greatest timestamp through the query tick. Compiled code scans the input once for either lookup.

To deliver the commands at tick zero, start with all writes pending. The volume starts at 5. Two commands at tick zero set it to 2 and then mute it. A lookup at zero would give the final value without delivering those commands.

Import `Gamelib.Time.Settings.Cursor`.

```lean
namespace ModelingExamples.PlayFromZero
open Gamelib

def writes : Timeline Nat Nat := [⟨3,4⟩,⟨0,2⟩,⟨0,0⟩]
def start := Timed.Cursor.start 5 writes
def first := start.advance 0
def nextBatch := first.2.advance 3

#guard start.value == 5
#guard first.1 == [⟨0,2⟩,⟨0,0⟩]
#guard first.2.value == 0
#guard first.2.advance 0 == ([],first.2)
#guard nextBatch.2.advance 1 == ([],nextBatch.2)
#guard start.advance 3 == (first.1 ++ nextBatch.1,nextBatch.2)
end ModelingExamples.PlayFromZero
```

Pass the returned cursor to the next call. The theorem `Timed.Cursor.advance_append` proves that two calls deliver the same writes and final value as one call through the later tick. For records with their own timestamp function, use `TimeOrder.Cursor.start tick records` from `Gamelib.Time.Order.Delivery`. Both cursors sort once and need no search index.

Use `cursor.through t` when you only need the resulting cursor. It skips the delivered batch and keeps the last value and pending writes. Like `advance`, it cannot rewind.

For a list of preview frames, `Timed.sampleValues` returns one value per requested tick. The two writes at tick 3 leave the gain at zero. Both requests for that tick return zero.

Import `Gamelib.Time.Settings.Sampling`.

```lean
namespace ModelingExamples.SampleValues
open Gamelib

def gain : Timeline Nat Nat := [⟨7,1⟩,⟨3,2⟩,⟨3,0⟩]
#guard Timed.sampleValues 5 gain [2,3,3,7] == [5,0,0,1]
#guard Timed.sampleValues 5 gain [7,2,3] == [1,5,0]
end ModelingExamples.SampleValues
```

The compiled function walks the changes once in time order when the requested ticks never decrease. If a request goes backward, it builds one index for the batch and reads the ticks in the requested order.

When a replay jumps backward or a preview starts halfway through a level, use `Timed.prepare` once. Each lookup returns the current value and the remaining assignments in chronological order.

Import `Gamelib.Time.Settings.Index`.

```lean
namespace ModelingExamples.SeekThroughSettingChanges
open Gamelib

def volume := Timed.prepare 5 [⟨9,4⟩,⟨3,2⟩,⟨3,0⟩,⟨7,1⟩]
#guard (volume.lookup 8).value == 1
#guard (volume.lookup 3).value == 0
#guard (volume.lookup 3).remaining == [⟨7,1⟩,⟨9,4⟩]
#guard (volume.lookup 2).value == 5
#guard (volume.lookup 2).advance 3 == ([⟨3,2⟩,⟨3,0⟩],volume.lookup 3)
#guard (volume.lookup 3).advance 3 == ([],volume.lookup 3)
end ModelingExamples.SeekThroughSettingChanges
```

`Timed.prepare_eq` proves that the value agrees with `Timed.valueAt` and that all remaining assignments occur strictly after the query tick. When playback advances from tick 2 to tick 3, `advance` returns both writes at tick 3. The second write sets the volume to zero. Calling `advance` again at tick 3 returns an empty batch. An earlier tick also leaves the cursor in place. Use `lookup` to rewind.

The index shares tails of the sorted list. Building it takes O(n log n) time for n changes. Each lookup takes O(log n) time before processing the returned events.

For records with their own timestamps, pass the timestamp function to `TimeOrder.prepare`. Here the mixer receives two commands at tick 3. A lookup through that tick returns the last command. A range starting at tick 3 includes both commands in input order.

Import `Gamelib.Time.Order.Index`.

```lean
namespace ModelingExamples.MixerCommands
open Gamelib

def commands := [(7,"resume"),(3,"fade"),(3,"mute"),(9,"stop")]
def mixer := TimeOrder.prepare Prod.fst commands

#guard mixer.start.advance Prod.fst 3 == (mixer.atTick 3,mixer.lookup 3)
#guard (mixer.lookup 2).latest? == none
#guard (mixer.lookup 3).latest? == some (3,"mute")
#guard (mixer.lookup 3).remaining == [(7,"resume"),(9,"stop")]
#guard mixer.atTick 3 == [(3,"fade"),(3,"mute")]
#guard mixer.range 3 7 == mixer.atTick 3
#guard (mixer.lookup 3).advance Prod.fst 7 == ([(7,"resume")],mixer.lookup 7)
#guard mixer.range 3 10 == mixer.range 3 7 ++ mixer.range 7 10
#guard mixer.fromTick 7 == [(7,"resume"),(9,"stop")]
#guard mixer.range 9 3 == []
end ModelingExamples.MixerCommands
```

Choose the endpoints to match the question. The range `[3,7)` includes both commands at tick 3 and excludes the resume command. Advancing a cursor from 3 to 7 delivers only the resume command because playback has already processed tick 3. Pass the same timestamp function to `advance` and `prepare`. The theorem `TimeOrder.prepare_advance` proves that the new cursor agrees with a fresh lookup for any forward step.

`fromTick` shares the suffix starting at the first qualifying record. `range` returns the records in `[start,stop)` and takes O(log n + k) time for k returned records. The theorem `TimeOrder.prepare_range` proves that the result agrees with filtering the stable chronological order.

# Combine two setting timelines
%%%
tag := "modeling-combine-two-setting-timelines"
%%%

A dialogue slider and a mute switch both change at tick 3. Compute the effective volume once after both inputs settle. At tick 7 the slider moves while muted, so the resulting volume stays at zero.

Import `Gamelib.Time.Settings.Replay`.

```lean
namespace ModelingExamples.CombineTwoSettingTimelines
open Gamelib

def level : Timeline Nat Nat := [⟨7,8⟩,⟨3,2⟩,⟨3,4⟩]
def muted : Timeline Nat Bool := [⟨3,true⟩,⟨9,false⟩]
def volume (n : Nat) (off : Bool) := if off then 0 else n
def output := Timed.combine 5 level false muted volume

#guard output == [⟨3,0⟩,⟨7,0⟩,⟨9,8⟩]
#guard Timed.compact 5 output == [⟨3,0⟩,⟨9,8⟩]
#guard Timed.valueAt (volume 5 false) output 2 == 5
#guard Timed.valueAt (volume 5 false) output 9 == 8
end ModelingExamples.CombineTwoSettingTimelines
```

Each input has its own initial value. Within one timeline, the last assignment at a given tick wins. `combine_times` and `combine_ordered` guarantee exactly one output for each distinct input tick in increasing order. This includes assignments at tick zero and repeated output values. Empty inputs produce no updates.

`combine_replay` proves agreement with combining both current values at any tick. For custom sampling schedules, `Timed.replaySamples` needs two conditions. The initial value must agree with the sample at zero unless zero has an update. The sample must remain unchanged at every skipped tick.

# Keep only changes in effective value
%%%
tag := "modeling-keep-only-changes-in-effective-value"
%%%

In the example above, `Timed.compact 5 output` drops the repeated zero at tick 7. The slider still determines the volume at tick 9 because `combine` reads the slider before you compact the output. Keep the original assignments if each write triggers a callback.

`compact` requires decidable equality and checks distinct assignment ticks without scanning the gaps. At tick zero it compares the final assignment with the initial value. At later ticks it compares with the previous tick. `compact_times` and `compact_ordered` characterize the resulting ticks in strictly increasing order.

For a fixed initial value, `compact_replay` proves that every tick keeps its value. `compact_minimal` proves that any equivalent timeline has at least as many assignments. Use `compact_eq_iff` to compare two replays by comparing their compact timelines. Compacting twice gives the same result by `compact_idem`.

The player sets the volume twice at tick 3, ending at the initial value of 5. The write at tick 9 repeats the value from tick 7. Only the change at tick 7 survives.

Import `Gamelib.Time.Order`, `Gamelib.Time.Settings.Compact`.

```lean
namespace ModelingExamples.CompactVolume
open Gamelib

def writes : Timeline Nat Nat := [⟨7,2⟩,⟨3,0⟩,⟨9,2⟩,⟨3,5⟩]
def ordered := TimeOrder.sort Timed.atTime writes
#guard !TimeOrder.check Timed.atTime writes
#guard TimeOrder.firstViolation? Timed.atTime 0 writes == some ⟨1,7,3⟩
#guard ordered == [⟨3,0⟩,⟨3,5⟩,⟨7,2⟩,⟨9,2⟩]
#guard TimeOrder.checkFrom Timed.atTime 3 ordered
#guard !TimeOrder.checkFrom Timed.atTime 4 ordered
#guard Timed.compact 5 writes == [⟨7,2⟩]

example : (Timed.compact 5 ordered).Sublist ordered :=
  Timed.compact_sublist 5 ordered (TimeOrder.sort_ordered Timed.atTime writes)
end ModelingExamples.CompactVolume
```

`TimeOrder.checkFrom` accepts equal timestamps and rejects an initial tick below the supplied bound. Check the source before sorting if you need to locate a backward step. Here row 1 writes at tick 3 after row 0 wrote at tick 7. `TimeOrder.sort` preserves the original order of simultaneous writes. Compiled `Timed.compact` checks the order once, sorts only if needed and scans the chronological assignments. `compact_sublist_sort` proves that each retained write comes from the sorted input in order.

# Find the first replay difference
%%%
tag := "modeling-find-the-first-replay-difference"
%%%

A saved audio replay restores gain 4 when the player unmutes at tick 9. The expected gain is 8. The replay catches up one tick later, so comparing only the final gains would miss the error.

Import `Gamelib.Time.Settings.Sampling`.

```lean
namespace ModelingExamples.FindTheFirstReplayDifference
open Gamelib

def expected : Timeline Nat Nat := [⟨3,0⟩,⟨9,8⟩]
def saved : Timeline Nat Nat := [⟨3,0⟩,⟨9,4⟩,⟨10,8⟩]
def muted : Timeline Nat Bool := [⟨3,true⟩,⟨9,false⟩]

#guard Timed.firstDifference? 5 expected 5 saved == some 9
#guard Timed.firstDifference? 5 expected 0 (⟨0,5⟩ :: expected) == none
#guard Timed.firstMatch? 5 saved false muted (fun gain off => off && gain > 0) == none
end ModelingExamples.FindTheFirstReplayDifference
```

Both searches check tick zero and each distinct assignment tick in order. They read each setting after all writes at that tick. A write at zero can therefore erase a difference between initial values. Between assignments both values stay constant.

Use `firstMatch?` for a Boolean condition on two settings of potentially different types. Here it checks whether the saved gain ever stays positive while muted. For each search, the `_spec` theorem proves that a returned tick is the earliest match. The `_eq_none` theorem characterizes the result over all natural ticks, including the time after the last write.

# Measure how long settings disagree
%%%
tag := "modeling-measure-how-long-settings-disagree"
%%%

A muted channel leaks audio for two ticks, goes silent for one tick, then leaks for three more. The gain changes during the second leak. Count the five audible ticks and locate the first leak that lasts at least three consecutive ticks.

Import `Gamelib.Time.Settings.Windows`.

```lean
namespace ModelingExamples.MeasureHowLongSettingsDisagree
open Gamelib

def gain : Timeline Nat Nat := [⟨3,4⟩,⟨5,0⟩,⟨6,2⟩,⟨7,1⟩]
def muted : Timeline Nat Bool := [⟨2,true⟩,⟨9,false⟩]
def leaks := Timed.matchRuns 0 gain false muted
  (fun n off => off && n > 0) ⟨1,12,by decide⟩

#guard leaks.map (fun s => (s.start,s.stop)) == [(3,5),(6,9)]
#guard Window.totalTicks leaks == 5
#guard Window.firstContinuous? leaks 3 == some 6
#guard Window.firstContinuous? leaks 4 == none
end ModelingExamples.MeasureHowLongSettingsDisagree
```

`Timed.matchRuns` splits the half-open query at assignment ticks from either input. It checks the two effective values at each part's start and merges adjacent matches. A write at the query start takes effect immediately. A write at the stop lies outside the query. After partitioning, the compiled function advances one cursor per input. It consumes all writes at a boundary before it tests the predicate.

`matchRuns_spec` proves that the intervals are ordered, separated by gaps and cover exactly the matching ticks inside the query. `matchTicks_eq` equates their total length with a tick-by-tick count. `matchContinuous_iff` characterizes uninterrupted coverage for a requested duration.

`Window.firstContinuous?` accepts arbitrary windows and merges overlapping or touching windows before searching. For a positive duration it returns the earliest start of a sufficiently long run, or `none` if no run qualifies. Zero ticks require no coverage, so the result is always `some 0`, even for an empty input or a query starting later. See `Window.firstContinuous?_spec` for both outcomes.

# Find the longest display interval and gap
%%%
tag := "modeling-find-the-longest-display-interval-and-gap"
%%%

A tutorial shows a hint on two UI layers. One layer hands off to the other at tick 4. The hint stays visible from tick 1 through tick 5. It returns at tick 8 for another five ticks.

Import `Gamelib.Time.Runs.Duration`, `Gamelib.Time.Runs.Gaps`.

```lean
namespace ModelingExamples.FindTheLongestDisplayIntervalAndGap
open Gamelib

def visible : List Window := [Window.mk 8 13, Window.mk 4 6, Window.mk 1 4]
def review := Window.mk 0 14
def missing := review.gaps visible
def bounds (w : Window) := (w.start,w.stop)

#guard (Window.longestRun? visible).map bounds == some (1,6)
#guard missing.map bounds == [(0,1),(6,8),(13,14)]
#guard (Window.longestRun? missing).map bounds == some (6,8)
#guard Window.totalTicks missing == 4
end ModelingExamples.FindTheLongestDisplayIntervalAndGap
```

Use `Window.longestRun?` to find the earliest of the longest uninterrupted intervals. It merges touching and overlapping windows before comparing lengths. Empty input gives `none`. The proof in `longestRun?_spec` compares the result with every interval whose ticks the input covers.

Use `review.gaps visible` to restrict missing time to the half-open review window. With no visible intervals, the entire review window is missing. Full coverage yields an empty list. `gaps_spec` proves that the gaps have positive separation and contain exactly the uncovered ticks inside the review window. Both functions work on interval boundaries, so a long pause costs no extra steps.

# Seek through a display schedule
%%%
tag := "modeling-seek-display-runs"
%%%

A replay editor shows the same hint on several layers. The layers hand off at tick 4, so the hint stays visible from tick 1 until tick 6. Prepare the schedule once when the editor will seek through many frames or review windows.

Use {name}`Gamelib.Window.coveredTicks` to count visible ticks in one review. If two layers show the hint at the same tick, that tick counts once.

Import `Gamelib.Time.Runs.Basic`, `Gamelib.Time.Runs.Index`.

```lean
namespace ModelingExamples.SeekDisplayRuns
open Gamelib

def hint := Window.prepareRuns [Window.mk 8 12, Window.mk 1 4, Window.mk 4 6]
def menu := Window.prepareRuns [Window.mk 5 9]
def review := Window.mk 3 10

#guard review.coveredTicks [Window.mk 8 12, Window.mk 1 5, Window.mk 4 6] == 5

#guard hint.runAt? 4 == some (Window.mk 1 6)
#guard hint.runAt? 6 == none
#guard hint.coveredUntil 4 == 6
#guard hint.coveredUntil 7 == 7
#guard hint.overlapping review == [Window.mk 1 6, Window.mk 8 12]
#guard hint.clipRuns review == [Window.mk 3 6, Window.mk 8 10]
#guard hint.gaps review == [Window.mk 6 8]
#guard hint.subtractRuns menu review == [Window.mk 3 5, Window.mk 9 10]
end ModelingExamples.SeekDisplayRuns
```

`overlapping` returns whole merged runs. Use `clipRuns` when both endpoints must stay within the review. At tick 7 the hint is already absent, so `coveredUntil` returns 7. The index stores merged coverage. Keep the original windows if you need to identify which layer displayed the hint.

For one review, call `review.clipRuns windows` directly. For repeated reviews, `Window.prepareRuns` merges touching and overlapping intervals and indexes their exclusive stops. With R merged runs, a point query takes O(log(R + 1)) time. An interval query also visits the overlapping runs. A run ending at the review start or starting at the review stop does not overlap. Build a new index after editing the schedule.

The theorems `Window.prepareRuns_clipRuns`, `Window.prepareRuns_gaps` and `Window.prepareRuns_subtractRuns` prove equality with the corresponding list operations, including the order and endpoints of the returned intervals.

# Subtract blocked time from a display schedule
%%%
tag := "modeling-subtract-blocked-time"
%%%

A prompt can appear during two intervals. A menu hides it from tick 4 until tick 6 and again from tick 8 until tick 10. Review ticks 2 through 11.

Import `Gamelib.Time.Runs.Difference`.

```lean
namespace ModelingExamples.SubtractBlockedTime
open Gamelib

def review := Window.mk 2 12
def prompt := [Window.mk 9 14, Window.mk 0 7]
def menu := [Window.mk 4 6, Window.mk 8 10]

#guard review.intersect? (Window.mk 12 15) == none
#guard review.clipRuns prompt == [Window.mk 2 7, Window.mk 9 12]
#guard review.subtractRuns prompt menu ==
  [Window.mk 2 4, Window.mk 6 7, Window.mk 10 12]
#guard review.subtractRuns menu prompt == [Window.mk 8 9]
end ModelingExamples.SubtractBlockedTime
```

`review.subtractRuns prompt menu` keeps the ticks when the prompt can appear and the menu is closed. Reversing the inputs finds menu time outside the prompt schedule. Both results exclude tick 12. Use `review.gaps menu` for all menu-free time, including ticks when the prompt cannot appear.

`Window.subtractRuns_spec` proves that the result covers exactly the requested ticks and leaves a gap between consecutive runs. The compiled function scans the inputs and discards disjoint windows before sorting. The scan still visits the input records even when the review is short.

# Find the first tick when two display schedules differ
%%%
tag := "modeling-compare-display-coverage"
%%%

A hint should stay visible from tick 1 until tick 8. At tick 4 the HUD hands it to a second layer. If the second layer starts at tick 5, the player misses one tick.

Import `Gamelib.Time.Runs.Merge`.

```lean
namespace ModelingExamples.CompareDisplayCoverage
open Gamelib

def expected := [Window.mk 1 8]
def handoff := [Window.mk 4 8, Window.mk 1 4]
def late := [Window.mk 5 8, Window.mk 1 4]

#guard Window.firstDifference? expected handoff == none
#guard Window.firstDifference? expected late == some 4

example : Window.runs handoff = Window.runs expected := by
  rw [Window.runs_eq_iff]
  intro t
  simp [handoff,expected,Window.active]
  omega
end ModelingExamples.CompareDisplayCoverage
```

`Window.firstDifference?` merges each schedule, then compares the starts and exclusive stops of corresponding runs. It ignores duplicate windows and layer ownership. A difference in stop ticks counts at the earlier stop. The comparison visits run boundaries and skips the ticks between them.

`Window.firstDifference?_spec` proves that exactly one schedule covers the reported tick and that both schedules agree at every earlier tick. By `Window.firstDifference?_eq_none`, a result of `none` means the schedules agree at every tick. Use `Window.runs_eq_iff` to prove the same property by comparing the merged lists.

# Count distinct items on screen
%%%
tag := "modeling-count-distinct-items-on-screen"
%%%

Two UI layers draw the same prompt. Count the prompt once while either layer shows it. A second prompt appears at tick 3, so the screen exceeds its one-prompt limit until tick 5.

Import `Gamelib.Time.Runs.Bookings`, `Gamelib.Time.Capacity.Peak`, `Gamelib.Time.Capacity.Overload`.

```lean
namespace ModelingExamples.CountDistinctItemsOnScreen
open Gamelib

def layers : List (String × List Window) :=
  [("map",[Window.mk 1 4]),("help",[Window.mk 3 5]),("map",[Window.mk 2 7])]
def plan := Window.bookingsBy () layers Prod.fst Prod.snd
def budget : Capacity String := {limit := 1}

#guard Capacity.activeAt () plan 2 == ["map"]
#guard budget.peak () plan == 2
#guard budget.peakTime () plan == 3
private def checkResult1 : Bool :=
  (budget.overloadWindows () plan).map (fun (w,ids) => (w.start,w.stop,ids)) ==
    [(3,5,["map","help"])]
#guard checkResult1
end ModelingExamples.CountDistinctItemsOnScreen
```

Pass an owner, the input rows, a key function and a function that returns the windows for each row. Choose a key that identifies one item across layers. `Window.bookingsBy` merges touching and overlapping windows within each key. Use the same owner for capacity queries. The default cost counts each active key once. Supply a custom `Capacity.cost` to weight the items.

`Window.activeAt_bookingsBy` gives the active keys in order of first appearance in the input, even if the first row for a key has no windows. `mem_activeAt_bookingsBy` characterizes membership at a tick and `activeAt_bookingsBy_nodup` guarantees unique keys. The runs module uses `Gamelib.Core.Grouping.Ordered` for key lookup.
