import VersoManual
import Gamelib.Interaction.ChartIndex
import Gamelib.Interaction.Consumption
import Gamelib.Interaction.HeldReplay
import Gamelib.Interaction.InputIndex
import Gamelib.Interaction.TapPlan
import Gamelib.Interaction.TapPlan.Held
import Gamelib.Interaction.TapPlan.Instant
import Gamelib.Interaction.TapPlan.Repair
import Gamelib.Interaction.TapPlan.Spaced
import Gamelib.Interaction.TapPlan.Spaced.Diagnosis
import Gamelib.Interaction.TapReplay

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Tap schedules, holds and replay" =>

# Find a playable tap schedule
%%%
tag := "modeling-find-a-playable-tap-schedule"
%%%

Use `InputCue.plan` after compiling a beat chart or when working directly in ticks. In this chart, the first prompt observes ticks 1 through 6. A tap at tick 3 for the second prompt would count as an early press on the first. The planner delays the second tap until tick 5, where both targets accept it.

Import `Gamelib.Interaction.TapPlan.Instant`.

```lean
namespace ModelingExamples.FindAPlayableTapSchedule
open Gamelib

def chart : List (InputCue Nat) :=
  [.press { key := 0, start := 1, target := ⟨5,6,by decide⟩, stop := 6 },
   .press { key := 0, start := 2, target := ⟨3,5,by decide⟩, stop := 5 }]

private def checkResult1 : Bool :=
  match InputCue.plan chart with
    | .error _ => false
    | .ok taps =>
      let inputs := InputCue.tapTrace taps
      taps == [⟨5,0⟩,⟨5,0⟩] &&
        (InputCue.judge chart inputs 6).results == [(.hit,some 0),(.hit,some 2)]
#guard checkResult1

private def checkResult2 : Bool :=
  match InputCue.plan (chart ++ [.rest 0 ⟨5,5,by decide⟩]) with
    | .error row => row == 1
    | .ok _ => false
#guard checkResult2
end ModelingExamples.FindAPlayableTapSchedule
```

The planner reserves every rest on its key, including both endpoints. It then chooses the earliest available target tick for each press in chart order. It excludes the interval from the observation start up to that tap from later choices on the same key. Choosing a later tick would only extend the exclusion. Adding the rest above pushes the first tap to tick 6 and leaves the second prompt without a legal tick.

When each target starts at or after every earlier observation start on its key, compiled `plan` indexes rests once per key and tracks the last tap on each key. Otherwise it retains the individual exclusions. Lean proves that both execution paths preserve the chosen taps and the exact failure row.

The result contains one tap per press in chart order. `tapTrace` emits a down and release at the same tick for each tap. The model starts with all keys up and allows multiple taps per tick. Use {ref "modeling-plan-hold-and-release-times"}[per-key timing] to model hold and recovery requirements.

`plan_spec` proves the result satisfies `InputCue.Fits`, which checks target membership, priority and rest exclusions. On failure the result identifies the zero-based row where the search ran out of ticks, counting rest rows too. `plan_iff` proves that a plan exists exactly when these constraints have a solution. Use `InputCue.judge` to replay the generated trace as shown above.

# Prove a tap replay hits every row
%%%
tag := "modeling-prove-a-tap-replay-hits-every-row"
%%%

`InputCue.replayEnd` takes the latest target end or rest end, including both endpoints. A prompt can keep observing late inputs after that tick. For a fitting schedule, each prompt has already consumed its tap by then.

Import `Gamelib.Interaction.TapReplay`, `Gamelib.Interaction.TapPlan.Instant`.

```lean
namespace ModelingExamples.ProveATapReplayHitsEveryRow
open Gamelib Gamelib.InputCue

example {K : Type} [DecidableEq K] {rows : List (InputCue K)}
    {taps : Timeline Nat K} (ok : plan rows = .ok taps) :
    let result := judge rows (tapTrace taps) (replayEnd rows)
    (∀ r ∈ result.results, r.1 = .hit) ∧ result.unused = [] :=
  (plan_fits ok).replay (Nat.le_refl _)
end ModelingExamples.ProveATapReplayHitsEveryRow
```

For a spaced plan, import `Gamelib.Interaction.TapPlan.Spaced` and use `planSpaced_fits ok` in the same proof. `Fits.replay` applies at any tick at or after `replayEnd`. It assumes every key starts up and each tap releases immediately. The theorem covers simultaneous taps and prompts listed out of time order. For `heldTrace`, use the {ref "modeling-prove-a-held-replay-hits-every-row"}[held replay proof].

`Timed.sort_flatMap` proves that expanding each event into a batch at its own tick preserves stable sort order. In `tapTrace`, this keeps each down event next to its release. `rest_tapTrace_iff` characterizes a rest hit even before the rest of the chart ends.

# Require a gap between taps
%%%
tag := "modeling-require-a-gap-between-taps"
%%%

Set a minimum start-to-start distance in ticks for each key. Here the second row needs a tap at tick 4. The first row starts observing at tick 5, so it cannot claim that tap. A three-tick gap moves its earliest possible tap from tick 5 to tick 7.

Import `Gamelib.Interaction.TapPlan.Spaced`.

```lean
namespace ModelingExamples.RequireAGapBetweenTaps
open Gamelib

def rows : List (InputCue Nat) :=
  [.press { key := 0, start := 5, target := ⟨5,9,by decide⟩, stop := 9 },
   .press { key := 0, start := 1, target := ⟨4,4,by decide⟩, stop := 4 }]

def gap (key : Nat) := if key == 0 then 3 else 1
#guard InputCue.planSpaced gap rows == some [⟨7,0⟩,⟨4,0⟩]
#guard InputCue.greatestGap rows 20 == some 5
end ModelingExamples.RequireAGapBetweenTaps
```

`planSpaced` returns taps in chart order. A gap of zero allows simultaneous taps. A gap of one requires distinct ticks on the same key. Different keys can still fire together. Use `planHeld` when the release time also matters.

`planSpaced_iff` proves that the search succeeds exactly when a schedule satisfies both `Fits` and `Spaced`. For each key, the planner checks whether every target begins at or after the observation starts of all preceding prompts on that key. If so, it indexes the rests once and visits the chart in order, tracking the next allowed tick per key. Rows on different keys can appear in any order. This also applies to `planHeld`.

If a later target can precede an earlier observation on the same key, the planner solves each key independently and merges the taps in chart order. A conflict on one key never forces a retry on another. All rests on a key apply, including those listed after the affected prompts.

For each key that needs a search, the planner tries a finite set of candidate ticks. It starts from tick zero, target starts and the first tick after each blocked interval. From each of these positions it adds whole multiples of the key’s gap, up to the number of remaining rows. For example, if a rest forces one tap to tick 9 and the gap is 10, the planner also considers ticks 19 and 29 for later taps.

Chart size bounds the number of candidates, even for intervals spanning trillions of ticks. The search can still backtrack over many combinations when several prompts compete for the same key.

`greatestGap rows cap` searches for the largest uniform gap through the inclusive cap. It returns `none` when the chart fails even at zero. If every key appears only once in a feasible chart, it returns the cap. `greatestGap_spec` proves feasibility and maximality within that bound.

# Find the first row that blocks a spaced tap plan
%%%
tag := "modeling-first-spaced-conflict"
%%%

The first tap must land at tick 1. A two-tick gap leaves ticks 3 and 4 for the second tap. The third row requires silence at both ticks, so the planner reports row 2 even though another press follows it.

Import `Gamelib.Interaction.TapPlan.Spaced`.

```lean
namespace ModelingExamples.FirstSpacedConflict
open Gamelib Gamelib.InputCue

def first : InputCue Nat :=
  .press { key := 0, start := 0, target := ⟨1,1,by decide⟩, stop := 1 }
def second : InputCue Nat :=
  .press { key := 0, start := 2, target := ⟨2,4,by decide⟩, stop := 4 }
def gap (_ : Nat) := 2
def rows := [first,second,.rest 0 ⟨3,4,by decide⟩,first]

#guard (planSpacedChecked gap (rows.take 2)).toOption == some [⟨1,0⟩,⟨3,0⟩]
def conflictIndex := match planSpacedChecked gap rows with
  | .error i => some i
  | .ok _ => none
#guard conflictIndex == some 2
end ModelingExamples.FirstSpacedConflict
```

`planSpacedChecked_spec` counts presses and rests from zero. After `.error i`, every prefix of length at most `i` admits a plan and every longer prefix fails. `planSpacedChecked_toOption` proves that discarding the index gives the same result as `planSpaced`. With zero hold and recovery, `planHeldChecked_gap` in `Gamelib.Interaction.TapPlan.Held` proves that both planners return the same taps or the same index.

Both planners call `Threshold.checkPrefixes` from `Gamelib.Core.Threshold.Prefix`. To reuse it with another solver, make sure the solver accepts an empty list and that a solution for any list implies a solution for each shorter prefix. The search tries the full list once and uses binary search only on failure. If a later row can restore feasibility, the index guarantee does not apply.

# Repair a spaced tap chart
%%%
tag := "modeling-spaced-repairs"
%%%

The tap at tick 1 forces the next tap to tick 3 or 4. A rest blocks both ticks. Removing any of these three rows fixes this conflict. A second rest at tick 1 leaves only one way to repair the full chart with a single deletion.

Import `Gamelib.Interaction.TapPlan.Spaced.Diagnosis`.

```lean
namespace ModelingExamples.SpacedRepairs
open Gamelib Gamelib.InputCue

def gap (_ : Nat) := 2
def rows : List (InputCue Nat) :=
  [.press { key := 0, start := 0, target := ⟨1,1,by decide⟩, stop := 1 },
   .press { key := 0, start := 2, target := ⟨2,4,by decide⟩, stop := 4 },
   .rest 0 ⟨3,4,by decide⟩, .rest 0 ⟨1,1,by decide⟩]

#guard spacedConflict? gap rows == some [0,1,2]
#guard spacedRepairs? gap (rows.take 3) == some [0,1,2]
#guard spacedRepairs? gap rows == some [0]
#guard spacedRepairs? gap (rows.eraseIdx 0) == none
#guard spacedRepairs? gap (rows ++ rows) == some []
end ModelingExamples.SpacedRepairs
```

`spacedConflict_spec` proves that every proper sublist of the reported conflict admits a plan. Its last index is the first blocking row. `spacedRepairs_spec` covers the entire chart. It distinguishes a playable chart (`none`) from one that needs more than one deletion (`some []`).

Import `Gamelib.Interaction.TapPlan` for `heldConflict_gap` and `heldRepairs_gap`. Both prove that zero hold and recovery give the same row indices as the spaced planner.

# Repair a tick chart within budget
%%%
tag := "modeling-tick-repair"
%%%

Two keys each have two presses at tick 1. With a one-tick gap, one press per key must go. Deleting row 2 costs three points. Every other deletion costs one.

Import `Gamelib.Interaction.TapPlan.Repair`.

```lean
namespace ModelingExamples.TickRepair
open Gamelib Gamelib.InputCue

def press (k : Nat) : InputCue Nat :=
  .press { key := k, start := 0, target := ⟨1,1,by decide⟩, stop := 1 }
def rows := [press 0,press 1,press 0,press 1]
def cost (i : Nat) := if i == 2 then 3 else 1
def gap (_ : Nat) := 1
def timing (_ : Nat) : Timing := { hold := 1 }

#guard repairSpaced gap (fun _ => true) cost 2 rows == some [0,3]
#guard repairSpaced gap (· != 0) cost 2 rows == none
#guard repairHeld timing (· != 0) cost 4 rows == some [2,3]
#guard (planHeld timing (Assignment.removeRows rows [2,3])).isSome
end ModelingExamples.TickRepair
```

On the second key, rows 1 and 3 cost the same. The planner keeps row 1. Locking row 0 forces deletion of row 2 and raises the minimum total cost from two to four. The budget includes its upper endpoint.

Use `repairSpaced` for instantaneous taps and `repairHeld` for hold and recovery rules. `repairHeld_gap` proves that both return the same indices when hold and recovery are zero. For rows in beats, {ref "modeling-repair-a-beat-chart-within-budget"}[validate and compile the chart] before editing. `BeatCue.compile_removeRows` proves that deleting the same original indices before or after compilation produces the same tick rows for a valid chart.

# Plan hold and release times
%%%
tag := "modeling-plan-hold-and-release-times"
%%%

The first press starts at tick 2 and must last at least two ticks. Releasing at tick 4 leaves the key up for the rest at tick 5. The second press can start at tick 6.

Import `Gamelib.Interaction.TapPlan.Held`.

```lean
namespace ModelingExamples.PlanHoldAndReleaseTimes
open Gamelib

def rules (_ : Nat) : InputCue.Timing := { hold := 2, recovery := 1, gap := 3 }
def rows : List (InputCue Nat) :=
  [.press { key := 0, start := 2, target := ⟨2,2,by decide⟩, stop := 2 },
   .rest 0 ⟨5,5,by decide⟩,
   .press { key := 0, start := 5, target := ⟨5,8,by decide⟩, stop := 8 }]

private def checkResult1 : Bool :=
  match InputCue.planHeld rules rows with
    | none => false
    | some starts =>
      let trace := InputCue.heldTrace rules starts
      starts == [⟨2,0⟩,⟨6,0⟩] && (InputCue.judge rows trace 10).results.all (·.1 == .hit)
#guard checkResult1

#guard InputCue.greatestHold rules rows 10 == some 2
end ModelingExamples.PlanHoldAndReleaseTimes
```

Each key has three tick counts, all zero by default. `hold` measures the minimum time from press to release. `recovery` measures the minimum time from release to the next press. `gap` measures the minimum time between press starts. The required start spacing is `max gap (hold + recovery)`.

A release at the first tick of a rest is too late because the key was down on entry. With zero recovery, a release and a new press may share a tick. `heldTrace` sorts starts before expanding the pairs, so the release comes first even if the chart lists the later tap first. The last release can follow the final prompt deadline.

`planHeld_iff` proves that a plan exists exactly when the chart meets the `HeldFits` conditions. The generated trace uses the minimum hold for each key. Longer holds can extend into a rest or delay the next press. `greatestHold` finds the largest common minimum through the given cap while retaining any stricter per-key settings. In this example a three-tick hold would release the first key at tick 5 and violate the rest.

# Prove a held replay hits every row
%%%
tag := "modeling-prove-a-held-replay-hits-every-row"
%%%

`HeldFits.replay` proves that a successful hold plan hits every row and leaves no unused presses at or after `replayEnd`. Start with all keys up. The proof allows a final release after the observation tick. For example, a press at tick 5 with a three-tick hold can score at tick 5 even though the release occurs at tick 8.

Import `Gamelib.Interaction.HeldReplay`, `Gamelib.Interaction.TapPlan.Held`.

```lean
namespace ModelingExamples.ProveAHeldReplayHitsEveryRow
open Gamelib Gamelib.InputCue

example {K : Type} [DecidableEq K] {rows : List (InputCue K)}
    {rules : K → Timing} {starts : Timeline Nat K}
    (ok : planHeld rules rows = some starts) :
    let result := judge rows (heldTrace rules starts) (replayEnd rows)
    (∀ r ∈ result.results, r.1 = .hit) ∧ result.unused = [] :=
  (planHeld_fits ok).replay (Nat.le_refl _)
end ModelingExamples.ProveAHeldReplayHitsEveryRow
```

`heldTrace_edges` proves that each scheduled start produces a fresh press in stable time order under the spacing rule. IDs refer to positions in the generated trace, so an intervening release can change a press ID. Use `Press.toTap` to compare the key and tick alone. `Press.edges_unique` proves that fresh press IDs are distinct for any recording.

For a custom recording, `Matches.replay` requires its fresh presses to match the scheduled keys and ticks in stable chronological order. Every rest must stay quiet. This checks the judgment outcome. A recording can meet those conditions without holding each key for the planned duration.

# Check a complete input recording
%%%
tag := "modeling-check-a-complete-input-recording"
%%%

Use `InputCue.review` to check a chart and its timing rules together. The recording starts with all keys up and must include the final release of each pressed key. Here the press hits the target at tick 5. The player releases it at tick 6, two ticks before the earliest legal release.

Import `Gamelib.Interaction.HeldReplay`, `Gamelib.Interaction.TapPlan.Held`.

```lean
namespace ModelingExamples.CheckACompleteInputRecording
open Gamelib Gamelib.InputCue

def rules (_ : Nat) : Timing := { hold := 3, gap := 4, recovery := 2 }
def chart : List (InputCue Nat) :=
  [.press { key := 0, start := 5, target := ⟨5,5,by decide⟩, stop := 6 }]
def report := review rules chart [⟨5,0,true⟩,⟨6,0,false⟩]

#guard report.judgments.results == [(.hit,some 0)]
#guard report.issues == [(0,.earlyRelease 5 6 8)]
#guard !report.passed
#guard (review rules chart [⟨5,0,true⟩,⟨8,0,false⟩]).passed

example {starts : Timeline Nat Nat} (ok : planHeld rules chart = some starts) :
    (review rules chart (heldTrace rules starts)).passed :=
  (planHeld_fits ok).review_passed
end ModelingExamples.CheckACompleteInputRecording
```

`reviewEnd` includes the last recorded event and every prompt deadline and rest endpoint. An extra press after the final prompt appears in `judgments.unused`. By `review_passed_iff`, a recording passes exactly when every row hits, every fresh press is used and all keys satisfy `Timing.Valid`. Use `InputCue.judge` for a recording still in progress.

To check timing alone, import `Gamelib.Interaction.TimingAudit` and run `Timing.audit rules events`. It returns the first violation on each affected key, listing keys in order of first appearance in the source. The scan sorts by tick, preserves ties and ignores repeated reports of the current key state.

:::table +header
*
  * Issue
  * Meaning
*
  * `earlyRelease start actual earliest`
  * The release at `actual` came before `start + hold`.
*
  * `earlyPress actual gapUntil recoveryUntil`
  * The new press must wait until both the previous start plus `gap` and the actual release plus `recovery`.
*
  * `missingRelease start earliest`
  * The recording ended with the key down. The earliest legal release is `start + hold`.
:::

`Timing.audit_iff` proves that an empty issue list is equivalent to satisfying the limits on every key. `heldTrace_audit` proves that generated recordings satisfy them when the starts meet the spacing rule.

To try several timing rules on the same recording, build a `KeyChange.RecordingIndex` once. Key 3 appears first in the source even though key 0 plays earlier. Changing the minimum hold from two ticks to one clears the early release on key 0. Key 3 still needs a release.

Import `Gamelib.Interaction.InputIndex`.

```lean
namespace ModelingExamples.IndexInputRecording
open Gamelib Gamelib.InputCue

def changes : Timeline Nat (KeyChange Nat) :=
  [⟨9,3,true⟩,⟨2,0,false⟩,⟨1,0,true⟩]
def idx := KeyChange.prepare changes
def rules (hold : Nat) (_ : Nat) : Timing := {hold, gap := 0, recovery := 0}

#guard idx.keys == [3,0]
#guard idx.audit (rules 2) == [(3,.missingRelease 9 11),(0,.earlyRelease 1 2 3)]
#guard idx.audit (rules 1) == [(3,.missingRelease 9 10)]
#guard (rules 1 0).firstIssue? (idx.lookup 0) == none
#guard idx.quiet 0 ⟨3,8,by decide⟩
#guard !idx.quiet 3 ⟨3,9,by decide⟩

def chart : List (InputCue Nat) :=
  [.press {key := 0, start := 1, target := ⟨1,1,by decide⟩, stop := 2},
   .rest 3 ⟨3,8,by decide⟩]
#guard (idx.judge chart 1).results == [(.hit,some 2),(.pending,none)]
#guard (idx.judge chart 8).unused == []
#guard (idx.review (rules 1) chart).judgments.unused == [⟨0,3,9⟩]
#guard !(idx.review (rules 1) chart).passed

example (r : Nat → Timing) : idx.review r chart = review r chart changes :=
  KeyChange.prepare_review changes r chart

example (r : Nat → Timing) : idx.audit r = Timing.audit r changes :=
  KeyChange.prepare_audit changes r
end ModelingExamples.IndexInputRecording
```

`KeyChange.prepare` needs decidable equality and hashing for keys. Each key keeps its own chronological list, including repeated state reports. `KeyChange.prepare_quiet` proves agreement with a direct rest check, including the initial held state. `KeyChange.prepare` assumes that all keys start released.

At tick 1 the first prompt consumes input 2, its position in the unsorted source. The rest ends at tick 8. The press on key 3 at tick 9 appears only in the full report. `idx.judge chart now` includes presses through `now`. `idx.review rules chart` includes the last input even when it comes after the last chart row. Both reuse the same list of fresh presses after its first computation.

For a recording that starts mid-gesture, pass the held keys to `KeyChange.prepareChart`. Here key 0 starts down. The first report repeats that state. The release and press at tick 2 let input 2 claim the prompt. Key 3 stays down without sending a report, so its rest fails.

Import `Gamelib.Interaction.ChartIndex`.

```lean
namespace ModelingExamples.HeldChart
open Gamelib

def changes : Timeline Nat (KeyChange Nat) :=
  [⟨1,0,true⟩,⟨2,0,false⟩,⟨2,0,true⟩]
def idx := KeyChange.prepareChart changes [0,3]
def chart : List (InputCue Nat) :=
  [.press {key := 0, start := 1, target := ⟨2,2,by decide⟩, stop := 2},
   .rest 3 ⟨1,2,by decide⟩]
#guard (idx.judge chart 1).results == [(.pending,none),(.missed,none)]
#guard (idx.judge chart 2).results == [(.hit,some 2),(.missed,none)]

example (now : Nat) : idx.judge chart now = InputCue.judge chart changes now [0,3] :=
  KeyChange.prepareChart_judge changes [0,3] chart now
end ModelingExamples.HeldChart
```

# Check many rests on one key
%%%
tag := "modeling-check-many-rests-on-one-key"
%%%

`InputCue.judge` builds one index per key with at least two rests that have started. For repeated queries on the same input trace, keep a `KeyChange.index` and call `quiet` on it.

Import `Gamelib.Interaction.Consumption`.

```lean
namespace ModelingExamples.CheckManyRestsOnOneKey
open Gamelib

def trace : Timeline Nat (KeyChange Nat) :=
  [⟨8,1,true⟩,⟨3,1,true⟩,⟨3,1,false⟩]
def idx := KeyChange.index 1 trace
#guard idx.quiet ⟨4,7,by decide⟩
#guard !idx.quiet ⟨3,7,by decide⟩
#guard !idx.quiet ⟨4,8,by decide⟩
end ModelingExamples.CheckManyRestsOnOneKey
```

The index sorts the key’s changes once. Two binary searches locate the last change before the interval and the first down event at or after its start. Equal timestamps retain input order. Here the release at tick 3 leaves the key up at tick 4, but the press at tick 3 still violates any rest containing that tick. Pass `true` as the second argument to `idx.quiet` if the key was held before the trace. `KeyChange.index_quiet` proves agreement with `KeyChange.quiet` for every closed interval.
