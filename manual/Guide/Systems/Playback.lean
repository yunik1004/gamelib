import VersoManual
import Gamelib.Presentation.Attribution
import Gamelib.Presentation.Attribution.Cost
import Gamelib.Presentation.Attribution.Diagnosis
import Gamelib.Presentation.Attribution.Slack
import Gamelib.Presentation.CueIndex
import Gamelib.Presentation.Lifecycle
import Gamelib.Presentation.Playback
import Gamelib.Simulation.Recording
import Gamelib.Verification.Branch.Peak
import Gamelib.Verification.Cues.Recording
import Gamelib.Verification.Matching.Minimum
import Gamelib.Verification.Matching.Pairs

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Signal tracing, synchronization and playback load" =>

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

`CueProgram.occurrences` assigns zero-based positions before applying the selector. Return `none` to skip a signal. Pass `some` as the selector to keep every signal. Use the same positions as the cause IDs in the output trace. For missing IDs, {ref "systems-recover-missing-cause-ids"}[check which causes fit the recording].

For chunks, pass the number of preceding raw signals as `start`, including skipped signals. `occurrences_ordered` proves that IDs strictly increase. `mem_occurrences` identifies the original timestamp and selected event. `planSignals_append` proves that concatenating the rules from adjacent chunks gives the rules for the full stream.

`CuePlan.locate` pairs each issue with its expected trigger ID for rule errors or the reported cause ID for output errors. An unexpected output can claim an unknown ID. A rule or output index outside the supplied lists gives `none`. Use the same plan and trace that produced the issues.

# Check a large feedback recording by occurrence ID
%%%
tag := "systems-check-a-large-feedback-recording-by-occurrence-id"
%%%

Two confirmations at tick 10 each need a click by tick 12. Both recorded clicks belong to occurrence 3. The live check reports the duplicate immediately. At the deadline, rule 0 also reports the missing click for occurrence 8.

Import `Gamelib.Presentation.CueIndex`.

```lean
namespace SystemsExamples.CheckALargeFeedbackRecordingByOccurrenceId
open Gamelib

def click (id : Nat) : CueRule Nat String String :=
  ⟨⟨10,id⟩,"audio",["click"],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩

def plan : CuePlan Nat String String :=
  ⟨⟨[("click",["audio"])]⟩,[click 8,click 3]⟩

def sounds : Timeline Nat (Cue Nat String String) :=
  [⟨10,3,"audio","click"⟩,⟨10,3,"audio","click"⟩]

#guard plan.indexedIssues 10 sounds (live := true) == [.count 1 2]
#guard plan.indexedIssues 12 sounds == [.count 0 0,.count 1 2]

def prepared := plan.prepare
#guard prepared.issues 10 sounds (live := true) == [.count 1 2]
#guard prepared.issues 12 [⟨10,3,"audio","click"⟩,⟨12,8,"audio","click"⟩] == []

def assets := plan.catalog.prepare
#guard assets.issue "click" "ui" == some .wrongChannel
end SystemsExamples.CheckALargeFeedbackRecordingByOccurrenceId
```

`indexedIssues` groups rules and outputs by occurrence ID before checking delay, channel, asset and count. Use it when each ID has few rules and outputs. If all events share one ID, each rule still scans the whole recording. The ID type needs a lawful total order.

For a large catalog or repeated recordings, use `plan.prepare` once and call `prepared.issues` on each trace. This also requires a lawful total order on asset IDs. The prepared plan stores the rules by occurrence and catalog rows by asset ID. Each call groups the new outputs. Prepare a new plan after changing rules or assets.

Use `Catalog.prepare` alone for repeated asset checks. A missing ID gives `.missing`. Multiple rows give `.ambiguous` even if only one supports the requested channel. Declare all supported channels in one row. `Catalog.prepare_eq` and `CuePlan.prepare_issues_eq` prove agreement with the original checks.

`CuePlan.indexedIssues_eq` proves that the full list matches `issues` for closed recordings and `liveIssues` for ongoing ones. Rule and event indices refer to the original lists. An output still counts toward every matching rule. Use {ref "systems-synchronize-each-trigger-occurrence-separately"}[exclusive assignment] when each output must satisfy just one rule.

# Synchronize each trigger occurrence separately
%%%
tag := "systems-synchronize-each-trigger-occurrence-separately"
%%%

Two players press confirm at tick 100. Each press needs a highlight, a click and a flash within five ticks. The three responses to each press must start within one tick of each other. Grouping by trigger time would combine both presses. Use the occurrence ID to keep them separate.

Import `Gamelib.Presentation.Attribution.Diagnosis`, `Gamelib.Presentation.Attribution.Slack`, `Gamelib.Verification.Cues.Recording`.

```lean
namespace SystemsExamples.SynchronizeEachTriggerOccurrenceSeparately
open Gamelib

def confirm : CueProgram Unit String String where
  catalog := ⟨[("highlight",["ui"]),("click",["audio"]),("flash",["vfx"])]⟩
  responses _ :=
    [⟨"ui",["highlight"],⟨0,5,by decide⟩,⟨1,1,by decide⟩⟩,
     ⟨"audio",["click"],⟨0,5,by decide⟩,⟨1,1,by decide⟩⟩,
     ⟨"vfx",["flash"],⟨0,5,by decide⟩,⟨1,1,by decide⟩⟩]

def presses : CuePlan Nat String String := confirm.plan [⟨100,7,()⟩,⟨100,8,()⟩]
def perPress := presses.groupOffsets (fun r => some r.trigger.event)
def recording : Timeline Nat (Cue Nat String String) :=
  [⟨100,7,"ui","highlight"⟩,⟨100,7,"audio","click"⟩,⟨101,7,"vfx","flash"⟩,
   ⟨104,8,"ui","highlight"⟩,⟨105,8,"audio","click"⟩,⟨105,8,"vfx","flash"⟩]

#guard presses.synchronize 105 recording (perPress 1) == .assigned [0,1,2,3,4,5]
#guard presses.synchronize 105 recording (perPress 0) == .impossible
#guard presses.minimumSlack 105 recording (perPress 0) == some 1

def timing : String → String → Option (Interval Int)
  | "ui", "audio" => some ⟨-1,1,by decide⟩
  | "ui", "vfx" => some ⟨1,2,by decide⟩
  | _, _ => none

def order := presses.triggerOffsets timing
#guard presses.synchronize 105 recording order == .assigned [0,1,2,3,4,5]
def earlyFlash := recording.set 2 ⟨100,7,"vfx","flash"⟩
#guard presses.synchronize 105 earlyFlash (perPress 1) == .assigned [0,1,2,3,4,5]
#guard presses.synchronize 105 earlyFlash order == .impossible

def inspectFlash := match presses.explainSync 105 earlyFlash order with
  | .conflict core => core.filterMap (presses.conflictWitness? earlyFlash order core)
  | _ => []

#guard inspectFlash.map (fun w =>
  (w.source.trigger.event,w.source.channel,w.target.channel,
   w.adjustment.offset.lag.first,w.adjustment.offset.lag.last,
   w.adjustment.early,w.adjustment.late)) == [(7,"ui","vfx",1,2,1,0)]
#guard inspectFlash.all fun w =>
  (presses.matching earlyFlash).acceptsPairs (CuePlan.offsetCheck earlyFlash w.repaired) w.owners
end SystemsExamples.SynchronizeEachTriggerOccurrenceSeparately
```

`groupOffsets` generates offsets between distinct rules with the same `some` key. Return `none` to exclude a rule from timing comparisons while keeping its count, delay and asset checks. For example, use `fun r => if r.channel == "vfx" then none else some r.trigger.event` to synchronize only the highlight and click.

Use a unique ID per press. Reusing an ID merges its groups. `groupOffsets_valid` proves the generated indices are in range and distinct. `groupOffsets_allows_iff` proves the time bound applies exactly to pairs selected by the key. Starting with zero ticks lets `minimumSlack` find the smallest common tolerance across groups.

Use `triggerOffsets` when channel order matters. The interval measures the target start minus the source start. The click may lead or follow the highlight by one tick. The flash must follow it by one or two ticks. Moving the first flash to tick 100 meets the one-tick group limit but breaks the order rule. To enforce both, pass `perPress 1 ++ order` to `synchronize`.

`triggerOffsets_allows_iff` proves that the bounds apply only between distinct rules with the same occurrence ID, in either recording order. Returning intervals in both directions enforces both constraints. Returning `none` skips that direction. For a condition that also depends on asset variants or trigger times, `offsetsBy` takes two complete rules. It considers every ordered pair of distinct rules, so include the occurrence ID check in your function if needed.

Pass the conflict indices from `explainSync` to `conflictWitness?` with the same plan, recording and offsets. The example identifies press 7 and the UI-to-flash bound of one to two ticks. For the returned owners, lowering the minimum by one tick admits the observed flash. The upper bound needs no change.

Each call solves the assignment once with the selected offset removed from the conflict. `conflictWitness_spec` proves that every reported index yields an assignment that satisfies the remaining conflict constraints and fails the original conflict.

`w.repaired` puts the adjusted offset first and preserves the other offsets in the conflict. `conflictWitness_repaired` proves that the returned owners satisfy this list. `conflictWitness_adjustment_iff` proves that reducing either allowance below the reported value fails for those owners, even if the other allowance grows. Offsets outside the conflict may still fail. Use {ref "systems-synchronize-ui-sound-and-effects"}[the full slack search] to account for all offsets and alternative assignments.

# Synchronize UI, sound and effects
%%%
tag := "systems-synchronize-ui-sound-and-effects"
%%%

A confirmation triggers a checkmark, a chime and a burst. All three must start within ten ticks. The chime may lead or follow the checkmark by two ticks. The burst must start with the checkmark or up to three ticks later.

Import `Gamelib.Presentation.Attribution`.

```lean
namespace SystemsExamples.SynchronizeUiSoundAndEffects
open Gamelib

def response (channel : String) : CueRule Unit String String :=
  ⟨⟨100,()⟩,channel,[channel],⟨0,10,by decide⟩,⟨1,1,by decide⟩⟩

def confirmation : CuePlan Unit String String :=
  ⟨⟨[("ui",["ui"]),("audio",["audio"]),("vfx",["vfx"])]⟩,
    [response "ui",response "audio",response "vfx"]⟩

def chimeOffset : CuePlan.Offset := ⟨0,1,⟨-2,2,by decide⟩⟩
def burstOffset : CuePlan.Offset := ⟨0,2,⟨0,3,by decide⟩⟩
def offsets := [chimeOffset,burstOffset]

def recording (chime : Nat) : Timeline Nat (Cue Unit String String) :=
  [⟨chime,(),"audio","audio"⟩,⟨104,(),"ui","ui"⟩,⟨107,(),"vfx","vfx"⟩]

#guard confirmation.accepts 110 (recording 101)
#guard confirmation.synchronize 110 (recording 101) offsets == .impossible
#guard confirmation.explainSync 110 (recording 101) offsets == .conflict [0]
#guard confirmation.minimumSlack 110 (recording 101) offsets == some 1
#guard confirmation.assignAtMinimumSlack 110 (recording 101) offsets == some (1,[1,0,2])
#guard confirmation.explainSync 110 ((recording 102).drop 1) offsets == .shortage [1]
#guard confirmation.synchronize 110 (recording 102) offsets == .assigned [1,0,2]

def together := CuePlan.Offset.group [0,1,2]
#guard confirmation.synchronize 110 (recording 102) (offsets ++ together 4) == .impossible
#guard confirmation.synchronize 110 (recording 102) (offsets ++ together 5) == .assigned [1,0,2]
#guard confirmation.minimumSlack 110 (recording 102) (together 0) == some 5

def budgets : List CuePlan.OffsetBudget :=
  [{offset := chimeOffset, early := 1, late := 1},
   {offset := burstOffset, late := 2}]

#guard confirmation.minimumSlackWithin 110 (recording 101) budgets == some 1
#guard confirmation.assignAtMinimumSlackWithin 110 (recording 101) budgets == some (1,[1,0,2])
#guard confirmation.minimumSlackWithin 110 (recording 100) budgets == none

def adjustments : Option (List CuePlan.OffsetBudget) := do
  let (_,owners) ← confirmation.assignAtMinimumSlackWithin 110 (recording 101) budgets
  return budgets.map fun b => b.offset.required (recording 101) owners

#guard adjustments.map (fun bs => bs.map fun b => (b.early,b.late)) == some [(1,0),(0,0)]
#guard adjustments.any fun bs =>
  confirmation.synchronize 110 (recording 101) (bs.map CuePlan.OffsetBudget.full) ==
    .assigned [1,0,2]
end SystemsExamples.SynchronizeUiSoundAndEffects
```

Each offset names two distinct zero-based rule indices. The inclusive interval bounds the target time minus the source time. Tick 101 passes the chime's own window but precedes the checkmark by three ticks. Moving it to 102 meets the lower bound.

The chime at tick 102 and burst at tick 107 both meet their offsets from the checkmark at tick 104. They still start five ticks apart. Use `Offset.group [0,1,2] 4` to require every pair of distinct rules to start within four ticks. Append the group to the original offsets to keep the burst from preceding the checkmark.

`Offset.group` ignores duplicate indices. Fewer than two distinct indices produce no constraints, so a lone index receives no bounds check. `group_allows_iff` proves the inclusive time bound in either recording order. To measure the smallest possible spread across distinct rules, pass the zero-width group alone to `minimumSlack`. By `Offset.widen_group_zero`, widening the group by five gives exactly the constraints of `together 5`. Including other offsets in the slack search widens those too.

The check applies to every pair of occurrences assigned to the two rules. If either has no assigned occurrences, the offset adds no restriction. Set a positive minimum count to require a response. For repeated triggers that need separate timing, give each occurrence its own rule.

`synchronize` reports recording issues first, then the first invalid offset index. It tries the ordinary capacity assignment and searches alternatives when needed. The search can take exponential time. `synchronize_sound` proves that assigned owners satisfy the matching and timing checks. `synchronize_spec` rules out every assignment for `.impossible`.

Use `explainSync` to investigate an impossible assignment. In the example, `.conflict [0]` identifies the first timing constraint. Removing the chime from the recording instead gives `.shortage [1]`, which points to the audio rule.

:::table +header
*
  * Result
  * Meaning
*
  * `.shortage rules` or `.overload rules`
  * These rule counts already fail without timing constraints.
*
  * `.unassignable`
  * No assignment meets the base checks. The solver did not supply a shortage or overload certificate.
*
  * `.conflict indices`
  * The offsets at these zero-based positions conflict even with all other offsets removed.
:::

`explainSync` preserves successful assignments, recording issues and invalid offset reports. For a timing conflict, `explainSync_spec` proves that every proper sublist of the reported offsets admits an assignment with the original counts. Other conflicts can remain outside that list. Isolating a conflict can take one additional search per offset.

Use `minimumSlack` to measure how far a recording falls outside the timing specification. It returns the least number of ticks to subtract from every lower offset bound and add to every upper bound. In this example one tick widens the chime interval from `[−2, 2]` to `[−3, 3]` and the burst interval from `[0, 3]` to `[−1, 4]`. This permits the burst to precede the checkmark. Review the widened intervals before adopting them.

`some 0` means the original offsets work. `none` means recording or offset validation failed, or no assignment meets the original counts and individual response windows. `minimumSlack_spec` proves that an assignment exists exactly at or above the returned allowance. The search uses `Threshold.findWith?` to test a logarithmic number of allowances. Each test can require a new assignment search.

Use `assignAtMinimumSlack` to keep the assignment that established the minimum. In `some (1,[1,0,2])`, the first number is the allowance in ticks. The list gives the rule index for each cue in recording order. Rule 1 owns the chime, rule 0 owns the checkmark and rule 2 owns the burst. `assignAtMinimumSlack_spec` proves that running `synchronize` with the widened offsets would return these same owners.

Use `minimumSlackWithin` to protect the order of the effects. Each `OffsetBudget` sets separate limits on how much earlier or later the target may start. Omitted limits default to zero. Here the burst can start up to two ticks later than originally allowed, and its earliest start stays at the checkmark.

At allowance 1, `OffsetBudget.apply` gives the chime `[−3, 3]` and the burst `[0, 4]`. A chime at tick 100 would require two extra ticks of lead, exceeding its budget. `minimumSlackWithin_spec` characterizes every feasible allowance. `minimumSlackWithin_le` proves that no permitted adjustment has a smaller maximum endpoint change. Several endpoints may change even if moving just one would suffice. Use `assignAtMinimumSlackWithin` to keep the owners under these limits. Its specification uses `OffsetBudget.apply` at the returned allowance.

To change only the endpoints this assignment needs, call `Offset.required` with the recording and its owners in the same order. The example moves the chime's lower bound from −2 to −3. Its upper bound stays at 2 and the burst keeps both bounds. Apply `OffsetBudget.full` to these calculated changes to obtain the revised offsets.

When a rule owns several cues, the earliest target and latest source determine the lower bound. The latest target and earliest source determine the upper bound. If either rule has no cues, both changes are zero. Use valid offsets and one owner per cue. The calculation assumes the assignment has already passed the count and response checks.

`accepts_extensions_iff` proves that each change is necessary and that all changes together suffice for these owners. `assignAtMinimumSlackWithin_required` proves that the changes also respect the supplied budgets and the minimum common allowance. A different assignment could require fewer changes or a smaller sum of changes.

For other pair constraints use `Matching.solvePairs`. Its predicate takes two `(owner, itemIndex)` pairs in input order. `none` means no owner list passes `acceptsPairs`, which also requires valid bin indices.

# Price early and late responses separately
%%%
tag := "systems-price-early-and-late-responses-separately"
%%%

Two rules accept the same sound. The second rule should start one tick after the first. The recording contains two sounds separated by two ticks. Assigning them in recording order needs one extra tick of delay. Swapping owners needs three ticks of early allowance.

Import `Gamelib.Presentation.Attribution.Cost`.

```lean
namespace SystemsExamples.PriceEarlyAndLateResponsesSeparately
open Gamelib

def sound : CueRule Unit String String :=
  ⟨⟨100,()⟩,"audio",["ping"],⟨0,5,by decide⟩,⟨1,1,by decide⟩⟩
def plan : CuePlan Unit String String := ⟨⟨[("ping",["audio"])]⟩,[sound,sound]⟩
def trace : Timeline Nat (Cue Unit String String) :=
  [100,102].map fun t => ⟨t,(),"audio","ping"⟩
def lag : CuePlan.Offset := ⟨0,1,⟨1,1,by decide⟩⟩
def price (_ : CuePlan.Offset) : CuePlan.SlackPrice := { late := .linear 5 }

#guard plan.minimumSlackCost (fun _ => {}) 105 trace [lag] == some (1,[0,1])
#guard plan.minimumSlackCost price 105 trace [lag] == some (3,[1,0])
#guard plan.minimumSlackCostWithin price 105 trace [⟨lag,2,1⟩] == some (5,[0,1])
#guard plan.minimumSlackCostWithin price 105 trace [⟨lag,2,0⟩] == none

private def checkResult1 : Bool :=
  (plan.repairAtMinimumSlack? price 105 trace [lag]).any fun (ticks,r) =>
    ticks == 1 && r.total == 5 && r.owners == [0,1]
#guard checkResult1
private def checkResult2 : Bool :=
  (plan.repairAtMinimumSlackWithin? price 105 trace [⟨lag,3,0⟩]).any fun (ticks,r) =>
    ticks == 3 && r.total == 3 && r.owners == [1,0]
#guard checkResult2

def proposal := plan.repairSlackWithin? price 105 trace [⟨lag,2,1⟩]
#guard proposal.any fun r =>
  r.total == 5 && r.owners == [0,1] &&
  (r.changes.map fun row =>
    (row.change.early,row.change.late,row.earlyCost,row.lateCost)) == [(0,1,0,5)] &&
  (plan.matching trace).acceptsPairs (CuePlan.offsetCheck trace r.repaired) r.owners
end SystemsExamples.PriceEarlyAndLateResponsesSeparately
```

Each early tick costs one point by default. Charging five points per late tick makes the three-tick change cheaper. Capping early changes at two ticks forces the five-point solution. A zero late allowance then leaves no solution.

Use `repairAtMinimumSlack?` to minimize the largest endpoint change first. In this example the one-tick repair wins even though it costs five points. With a zero late allowance, `repairAtMinimumSlackWithin?` selects the three-tick early change. Both return the smallest feasible maximum in ticks and the cheapest repair at that maximum. They preserve the original count and response windows. If several assignments tie on both measures, the search returns one of them.

The price function receives the offset, including its source and target rule indices. Each direction accepts a `Charge`, including {ref "assets-charge-for-blocks-and-tiers"}[block and tier prices]. Prices apply once per offset entry. A zero price makes a change free. Use a zero allowance to forbid it.

`minimumSlackCostWithin_le` proves that no feasible changes within the limits cost less, even with different owners. The returned number measures cost.

Use `repairSlack?` or `repairSlackWithin?` to get the changes in ticks alongside their prices. The example keeps the lower bound at one tick and raises the upper bound to two ticks at a cost of five points. Each row retains the original offset in `row.change.offset`. Unchanged and duplicate entries keep their input positions.

`r.repaired` contains the adjusted offsets. The last check tests the selected owners directly. Running `synchronize` again may find a different assignment. `repairSlackWithin_spec` proves that the selected owners satisfy the adjusted offsets. The changes stay within their limits, and the row costs sum to the minimum. The recorded timestamps stay fixed.

# Minimize the sum of timing changes
%%%
tag := "systems-minimize-the-sum-of-timing-changes"
%%%

Three identical sounds play at ticks 100, 101 and 102. Each rule must own one sound. The offsets form a cycle, so at least one bound has to change.

Import `Gamelib.Presentation.Attribution.Cost`, `Gamelib.Presentation.Attribution.Slack`.

```lean
namespace SystemsExamples.MinimizeTheSumOfTimingChanges
open Gamelib

def sound : CueRule Unit String String :=
  ⟨⟨100,()⟩,"audio",["ping"],⟨0,5,by decide⟩,⟨1,1,by decide⟩⟩

def plan : CuePlan Unit String String :=
  ⟨⟨[("ping",["audio"])]⟩,[sound,sound,sound]⟩

def trace : Timeline Nat (Cue Unit String String) :=
  [100,101,102].map fun t => ⟨t,(),"audio","ping"⟩

def cycle : List CuePlan.Offset :=
  [⟨0,1,⟨1,2,by decide⟩⟩,⟨1,2,⟨1,2,by decide⟩⟩,⟨2,0,⟨1,2,by decide⟩⟩]

#guard plan.minimumSlackCost (fun _ => {}) 105 trace cycle == some (3,[0,1,2])
#guard plan.minimumSlack 105 trace cycle == some 2

def limits : List CuePlan.OffsetBudget := cycle.map fun o => ⟨o,2,2⟩
#guard (plan.minimumSlackCostWithin (fun _ => {}) 105 trace limits).map Prod.fst == some 4
end SystemsExamples.MinimizeTheSumOfTimingChanges
```

With owners `[0,1,2]`, the last offset needs a lower bound of −2 instead of 1. Moving that endpoint by three ticks minimizes the sum. Capping each change at two ticks rules out this assignment. Owners `[0,2,1]` need two changes of two ticks each.

The default prices `fun _ => {}` charge one per tick. Both searches then return the sum of the changes and one owner per recorded cue. `CuePlan.slackCost` adds the early and late changes from `Offset.required` once per offset entry, including duplicates. Multiple occurrences of a cue affect the required bounds without multiplying the cost. Use {ref "systems-price-early-and-late-responses-separately"}[`repairAtMinimumSlack?`] with unit prices to minimize the sum among assignments with the smallest maximum change.

`minimumSlackCostWithin_le` proves that every feasible adjustment within budget costs at least the returned total, even if it uses different owners. A result of `none` indicates invalid input or no feasible assignment. Unrestricted changes still preserve count limits and individual response windows.

The two searches use the timing changes already forced by the assigned cues as a lower bound. `CuePlan.slackCost_mono` proves that assigning more cues cannot reduce this cost. Once the bound reaches the best complete cost, the search skips the remaining choices for that prefix. For example, suppose the first two cues already require one tick of slack and a complete assignment costs one tick. Then other owners of later cues cannot improve it.

For a custom cost, use `Matching.minimizePairs link cost`. It returns `some (owners,cost)` for the first least-cost assignment in candidate order. The search filters incompatible choices and prunes branches with impossible counts. It may still visit exponentially many assignments. Use `solvePairs` when any feasible assignment will do.

If you have a lower bound on the cost of completing a prefix, pass it to `Matching.minimizePairsWith`. The proof must cover every suffix. Both functions receive owners in recording order. Here each item assigned to bin 1 costs one point.

Import `Gamelib.Verification.Matching.Pairs`, `Gamelib.Verification.Matching.Minimum`.

```lean
namespace SystemsExamples.MinimizeTheSumOfTimingChanges2
open Gamelib

def bins : Matching :=
  ⟨[[1,0],[1,0],[1,0]],[⟨0,2,by decide⟩,⟨0,3,by decide⟩]⟩

def cost (xs : List Nat) := xs.count 1

#guard bins.solveCounts?.any fun owners => bins.accepts owners
#guard bins.minimizePairsWith (fun _ _ => true) cost cost (by
  intro pre rest
  simp [cost,List.count_append]) == some ([1,0,0],1)
end SystemsExamples.MinimizeTheSumOfTimingChanges2
```

Use `solveCounts?` to find any allocation that meets the counts. Here bin 0 holds at most two of the three items, so at least one must use bin 1. The minimum-cost result uses bin 1 exactly once.

# Check a playback log
%%%
tag := "systems-check-a-playback-log"
%%%

Use `Playback.transition before after cues` to generate stops, starts and one-shot commands from two lists of persistent tracks. `Playback.run_transition` proves that duplicate-free lists produce the requested final tracks even if the initial tracks appear in a different order.

Use `Playback.run` to find the first repeated start or inactive stop. Event positions start at 1 and count one-shot cues. Use `Playback.audit` when you also know which tracks should remain active. It rejects duplicate initial tracks before reading the log and duplicate target tracks after a successful run.

Import `Gamelib.Presentation.Playback`.

```lean
namespace SystemsExamples.CheckAPlaybackLog
open Gamelib

def rain : Track String Nat := ⟨"particles", 7⟩
def wind : Track String Nat := ⟨"music", 8⟩
def chime : Track String Nat := ⟨"sound", 9⟩

#guard Playback.audit [rain, wind] [wind] [.once chime] ==
  some (.mismatch [] [rain])
#guard Playback.audit [rain, wind] [wind] [.once chime, .stop rain] == none
#guard Playback.audit [rain] [] [.stop rain, .once chime, .stop rain] ==
  some (.inactive 3 rain)
end SystemsExamples.CheckAPlaybackLog
```

`.mismatch missing unexpected` lists missing tracks in target order and unexpected tracks in playback order, with the newest starts first. `Playback.audit_iff` proves that an audit passes exactly when the run succeeds and its result is a permutation of the target. One-shot cues leave persistent tracks unchanged. Import `Gamelib.Presentation.Lifecycle` to use `Presentation.contract` to check the catalog, exact command order and required cues at each step.

Given unique initial tracks, `Presentation.monitor_audit` proves that a trace accepted by `System.monitor` with the presentation contract passes the playback audit. If that contract holds for every step, `Presentation.contract_replay` covers every successful replay.

# Measure peak load during playback
%%%
tag := "systems-measure-peak-load-during-playback"
%%%

Two music changes can leave the same track playing but need different numbers of voices. Assign each track a cost. Use zero for channels outside the budget.

Import `Gamelib.Presentation.Playback`.

```lean
namespace SystemsExamples.MeasurePeakLoadDuringPlayback
open Gamelib

def oldTheme : Track String Nat := ⟨"music", 1⟩
def newTheme : Track String Nat := ⟨"music", 2⟩
def voices (t : Track String Nat) := if t.channel == "music" then 1 else 0

#guard (Playback.peak voices [oldTheme] [.start newTheme, .stop oldTheme]).toOption ==
  some ⟨1, 2⟩
#guard (Playback.peak voices [oldTheme] [.stop oldTheme, .start newTheme]).toOption ==
  some ⟨0, 1⟩
end SystemsExamples.MeasurePeakLoadDuringPlayback
```

`Playback.peak` returns the first index with the highest load. Index 0 measures the initial tracks. Later indices count commands. The first log needs two voices at command 1. The second needs only one. An invalid command anywhere in the log returns the same error as `Playback.run`.

A one-shot cue adds its cost only at its own command, even if the same track is already playing. For clips with start and end times, use {ref "audio-limit-overlapping-sounds-and-effects"}[Capacity.peak].

`Playback.peak_sound` proves the reported index reaches the maximum first. `Playback.peak_le_iff` proves that comparing the peak with a budget covers every prefix, including the empty one.

# Find the heaviest reachable transition
%%%
tag := "systems-find-the-heaviest-reachable-transition"
%%%

Use `System.stepPeak` when two actions can leave the game in the same state but consume different resources. Give it an initial measurement, a function of the source state, action and actual output, the available inputs and an action limit. The limit includes the action being measured.

In this scene, input `true` briefly plays a second track. Both inputs leave the original track playing. Checking just the final state would count one voice every time.

Import `Gamelib.Presentation.Lifecycle`, `Gamelib.Verification.Branch.Peak`.

```lean
namespace SystemsExamples.FindTheHeaviestReachableTransition
open Gamelib

def theme : Track String Nat := ⟨"music", 1⟩
def layer : Track String Nat := ⟨"music", 2⟩
def scene : Presentation Unit Bool String Nat where
  catalog := ⟨[(1, ["music"]), (2, ["music"])]⟩
  active := fun _ => [theme]

def game : Gamelib.System Unit Bool (Playback String Nat) where
  initial := ()
  step _ extra := some ⟨(), if extra then [.start layer, .stop layer] else []⟩

def voices (t : Track String Nat) := if t.channel == "music" then 1 else 0
def search := game.stepPeak (scene.stateLoad voices game.initial) (scene.stepLoad voices)

#guard search [false, true] 0 == .throughLimit (.valid 1) []
#guard search [false, true] 1 == .exact (.valid 2) [true]
#guard search [false] 1 == .exact (.valid 1) []

private def checkResult1 : Bool :=
  match search [false, true] 1 with
    | .exact _ path =>
      match scene.explainLoad game voices path with
      | some (.ok snap) =>
        snap.peak == ⟨1, 2⟩ && snap.active == [layer, theme] &&
          snap.command == some (.start layer)
      | _ => false
    | _ => false
#guard checkResult1
end SystemsExamples.FindTheHeaviestReachableTransition
```

`Presentation.stepLoad` checks the emitted commands against the persistent tracks at both ends. A playback error or a mismatch scores `.invalid`, which outranks every numeric load. Pass the witness path to `Presentation.explainLoad`. It inspects the last transition of an accepted path. An empty path checks the initial tracks.

- `some (.ok snap)` gives the earliest peak within that transition, its persistent tracks and the command at that index. A one-shot cue contributes to the load through `snap.command`. It leaves `snap.active` unchanged. Index 0 has no command.
- `some (.error issue)` gives the playback error from `Playback.audit`.
- `none` means the game rejected an input on the path.

Use `Playback.explain` directly for a supplied log and `Presentation.contract` for catalog bindings and exact cue order. For other transition scores, `System.inspectLast` runs the setup without retaining its signals. `System.stepScore_iff_inspectLast` connects the result to the search score for paths over the supplied actions.

The search keeps a separate entry for each reachable pair of game state and last score. Choose a total order for the scores. `System.stepPeak_sound` proves that the reported path is a shortest witness. An `.exact` result bounds every accepted path over the supplied inputs. A `.throughLimit` result bounds paths up to the limit. An `.invalidCertificate` result gives no bound.

If the inputs cover all enabled actions at reachable states, `System.stepPeak_le` extends an exact bound to every reachable transition. For playback, `Playback.load_le_iff` turns a numeric bound into a successful audit and a bound on every command prefix.
