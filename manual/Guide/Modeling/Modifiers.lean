import VersoManual
import Gamelib.Core.ConditionalModifier
import Gamelib.Core.IndexedSearch
import Gamelib.Core.Modifier.Endpoints
import Gamelib.Core.Modifier.Tuning
import Gamelib.Core.ModifierFrontier
import Gamelib.Core.NatRange
import Gamelib.Core.Probability
import Gamelib.Core.Probability.Expectation
import Gamelib.Simulation.Policy
import Gamelib.Tactic.Core
import Gamelib.Tactic.Space
import Gamelib.Time.BoundedRate
import Gamelib.Time.BoundedRate.Basic
import Gamelib.Time.Schedule.Distinct
import Gamelib.Time.Schedule.Streak
import Gamelib.Time.Schedule.Window
import Gamelib.Time.TimedModifier.Admission
import Gamelib.Time.TimedModifier.Audit
import Gamelib.Time.TimedModifier.Limits
import Gamelib.Time.TimedModifier.Selection
import Gamelib.Time.TimedModifier.Stats

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Stats, modifiers and resource limits" =>

# Combine stat modifiers
%%%
tag := "modeling-combine-stat-modifiers"
%%%

A runner starts at 8 cells per second. Equipment can add 4, terrain changes the result by a factor of 3/4 or 3/2, and a final speed cap limits movement to 16. The fastest combination reaches 18 before the cap. Its trace shows where the extra speed is lost.

Import `Gamelib.Core.Modifier.Tuning`.

```lean
namespace ModelingExamples.CombineStatModifiers
open Gamelib

inductive Effect where
  | plain | boots | mud | downhill | cap
  deriving DecidableEq

def speed : Tuning := ⟨"speed","cells/s",0,8,16⟩
def options : List (Modifier.Stage Effect) :=
  [[⟨.plain,[]⟩, ⟨.boots,[.add 4]⟩],
   [⟨.mud,[.multiply (3/4)]⟩, ⟨.downhill,[.multiply (3/2)]⟩]]

def capped := options ++ [[⟨.cap,[.atMost 16]⟩]]

#guard !speed.validWith options
#guard speed.validWith capped
private def checkResult1 : Bool :=
  match Modifier.bounds speed.initial capped with
    | none => false
    | some b =>
      b.low.value == 6 && b.high.value == 16 &&
      b.high.trace.map (fun x => (x.1.id,x.2)) == [(.boots,12),(.downhill,18),(.cap,16)]
#guard checkResult1
end ModelingExamples.CombineStatModifiers
```

`Modifier.run` applies a list of changes from left to right. Use `add`, `multiply`, `set`, `atLeast` and `atMost` for exact rational arithmetic. Place `round .down` or `round .up` at the point where the design requires a floor or ceiling. For example, rounding −1.5 down gives −2.

Each stage selects one alternative independently. Put mutually exclusive options in the same stage. Use an empty change list for an optional effect and a single choice for a mandatory step. To keep several changes together, put them in one choice. An empty stage makes the table infeasible. With no stages, the only result is the base value.

`Modifier.bounds` keeps two attainable results per stage. Each choice preserves or reverses order, so applying it to both endpoints suffices even for negative multipliers. `bounds_spec` proves both extremes occur in `Modifier.outcomes` and enclose every outcome. Intermediate values can be unreachable. Use `outcomes` to enumerate small tables and `outcomes_trace` to verify each step of a returned path.

`Tuning.validWith_iff` checks the base and every final result against the inclusive limits and requires a choice at every stage. Temporary values may exceed the limits, as the speed of 18 does here.

# Find when three events earn a bonus
%%%
tag := "modeling-event-burst"
%%%

Award a bonus for three hits less than six ticks apart from first to last.
Pass the width, required count and hit times to {name Gamelib.Window.firstBurst?}`Window.firstBurst?`.
The function sorts the times and counts hits at the same tick separately.

Import `Gamelib.Time.Schedule.Window`.

```lean
open Gamelib

#guard Window.firstBurst? 6 3 [9,3,8] == none
#guard Window.firstBurst? 6 3 [9,3,8,8] == some 8
#guard Window.firstBurst? 1 2 [7,7] == some 7
#guard Window.firstBurst? 0 2 [7,7] == none
#guard Window.firstBurst? 6 0 [7] == none
```

Ticks 3 and 9 are exactly six ticks apart. The first check excludes this pair.
In the second check, the two hits at tick 8 complete the count with the hit
at tick 3. A zero width or count gives no result.

Use {name Gamelib.Window.firstBurst?_eq_some}`Window.firstBurst?_eq_some`
to prove that a result is the earliest qualifying tick. Use
{name Gamelib.Window.firstBurst?_by}`Window.firstBurst?_by` when you only
need to know if the count reaches the target by a deadline.

# Count consecutive hits before a deadline
%%%
tag := "modeling-timed-streak"
%%%

Award a bonus for ten consecutive parries in one minute or less.
Use one tick per second. The first and last parry can be 60 ticks apart.
Pass a width of 61 to include both endpoints.

Import `Gamelib.Time.Schedule.Streak`.

```lean
namespace ModelingExamples.TimedStreak
open Gamelib

def opening := (List.range 9).map (fun i => (i * 7,true))
def success := opening ++ [(60,true)]

#guard Window.firstStreak? 61 10 success == some 60
#guard Window.firstStreak? 61 10 (opening ++ [(61,true)]) == none
#guard Window.firstStreak? 61 10 ((27,false) :: success) == none
#guard Window.firstStreak? 1 2 [(5,true),(5,false),(5,true)] == none
#guard Window.firstStreak? 1 2 [(5,true),(5,true),(5,false)] == some 5
end ModelingExamples.TimedStreak
```

{name Gamelib.Window.streakTicks}`Window.streakTicks` sorts attempts by tick.
It preserves the order of attempts at the same tick. Each miss starts a new run.
{name Gamelib.Window.firstStreak?}`Window.firstStreak?` checks the width within each run.
It returns the earliest qualifying tick. A zero count or width gives no result.

Use {name Gamelib.Window.firstStreak?_by}`Window.firstStreak?_by` for an inclusive deadline.
Use {name Gamelib.Window.firstStreak?_eq_some}`Window.firstStreak?_eq_some` to show that every run falls short at earlier ticks.

# Count different actions in a rolling window
%%%
tag := "modeling-distinct-burst"
%%%

Award a bonus for two different actions in three ticks.
Pass pairs of ticks and action names to {name Gamelib.Window.firstDistinctBurst?}`Window.firstDistinctBurst?`.
The current tick counts. Each name counts once, even if the player repeats it.

Import `Gamelib.Time.Schedule.Distinct`.

```lean
open Gamelib

#guard Window.firstDistinctBurst? 3 2 [(5,"dash"),(6,"dash")] == none
#guard Window.firstDistinctBurst? 3 2 [(5,"dash"),(8,"jump")] == none
#guard Window.firstDistinctBurst? 3 2 [(8,"jump"),(5,"dash"),(6,"dash")] == some 8
```

At tick 8, the window covers ticks 6 through 8.
The dash at tick 5 has expired. The dash at tick 6 still counts.
Use {name Gamelib.Window.firstDistinctBurst?_first}`Window.firstDistinctBurst?_first`
to prove that a result is the first qualifying tick or that no tick qualifies.

If each effect has its own duration, use
{name Gamelib.Window.firstDistinctOverlap?}`Window.firstDistinctOverlap?`.
Supply a half-open window and a label for each effect.

Continue in the same file.

```lean
def effects : List (Window × String) :=
  [({start := 7, stop := 9},"shield"),
   ({start := 1, stop := 8},"speed"),
   ({start := 3, stop := 4},"speed")]

#guard Window.firstDistinctOverlap? 2 effects == some 7
#guard Window.firstDistinctOverlap? 3 effects == none
```

The two speed effects count once. The shorter effect does not cancel the longer one.
The shield and speed effects first overlap at tick 7.
Use {name Gamelib.Window.firstDistinctOverlap?_first}`Window.firstDistinctOverlap?_first`
for the first-tick guarantee. Both searches return `none` for a zero count.

# Hold two controls with the same players
%%%
tag := "modeling-distinct-hold"
%%%

Two players must hold a gate open for four ticks.
Pass each control interval and its player ID to
{name Gamelib.Window.firstDistinctHold?}`Window.firstDistinctHold?`.
Supply the duration first and the number of players second.

Import `Gamelib.Time.Schedule.Distinct`.

```lean
open Gamelib

def gateHolds : List (Window × String) :=
  [({start := 2, stop := 6},"A"), ({start := 2, stop := 4},"B")]

#guard Window.firstDistinctHold? 4 2 (({start := 4, stop := 6},"B") :: gateHolds) == some 2
#guard Window.firstDistinctHold? 4 2 (({start := 4, stop := 6},"C") :: gateHolds) == none
#guard Window.firstDistinctHold? 4 2 (({start := 5, stop := 6},"B") :: gateHolds) == none
```

In the first check, A and B hold the gate from tick 2 through tick 5.
The result gives the start tick. Adjacent or overlapping intervals for B form one hold.
In the second check, C replaces B. In the third check, B misses tick 4.
Both attempts fail. If each release must end the hold, use a separate ID per grip.
This counts grips. It counts players only if each player has at most one active grip.

Zero duration or zero players gives `none`.
{name Gamelib.Window.firstDistinctHold?_first}`Window.firstDistinctHold?_first`
proves that the result is the earliest valid start or that no start qualifies.

# Pick a spawn tick around other events
%%%
tag := "modeling-spawn-tick"
%%%

A festival merchant can appear on ticks 10 through 16. The opening cutscene blocks ticks 10 and 11. Each of two stage lights costs one point of visual overlap while active. A fireworks burst costs four points and a parade costs three. Choose the earliest allowed tick with the lowest total cost.

Import `Gamelib.Core.NatRange`, `Gamelib.Core.IndexedSearch`, `Gamelib.Time.Schedule.Window`.

```lean
namespace ModelingExamples.SpawnTick
open Gamelib

def schedule : List (Window × Option Nat) :=
  [(⟨10,12,by decide⟩, none),
   (⟨11,16,by decide⟩, some 1),
   (⟨12,13,by decide⟩, some 4),
   (⟨11,16,by decide⟩, some 1),
   (⟨15,17,by decide⟩, some 3)]

def cost (tick : Nat) : Option Nat := do
  let active := schedule.filter fun row => row.1.active tick
  let penalties ← active.mapM Prod.snd
  return penalties.sum

def spawn := NatRange.minCost? cost 10 7
def overlaps := spawn.map fun tick => indicesWhere (fun row => row.1.active tick) schedule

#guard (List.range' 10 7).map cost == [none, none, some 6, some 2, some 2, some 5, some 3]
#guard spawn == some 13
#guard overlaps == some [1,3]
#guard NatRange.minCost? cost 10 2 == none

end ModelingExamples.SpawnTick
```

The fireworks end at tick 13. Both lights remain active at ticks 13 and 14. By {name Gamelib.NatRange.minCost_spec}`NatRange.minCost_spec`, the earlier tick wins the tie. The last check restricts the search to the cutscene, so no tick qualifies.

Use {name Gamelib.indicesWhere}`indicesWhere` on the original schedule to identify the two lights. Their windows and costs match, but each keeps its own zero-based row number.

# Schedule temporary stat changes
%%%
tag := "modeling-schedule-temporary-stat-changes"
%%%

A runner starts at speed 8. A bonus adds 2 for ten ticks. At tick 3, a shorter bonus replaces it and doubles the base speed. When the replacement ends at tick 5, speed returns to 8.

Import `Gamelib.Time.TimedModifier.Admission`, `Gamelib.Time.TimedModifier.Stats`.

```lean
namespace ModelingExamples.ScheduleTemporaryStatChanges
open Gamelib Gamelib.TimedEffect

def bonuses : List (TimedEffect String (List Modifier)) :=
  [⟨"pace", { start := 0, stop := 10 }, [.add 2]⟩,
   ⟨"pace", { start := 3, stop := 5 }, [.multiply 2]⟩]

def pace := compile (fun _ => .replace) bonuses

#guard value pace 8 2 == 10
#guard value pace 8 3 == 16
#guard value pace 8 5 == 8
#guard firstFailure? pace 8 (· ≥ 10) == some 5
#guard firstFailure? pace 8 (· ≤ 16) == none

def baseSpeeds : Interval Rat := ⟨7, 9, by decide⟩
#guard firstRangeFailure? pace baseSpeeds ⟨7, 16, by decide⟩ == some 3
#guard value pace 9 3 == 18
#guard valueInRange pace baseSpeeds ⟨7, 16, by decide⟩ 2
#guard !valueInRange pace baseSpeeds ⟨7, 16, by decide⟩ 3
#guard firstRangeFailure? pace baseSpeeds ⟨7, 18, by decide⟩ == none

example (allowed : Interval Rat) (deadline : Nat) :
    (firstRangeFailure? pace baseSpeeds allowed).any (· ≤ deadline) ↔
      ∃ t ≤ deadline, ∃ x, baseSpeeds.contains x ∧ ¬ allowed.contains (value pace x t) :=
  (firstRangeFailure_first pace baseSpeeds allowed).by_deadline deadline

#guard total pace 8 2 4 == 50
#guard uptime pace 8 (· ≥ 10) 8 == 5
end ModelingExamples.ScheduleTemporaryStatChanges
```

Choose a rule per key. Include the source in the key if two sources should act independently.

:::table +header
*
  * Rule
  * What happens at the start tick
*
  * `.stack`
  * Add the new effect alongside all active effects.
*
  * `.replace`
  * End all active effects with this key and append the new effect.
*
  * `.limit n`
  * Admit the effect if fewer than n effects with this key remain active. Drop any excess request permanently.
:::

Use one tick unit. Each window includes its start and excludes its stop. `compile` sorts by start time and preserves input order for ties. `value` applies the active lists in that order to the base. With `.stack`, the example would give 20 at tick 3 and 10 at tick 5. With `.limit 1`, the second request would never take effect.

Use `active` to inspect original requests. The booking's `slot` records its effective lifetime after replacements. `count_limit` proves the cap at every tick. `firstFailure_spec` proves that a returned tick is the earliest failure. `none` covers all ticks, including tick zero and the time after all effects expire. The check evaluates the stat at zero and at window boundaries. Its cost depends on the number of bookings and distinct boundaries.

For one tick, import `Gamelib.Time.TimedModifier.Value` and call `valueInRange plan bases allowed tick`. The check scans the plan once and evaluates the active effects at the endpoints. It skips the second evaluation when the first endpoint fails or both endpoints coincide. The theorem `valueInRange_iff` covers every rational base between them.

For base speeds from 7 through 9, the replacement doubles the fastest runner’s speed to 18 at tick 3. A cap of 16 passes for the original runner but fails for the group. `firstRangeFailure_spec` proves that one endpoint fails at the reported tick and every starting value passes at all earlier ticks. A result of `none` covers every rational starting value in the closed interval at every tick.

Use `firstRangeFailure_first` with `by_deadline` to check for a violation through an inclusive tick. In this example, tick 2 passes and tick 3 fails. For a single base, use `firstFailure_first`. Both deadlines use absolute ticks.

`Modifier.run_range_iff` justifies testing both endpoints even when a negative multiplier reverses their order. The check concerns the final stat at each tick. Rounding can leave gaps between attainable results.

The compiled implementation of `compile` groups consecutive expired bookings and unrestricted stacks. It keeps their output order and skips the group contents during later admission checks. Lean proves that this produces the same booking list as applying `admit` in order. When many limited or replaceable effects remain active together, compilation can still take quadratic time. This optimization applies to building the plan. A single `active` query scans the resulting bookings. The compiled versions of `total`, `uptime`, `firstFailure?` and `timeTo?` each reuse a {ref "transitions-query-one-calendar-at-many-ticks"}[booking index] across the boundaries they check.

For a rate in units per tick, use `total plan base start duration`. In the example, ticks 2 through 5 contribute 10 + 16 + 16 + 8 = 50 distance units. If speeds use units per second and the clock runs at 60 ticks per second, divide the sum by 60 to get distance. The sum keeps signed fractions. Use `uptime plan base ok stop` to count ticks in `[0, stop)` where the stat meets a condition.

`total_eq` and `uptime_eq` prove agreement with tick-by-tick evaluation. `total_split` lets you add adjacent intervals. For a rate derived from an arbitrary list of active tasks, use `Capacity.integralRatOn owner bookings start duration rate`. The rate function also receives the empty list during gaps.

# Explain a blocked or replaced effect
%%%
tag := "modeling-explain-a-blocked-or-replaced-effect"
%%%

Use `TimedEffect.audit` when several requests share a key. Each entry pairs the original zero-based input index with the decision at admission. The log follows start time and keeps input order for ties. In this example, request 1 starts first. Request 0 arrives while it still occupies the only slot. Request 2 arrives at the exact tick when request 1 expires.

Import `Gamelib.Time.TimedModifier.Audit`, `Gamelib.Time.TimedModifier.Stats`.

```lean
namespace ModelingExamples.ExplainABlockedOrReplacedEffect
open Gamelib Gamelib.TimedEffect

def boosts : List (TimedEffect String (List Modifier)) :=
  [⟨"pace", { start := 2, stop := 7 }, [.add 3]⟩,
   ⟨"pace", { start := 0, stop := 4 }, [.add 3]⟩,
   ⟨"pace", { start := 4, stop := 8 }, [.add 3]⟩]

def limited := audit (fun _ => .limit 1) boosts
#guard limited.entries == [(1,.accepted),(0,.blocked 1 [1]),(2,.accepted)]
#guard limited.decision? 0 == some (.blocked 1 [1])
#guard limited.decision? 3 == none
#guard limited.firstBlocked? == some (0,.blocked 1 [1])
#guard value (mapPlan Prod.snd limited.plan) 8 4 == 11

def refreshed := audit (fun _ => .replace) boosts
#guard refreshed.firstBlocked? == none
#guard refreshed.decision? 0 == some (.replaced [1])
#guard refreshed.entries == [(1,.accepted),(0,.replaced [1]),(2,.replaced [0])]
#guard refreshed.plan.map (fun b => (b.task.payload.1,b.slot.stop)) ==
  [(1,2),(0,4),(2,8)]

def windows := boosts.map (mapPayload fun _ => ())
#guard (audit (fun _ => .limit 1) windows).entries == limited.entries
end ModelingExamples.ExplainABlockedOrReplacedEffect
```

`.blocked n ids` lists the requests occupying the n slots. A zero limit blocks every request with an empty list of occupants. `.replaced ids` means the incoming request took effect and ended the listed requests. If two replacements start together, the earlier one can disappear from the plan while retaining its log entry.

`decision? 0` finds the first input even though it appears second in the log. For a report produced by `audit`, `audit_decision?_eq_none_iff` proves that a lookup fails exactly when the index is outside the input list. `firstBlocked?` returns the first blocked entry in admission order. It returns `none` when every request was accepted or replaced an earlier one. Both queries scan the log.

`audit_sources` proves that each input index occurs once. `audit_entry` relates each decision to the plan immediately before that request. `blocked_iff` and `replaced_iff` identify the active requests involved. Use `mapPlan Prod.snd` to strip the indices from the plan. `audit_plan` proves that this gives the same bookings as `compile`.

Use `mapPayload` to remove stat changes while keeping keys and windows. `audit_map` proves that every decision and source index stays the same. The active effects can still produce different stat values. For just the payload and index operations, import `Gamelib.Time.TimedModifier.Payload`. For large batches, import `Gamelib.Time.TimedModifier.Compilation` to enable the verified sweep for both `compile` and `audit`.

# Size a stack limit
%%%
tag := "modeling-size-a-stack-limit"
%%%

Count the original requests before any rejections. A plan compiled with two slots can show at most two active effects, even when three requests need a slot at once.

Import `Gamelib.Time.TimedModifier.Limits`.

```lean
namespace ModelingExamples.SizeAStackLimit
open Gamelib Gamelib.TimedEffect

def requests : List (TimedEffect String String) :=
  [⟨"light", { start := 3, stop := 6 }, "blue"⟩,
   ⟨"light", { start := 1, stop := 5 }, "amber"⟩,
   ⟨"sound", { start := 3, stop := 8 }, "bell"⟩,
   ⟨"light", { start := 3, stop := 4 }, "green"⟩,
   ⟨"light", { start := 4, stop := 5 }, "white"⟩]

def rules (n : Nat) (key : String) : Rule :=
  if key == "light" then .limit n else .replace

#guard requiredLimit requests "light" == 3
#guard peakTick requests "light" == 3
#guard peakSources requests "light" == [0,1,3]
#guard !(audit (rules 2) requests).noBlocks
#guard (audit (rules 3) requests).noBlocks

example (fits : requiredLimit requests "light" ≤ 3) (t : Nat) :
    count (compile (rules 3) requests) "light" t = demand requests "light" t :=
  (count_eq_demand_iff (rules 3) requests "light" 3 rfl).mpr fits t
end ModelingExamples.SizeAStackLimit
```

`count_le_demand` bounds the active count by the original demand for every policy. For a limited group, `count_eq_demand_iff` lets you check one peak to prove equality at every tick. Other groups can still reject requests. For a stacking group, use `count_stack` without a capacity check.

Three lights overlap at ticks 3 and 4. `peakTick` returns the first of those ticks. `peakSources` lists the original indices in input order. Green ends when white starts, so white can reuse its slot. An unused key has a required limit of zero, a peak tick of zero and no sources.

`peakSources_length` proves that the listed requests account for the required limit. `noBlocks_iff` proves that the audit has no rejections exactly when each key with a `.limit` rule has at least its required number of slots. A replacement can shorten an earlier effect even when `noBlocks` holds.

# Fit the most requests into a fixed number of slots
%%%
tag := "modeling-fit-the-most-requests-into-a-fixed-number-of-slots"
%%%

Use `TimedEffect.selectKey` when the full schedule is known and each completed request counts equally. A single long light effect occupies the only slot from tick 0 to tick 8. If you can omit it before playback, two shorter effects can share that slot.

Import `Gamelib.Time.TimedModifier.Selection`, `Gamelib.Time.TimedModifier.Audit`.

```lean
namespace ModelingExamples.FitTheMostRequestsIntoAFixedNumberOfSlots
open Gamelib Gamelib.TimedEffect

def lights : List (TimedEffect String String) :=
  [⟨"light", { start := 0, stop := 8 }, "long"⟩,
   ⟨"light", { start := 4, stop := 7 }, "late"⟩,
   ⟨"light", { start := 1, stop := 4 }, "early"⟩]

def selected := selectKey lights "light" 1

#guard (compile (fun _ => .limit 1) lights).length == 1
#guard selectSources lights "light" 1 == [1,2]
#guard selected.map (·.payload) == ["late","early"]
#guard selectSources lights "light" 2 == [0,1,2]
#guard (audit (fun _ => .limit 1) selected).noBlocks
end ModelingExamples.FitTheMostRequestsIntoAFixedNumberOfSlots
```

`compile` processes requests as they arrive and keeps the long effect. `selectKey` plans ahead for one key and returns the selected requests in original input order. Pass the result to `compile` to schedule them by start tick. With two slots all three lights fit. By `selectKey_eq_filter_iff`, the planner keeps every request for a key exactly when the limit covers its peak demand.

Use `selectSources` to distinguish duplicate requests. It counts from zero before filtering by key. `selectSources_lookup` proves that looking up those indices in the original list recovers the selected requests in order. Changing only the payloads leaves the indices unchanged (`selectSources_map`).

For any item type, `Window.select slot limit items` accepts a function from an item to its window. The planner considers starts in chronological order, breaking ties by input order. On overflow it discards the request that ends last. Among equal finishes it discards the most recently considered request. It returns the selected requests in input order with their windows intact.

With zero slots, compiled code immediately returns an empty list ({name Gamelib.Window.select_zero}`Window.select_zero`). With at least one slot per request, it returns the original list even if all windows overlap ({name Gamelib.Window.select_of_length_le}`Window.select_of_length_le`).

When requests outnumber the available slots, the planner scans active requests directly for pools of up to 32 slots. For larger pools, it groups requests by stop tick in a tree. Each branch stores a count so the planner can skip whole groups when counting active requests. A request that stops when another starts frees its slot in time. Both paths use the same eviction rule and return the same input positions.

`Window.select_optimal` proves that the result fits the limit and no feasible sublist contains more requests. `Window.select_finished` proves the same bound for completions by any deadline. For one key, use `selectKey_finished` with a sublist of that key's requests and a bound on its `requiredLimit`. A request counts as complete at its stop tick. For a single slot with different values per request, see {ref "audio-schedule-uninterrupted-clips-on-one-channel"}[weighted playback].

# Find the first time a total reaches a target
%%%
tag := "modeling-find-the-first-time-a-total-reaches-a-target"
%%%

A meter gains 5/2 units per tick from tick 3 through tick 4. It then loses 9 per tick for three ticks. The meter starts at zero and permits negative balances.

Import `Gamelib.Time.TimedModifier.Admission`, `Gamelib.Time.TimedModifier.Stats`.

```lean
namespace ModelingExamples.FindTheFirstTimeATotalReachesATarget
open Gamelib Gamelib.TimedEffect

def changes : List (TimedEffect Unit (List Modifier)) :=
  [⟨(), { start := 3, stop := 5 }, [.set (5/2)]⟩,
   ⟨(), { start := 5, stop := 8 }, [.set (-9)]⟩]

def meter := compile (fun _ => .stack) changes

#guard timeTo? meter 0 3 5 == some 2
#guard timeTo? meter 0 3 (51/10) == none
#guard total meter 0 3 5 == -22
#guard (timeTo? meter 0 3 5).any (· ≤ 5)

example (bound : Nat) :
    (timeTo? meter 0 3 5).any (· ≤ bound) ↔
      ∃ d ≤ bound, 5 ≤ total meter 0 3 d :=
  (timeTo_first meter 0 3 5).by_deadline bound
end ModelingExamples.FindTheFirstTimeATotalReachesATarget
```

`timeTo? plan base start goal` returns *elapsed ticks*. Starting at tick 3, the meter reaches 5 after two ticks, at tick 5. At tick 8 the total is −22. Use `(timeTo_first meter 0 3 5).by_deadline` to check whether the total reached 5 at any point up to and including the deadline. Measure the deadline in ticks from the start. The base rate resumes after the last effect. For a nonzero starting balance, subtract it from the goal. A target of zero or less takes zero ticks.

`timeTo_spec` proves that the returned duration reaches the target and every shorter duration falls below it. A result of `none` rules out every finite duration. The search checks rate changes in time order and rounds the required duration up within a positive-rate interval. For a rate computed from active bookings, use `Capacity.firstTotal? owner bookings rate start goal`.

# Keep a resource within its limits
%%%
tag := "modeling-keep-a-resource-within-its-limits"
%%%

For a fixed rate, call `advance` to get the level after a delay or `waitFor` to find the first tick that meets a threshold. At 2/3 of a point per tick, stamina needs three ticks to rise from 8 to 10. The cap makes 11 unreachable.

Import `Gamelib.Time.BoundedRate.Basic`.

```lean
namespace ModelingExamples.FixedRecovery
open Gamelib

def stamina : Tuning := ⟨"stamina","points",0,8,10⟩
def initial := stamina.initialLevel (by decide)

#guard initial.waitFor (2/3) (.atLeast 10) == some 3
#guard initial.waitFor (2/3) (.atLeast 11) == none
#guard initial.waitFor (-1) (.atMost 8) == some 0
#guard (initial.advance (2/3) 4).val == 10
end ModelingExamples.FixedRecovery
```

For a changing rate, apply each update to the level left by the previous one. Stamina starts at 8 and caps at 10. Five ticks of recovery at 3 per tick fill the meter. The next tick costs 4 and leaves 6. The meter discards recovery above 10.

Import `Gamelib.Time.BoundedRate`, `Gamelib.Time.TimedModifier.Admission`.

```lean
namespace ModelingExamples.KeepAResourceWithinItsLimits
open Gamelib Gamelib.TimedEffect

def stamina : Tuning := ⟨"stamina", "points", 0, 8, 10⟩
def initial := stamina.initialLevel (by decide)

def rates : List (TimedEffect Unit (List Modifier)) :=
  [⟨(), { start := 0, stop := 5 }, [.set 3]⟩,
   ⟨(), { start := 5, stop := 10 }, [.set (-4)]⟩]

def schedule := compile (fun _ => .stack) rates
def afterSix := balance schedule (1/3) initial 0 6

#guard afterSix.val == 6
#guard (balance schedule (1/3) afterSix 6 4).val == 0
#guard (balance schedule (1/3) initial 0 11).val == 1/3
#guard timeToLevel? schedule (1/3) initial 0 (.atMost 0) == some 8
#guard timeToLevel? schedule (1/3) afterSix 6 (.atMost 0) == some 2
#guard timeToLevel? schedule (1/3) initial 0 (.atLeast 11) == none

example (bound : Nat) :
    (timeToLevel? schedule (1/3) initial 0 (.atMost 0)).any (· ≤ bound) ↔
      ∃ d ≤ bound, (balance schedule (1/3) initial 0 d).val ≤ 0 :=
  (timeToLevel_spec schedule (1/3) initial 0 (.atMost 0)).by_deadline bound
end ModelingExamples.KeepAResourceWithinItsLimits
```

Pass the base rate, starting level, start tick and duration to `balance` after the plan. Modifiers change the rate. Each tick adds that rate to the level and discards any excess at either limit. The base rate resumes at tick 10. Use `total` and `timeTo?` for totals that carry the full surplus or deficit forward.

Use `timeToLevel?` with `.atLeast` for recovery or `.atMost` for depletion. Both include equality. Stamina reaches zero at tick 8. From the saved level at tick 6, that takes two more ticks. A condition that already holds takes zero ticks. The result is `none` if the threshold stays out of reach, even after the last effect ends. The deadline check above includes a crossing followed by recovery.

A `Tuning.Level` contains the value and a proof that it lies within the row's limits. `initialLevel` requires a valid row. For fractional literals, `by decide +kernel` can discharge the validity check. `balance_eq` proves agreement with per-tick updates. `balance_add` proves that resuming from a saved level at the next tick gives the same result as one continuous calculation.

For other state types, `Capacity.foldSpans` passes the current state, active tasks and elapsed ticks to an update function. `foldSpans_eq` requires two laws. A zero-length update preserves the state. An update of length d + 1 must equal an update of length d followed by one tick with the same tasks.

To search for a condition on a custom state, pass the same update function and a solver to `Capacity.firstState?`. The solver returns the first elapsed tick count assuming the current tasks stay active indefinitely. The search accepts a hit through the end of the current interval. For a later hit, it advances the state to the next boundary and asks the solver again. `firstState_spec` requires the two update laws and a `Capacity.FirstAt` proof for the solver.

# Restrict modifier combinations
%%%
tag := "modeling-restrict-modifier-combinations"
%%%

Use `Modifier.Policy` when an earlier choice changes which later effects are available. A runner can choose light shoes for a speed bonus of 2 or skates for a bonus of 1. Only skates unlock the glide multiplier. The fastest allowed result is 18. Combining light shoes with glide would give 20, but the policy rejects that path.

Import `Gamelib.Core.Modifier.Tuning`.

```lean
namespace ModelingExamples.RestrictModifierCombinations
open Gamelib Gamelib.Modifier

inductive Effect where
  | shoes | skates | stride | glide
  deriving DecidableEq

def stages : List (Stage Effect) :=
  [[⟨.shoes,[.add 2]⟩, ⟨.skates,[.add 1]⟩],
   [⟨.stride,[]⟩, ⟨.glide,[.multiply 2]⟩]]

def terrain : Policy Bool Effect where
  initial := false
  next skating choice := match choice.id with
    | .shoes => some false
    | .skates => some true
    | .stride => some skating
    | .glide => if skating then some true else none

def speed : Tuning := ⟨"speed","cells/s",0,8,18⟩
#guard !speed.validWith stages
#guard speed.validUnder terrain stages
private def checkResult1 : Bool :=
  match terrain.bounds 8 stages with
    | none => false
    | some b => b.high.value == 18 && b.high.trace.map (·.1.id) == [.skates,.glide]
#guard checkResult1
end ModelingExamples.RestrictModifierCombinations
```

`next` returns the next state or `none` to reject a choice. Set `accept` to require a final state. By default all final states qualify. `finish?` replays a trace and returns its state before the final check. `permits` also checks `accept`.

The search keeps attainable low and high values for each reachable state. The state needs decidable equality and a hash function. Include every fact that affects later choices in the state. The policy sees each choice and its changes, with no direct access to the running stat. Keeping a separate state for every history can still require exponentially many states.

`Policy.bounds_spec` proves the extrema agree with enumerating all permitted paths. If several paths tie, the search returns one witness for each extreme. `Tuning.validUnder` requires a valid base, at least one permitted path and every permitted final value in range.

# Share a budget across stages
%%%
tag := "modeling-share-a-budget-across-stages"
%%%

The two upgrades below cost two points each. With three points the player can buy either upgrade. Spending on the multiplier gives the highest value of 16.

Import `Gamelib.Core.Modifier.Endpoints`.

```lean
namespace ModelingExamples.ShareABudgetAcrossStages
open Gamelib.Modifier

inductive Upgrade where
  | skip | boost | double
  deriving DecidableEq

def upgrades : List (Stage Upgrade) :=
  [[⟨.skip,[]⟩, ⟨.boost,[.add 4]⟩], [⟨.skip,[]⟩, ⟨.double,[.multiply 2]⟩]]

def points := Policy.budget 3 fun c : Choice Upgrade => if c.id == .skip then 0 else 2
private def checkResult1 : Bool :=
  match points.bounds 8 upgrades with
    | none => false
    | some b => b.low.value == 8 && b.high.value == 16 && points.finish? b.high == some 1
#guard checkResult1

def spendAll := { points with accept := fun left => left == 0 }
#guard (spendAll.bounds 8 upgrades).isNone
end ModelingExamples.ShareABudgetAcrossStages
```

`Policy.budget_permits` proves that the default budget policy permits exactly those traces whose total cost fits the cap. Replacing `accept` above requires exact spending, so no path qualifies.

# Trigger a modifier at a stat threshold
%%%
tag := "modeling-trigger-a-modifier-at-a-stat-threshold"
%%%

A runner can enter a boost zone at speed 4, 6 or 8. Only speeds from 5 through 7 unlock a triple-speed boost. The fastest exit comes from the middle entry speed. Keeping only the lowest and highest entry speeds would lose this path.

Import `Gamelib.Core.ConditionalModifier`.

```lean
namespace ModelingExamples.TriggerAModifierAtAStatThreshold
open Gamelib Gamelib.Modifier

inductive Move where
  | slow | steady | fast | coast | boost
  deriving DecidableEq

def route : List (Stage Move) :=
  [[⟨.slow,[.set 4]⟩, ⟨.steady,[.set 6]⟩, ⟨.fast,[.set 8]⟩],
   [⟨.coast,[]⟩, ⟨.boost,[.multiply 3]⟩]]

def zone : Conditional Unit Move := Conditional.onValue fun before c after =>
  after ≤ 20 && (c.id != .boost || (5 ≤ before && before ≤ 7))

#guard zone.validFor ⟨"speed","cells/s",0,4,18⟩ route
#guard (zone.least? 4 route (· == 7)).isNone
#guard (zone.least? 4 route (· ≥ 7)).map (·.value) == some 8
private def checkResult1 : Bool :=
  match zone.bounds 4 route with
    | none => false
    | some b => b.low.value == 4 && b.high.value == 18 &&
      b.high.trace.map (·.1.id) == [.steady,.boost]
#guard checkResult1
end ModelingExamples.TriggerAModifierAtAStatThreshold
```

`Conditional.onValue` receives the stat before a choice, the choice itself and the stat after all its changes. A failed test removes that path. Include an alternative with no changes if the player can continue without the bonus. Split changes into separate stages to test a value between them.

Use `policy.condition test` to add the same checks to a budget or equipment policy. `Policy.condition_permits` proves that each permitted trace passes both the original policy and every transition test. For rules that update state based on the new value, define `Conditional.next` directly. `Conditional.accept` can inspect both the final state and final value.

`Conditional.bounds_spec` proves that both extrema are reachable and enclose all permitted outcomes. `least_spec` proves that `least?` returns a minimum satisfying the test, or `none` when no path satisfies it. `validFor` checks the base, requires a permitted path and checks all permitted final values against the tuning range.

The search groups paths by state and exact rational value. The number of distinct pairs can grow exponentially. Use {ref "modeling-restrict-modifier-combinations"}[ordinary policies] when the rule only needs the state.

# Compare stats on the same equipment choices
%%%
tag := "modeling-compare-stats-on-the-same-equipment-choices"
%%%

A runner can keep their current shoes at speed 8 for free. They can also spend 3 points to reach speed 12 or 5 points to reach speed 10. The last option costs more and runs slower than the 3-point upgrade. The fastest and cheapest options come from different choices.

Import `Gamelib.Core.ModifierFrontier`.

```lean
namespace ModelingExamples.CompareStatsOnTheSameEquipmentChoices
open Gamelib Gamelib.Modifier

inductive Shoes where
  | current | light | heavy
  deriving DecidableEq

def shoes : List (Stage Shoes) :=
  [[⟨.current,[]⟩, ⟨.light,[.add 4]⟩, ⟨.heavy,[.add 2]⟩]]

def cost (c : Choice Shoes) : List Modifier := match c.id with
  | .current => []
  | .light => [.add 3]
  | .heavy => [.add 5]

def options := Policy.unrestricted.tradeoffs .maximize .minimize 8 0 cost shoes
#guard options.length == 2
private def checkResult1 : Bool :=
  options.any fun (price,r) => price == 0 && r.value == 8
#guard checkResult1
private def checkResult2 : Bool :=
  options.any fun (price,r) => price == 3 && r.value == 12
#guard checkResult2
private def checkResult3 : Bool :=
  options.all fun (price,r) => price == r.stat 0 cost
#guard checkResult3
end ModelingExamples.CompareStatsOnTheSameEquipmentChoices
```

`tradeoffs` takes the preferred directions for the primary and secondary stats and their two starting values. It also takes a function giving the secondary changes for each choice, and the stages. Each returned pair contains the secondary value and the primary result. Inspect `r.trace` to see the choices and primary values. `r.stat` replays the same choices for another stat.

The Pareto frontier keeps options for which no permitted choice improves one stat without worsening the other. Equivalent pairs share one witness. The order and the witness chosen for a tie are unspecified. `tradeoffs_sound` proves that each pair is attainable on one path. `tradeoffs_cover` proves that the frontier contains a pair at least as good as each permitted outcome. `tradeoffs_pairwise` proves that no two returned pairs dominate one another.

Use `Policy.budget` in place of `Policy.unrestricted` to limit spending. Use `Conditional.tradeoffs` when a running stat determines eligibility. To compare more than two stats, call `Policy.track` once per additional stat and pass a state comparison to `Policy.frontier`. Each call to `track` pairs the previous state with the new stat.

Import `Gamelib.Core.ModifierFrontier`.

```lean
namespace ModelingExamples.CompareStatsOnTheSameEquipmentChoices2
open Gamelib Gamelib.Modifier

def stages : List (Stage Nat) :=
  [[⟨0,[]⟩, ⟨1,[.add 4]⟩, ⟨2,[.add 2]⟩]]

def price (c : Choice Nat) : List Modifier :=
  [.add (if c.id == 0 then 0 else if c.id == 1 then 3 else 5)]

def fatigue (c : Choice Nat) : List Modifier :=
  if c.id == 2 then [.multiply (1/2)] else []

def gear := (Policy.unrestricted.track 0 price).track 1 fatigue
def options := gear.frontier .maximize
  (fun a b => a.1.2 ≤ b.1.2 && a.2 ≤ b.2) 8 stages

#guard options.length == 3
private def checkResult1 : Bool :=
  options.any fun (s,r) => r.value == 10 && s.1.2 == 5 && s.2 == 1/2
#guard checkResult1
end ModelingExamples.CompareStatsOnTheSameEquipmentChoices2
```

The 5-point option now halves fatigue, so it earns a place on the frontier. Give `frontier` a reflexive, transitive comparison that returns true when the first state is at least as good as the second. Under those assumptions, `frontier_optimal` rules out any strictly better permitted path.

The search keeps the attainable primary extremes for each distinct state, including the tracked stats. It compares states only after the final stage. A later negative multiplier could reverse an earlier ranking. The number of distinct states can grow exponentially.

For two stats, `tradeoffs` uses {ref "economy-minimize-two-costs"}[`Pareto.frontierRat`] to filter the final candidates. For n candidates, this step takes O(n log n) expected time assuming constant-time arithmetic and average constant-time hash table operations. With a custom comparison, `Policy.frontier` can still make a quadratic number of comparisons.

# Measure success over repeated attempts
%%%
tag := "modeling-measure-success-over-repeated-attempts"
%%%

Import `Gamelib.Core.Probability`.

```lean
namespace ModelingExamples.MeasureSuccessOverRepeatedAttempts
open Gamelib

def attempt (done : Bool) : Distribution Bool :=
  if done then .certain true else .percent [(true,25),(false,75)]

def afterTwo := (Distribution.certain false).evolve attempt 2
#guard afterTwo.probability id == 7/16
#guard afterTwo.variance (fun x => if x then 1 else 0) == 63/256
#guard (afterTwo.given id).map (·.probability id) == some 1
end ModelingExamples.MeasureSuccessOverRepeatedAttempts
```

Use `bind` for branches with different ticket totals. Each branch contributes its conditional probability. Conditioning on an event with zero mass returns `none`. Each step of `evolve` merges equal outcomes, drops zero weights and divides by the common factor. This preserves probabilities but can change ticket order and counts.

Pass level outcomes to `difficultyViolations` to find clear rates outside each level's inclusive band. For a fixed policy, `System.balances` records opening cash and each signed event. A disabled action reports the zero-based tick, state and action. A policy returning `none` ends the run.

# Choose an action for a finite horizon
%%%
tag := "modeling-choose-an-action-for-a-finite-horizon"
%%%

Import `Gamelib.Simulation.Policy`, `Gamelib.Core.Probability.Expectation`.

```lean
namespace ModelingExamples.ChooseAnActionForAFiniteHorizon
open Gamelib

def farm : Gamelib.Process Bool Bool where
  actions := [false,true]
  step grown plant :=
    if grown then some (.certain (true,4))
    else if plant then some (.certain (true,0))
    else some (.certain (false,1))

#guard (farm.optimize [false,true] 2).toOption.any fun values =>
  values.get? false == some ⟨some true,4⟩
end ModelingExamples.ChooseAnActionForAFiniteHorizon
```

For each state, `optimize` returns the first action that maximizes expected immediate reward plus discounted future value. Include all positive-weight successors in the state list. A missing successor returns `Except.error`. At horizon zero or with no enabled actions, the result uses the terminal score and no action. Recompute with the remaining horizon for later decisions. The discount is a rational multiplier with default 1.

# Simplify a proof
%%%
tag := "modeling-simplify-a-proof"
%%%

Import `Gamelib.Tactic.Core`, `Gamelib.Tactic.Space`.

```lean
namespace ModelingExamples.SimplifyAProof
open Gamelib

example (f : Motion.Frame) (p : Motion.Point) (rule : Check Motion.Point) :
    (rule.validate (f.localPoint (f.world p))).isSome = rule.test p := by
  simp only [game_simps]

example (f : Motion.Frame) (p : Motion.Point) :
    f.world (f.localPoint p) = p := by
  simp only [game_simps]
end ModelingExamples.SimplifyAProof
```

The first proof combines `Check.validate_iff` from the core rules with `Motion.Frame.roundTrip` from the spatial rules. The second uses `Motion.Frame.world_localPoint` for the reverse trip. Import `Gamelib.Tactic` to load all seven groups into the same `game_simps` set. Use `decide` for closed, decidable goals.

# Check what a composition guarantees
%%%
tag := "modeling-check-what-a-composition-guarantees"
%%%

Use the [composition tests](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Composition.lean) to compare these cases. Each test supplies the relevant state, inputs or measurements.

:::table +header
*
  * Design question
  * Operation
  * Limit
*
  * Which offered route meets a deadline at minimum cost?
  * Filter by arrival time, then use `preferBy` with cost, arrival, stops and ID in that order.
  * The caller supplies routes. `System.plan` minimizes action count, so it can prefer one expensive step to two cheap steps.
*
  * Does a sprite sheet contain all required frames?
  * Map each state to a cell with `Zones.grid` and check the sheet bounds and anchors with `Zones.valid`.
  * Supply the mapping and pivot. Bounds alone cannot identify the artwork in a cell.
*
  * Does a choice require several facts and one of two alternatives?
  * Put the shared facts in `Gate.required` and each alternative in its own list.
  * Compute facts such as level thresholds from the current state before calling `opened`.
*
  * Can a player pay from a specific account?
  * Give each account a separate key and call `Exchange.settle`.
  * The caller decides who may spend from each account.
*
  * Did each prompt receive a response?
  * Use `Response.answered` for independent deadlines.
  * One input can satisfy two overlapping prompts. Use `Prompt.judge` for exclusive presses.
*
  * Did music pause while menu sounds continued?
  * Check track membership with `Presentation.expected`.
  * A shared track emits no start or stop. Use `Clocks` to track each playback position across pause and resume.
*
  * Do objects touch at a boundary?
  * Use `Box3.touches` for closed contact and `Box3.penetrates` for positive volume.
  * Use `Motion.Body.contact` for penetration and `Motion.Capsule.sweep` for translating capsules.
*
  * Do pieces cover a board exactly?
  * Use `Cover.exactFit` for occupied cells or `Cover.solve` to enumerate placements.
  * Distinct origins from `allocations` alone allow overlapping pieces.
:::

Keep story interpretations, authored mappings and design priorities in the project. When a requirement depends on player understanding or perceived quality, supply observations and specify the acceptance criterion separately.
