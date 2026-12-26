import VersoManual
import Gamelib.Logic.Decision
import Gamelib.Simulation.Bulletin
import Gamelib.Time.Agenda
import Gamelib.Time.AgendaPlan
import Gamelib.Time.CycleIndices
import Gamelib.Time.DayGate
import Gamelib.Time.Schedule.DateWindow
import Gamelib.Time.Schedule.Window

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Timetables, deadlines and resets" =>
%%%
tag := "timetables"
%%%

* Timetables: {ref "planning-revise-a-timetable-without-moving-past-appointments"}[a revision] and {ref "planning-warning-batches"}[warnings about changes].
* Deadlines: {ref "planning-minute-deadline"}[within a day], {ref "planning-offset-deadline"}[across time zones] and {ref "planning-uncertain-deadline"}[with an uncertain clock].
* Resets: {ref "planning-reward-period"}[a reward period], {ref "planning-next-day"}[the next day] and {ref "planning-periodic-claim"}[one claim for each period].

# Revise a timetable without moving past appointments
%%%
tag := "planning-revise-a-timetable-without-moving-past-appointments"
%%%

Use `Agenda.revise` to schedule shared appointments in priority order.
An entry reserves every resource in its visit for the same half-open
window. Use distinct resource keys for people, rooms and equipment.

A shift occupies the guide until tick 10. A new duty takes the next tick.
The guide needs two ticks to reach the meeting site, so the earliest
meeting starts at tick 13.

Import `Gamelib.Time.Agenda`.

```lean
namespace PlanningExamples.ReviseATimetableWithoutMovingPastAppointments
open Gamelib Agenda

inductive Resource where
  | guide | guest | room
  deriving DecidableEq

def day : Agenda Resource Nat where
  fromTick := 10
  travel r a b := if r == .room || a == b then some 0 else some 2

def previous : List (Entry String Resource Nat) :=
  [("shift",⟨⟨8,10,by decide⟩,0,[.guide]⟩)]

def duty : Request String Resource Nat :=
  ⟨"duty",[⟨⟨10,11,by decide⟩,0,[.guide]⟩]⟩

def meeting : Request String Resource Nat :=
  ⟨"meeting",[13,10,12].map fun t =>
    ⟨⟨t,t+1,by omega⟩,1,[.guide,.guest,.room]⟩⟩

private def checkResult1 : Bool :=
  match day.revise previous [duty,meeting.prefer (Visit.shift 10)] with
    | none => false
    | some out =>
      out.state.map (fun (id,v) => (id,v.slot.start)) ==
        [("shift",8),("duty",10),("meeting",13)] &&
      out.signals.map Decision.skipped ==
        [[],[.conflict "shift" .guide,.conflict "duty" .guide]]
#guard checkResult1
end PlanningExamples.ReviseATimetableWithoutMovingPastAppointments
```

`fromTick` is the first editable tick. Entries starting earlier stay fixed,
including visits still in progress. To freeze visits starting now, use
`now + 1`. Submit every future appointment you want to keep. Omitted
future entries disappear. Conflicting fixed entries make `revise` return
`none`. Use `system` directly only with consistent fixed entries.

The planner processes requests in list order. For each choice it checks
the cutoff, then accepted entries in order. A repeated ID or an unavailable
shared resource blocks the choice. `travel resource fromPlace toPlace`
returns the required gap in ticks, or `none` for an impossible trip.
Use minimum travel times including transfers because the planner checks
every pair of visits sharing a resource. A place label alone does not
reserve a room. Include the room in the resource list to reserve it.

Each decision records one reason per skipped choice, in preference order.
`chosen = none` means no choice fit. `Request.prefer` sorts by increasing
cost with input order breaking ties. `Visit.shift` measures the absolute
change in start time. `prefer_minimum` proves that the selected choice
minimizes cost given the entries already accepted. Earlier decisions stay
fixed even if moving one would let more requests fit.

`revise_spec` proves that successful revisions preserve the frozen entries
and satisfy all pairwise constraints. `revise_iff` guarantees a decision for
each request in order when the frozen history is valid.

## Optimize appointments across the whole timetable
%%%
tag := "planning-optimize-appointments-across-the-whole-timetable"
%%%

Use `Agenda.optimize` when an earlier choice may move to make room for a
later request. A tutor can meet at tick 3 or 4. A rehearsal needs the same
room at tick 3. Taking the tutor's first choice would cancel the rehearsal.

Import `Gamelib.Time.AgendaPlan`.

```lean
namespace PlanningExamples.OptimizeAppointmentsAcrossTheWholeTimetable
open Gamelib Agenda

def day : Agenda String Unit := {}
def room (t : Nat) : Visit String Unit := ⟨⟨t,t+1,by omega⟩,(),["studio"]⟩
def tutor : Request String String Unit := ⟨"tutor",[room 3,room 4]⟩
def rehearsal : Request String String Unit := ⟨"rehearsal",[room 3]⟩
def policy : Policy String String Unit where
  cancel id := if id == "rehearsal" then none else some 5
  cost _ v := Visit.shift 3 v

private def checkResult1 : Bool :=
  match day.optimize [] policy [tutor,rehearsal] with
    | some (picks,1) =>
      (day.timetable [] picks).map (fun (id,v) => (id,v.slot.start)) ==
        [("tutor",4),("rehearsal",3)]
    | _ => false
#guard checkResult1

def recording : Request String String Unit := ⟨"recording",[room 3]⟩
def mandatory : Policy String String Unit := {cancel := fun _ => none}
#guard (day.isolate [] mandatory [tutor,rehearsal,recording]).map
  (List.map Request.id) == some ["rehearsal","recording"]
end PlanningExamples.OptimizeAppointmentsAcrossTheWholeTimetable
```

Moving the tutor costs one. Cancelling the tutor costs five. Returning
`none` from `cancel` makes the rehearsal mandatory. For a maximum number
of visits, pass `{}` as the policy. This charges one per cancellation and
zero per visit (`most_visits`).

The result pairs one pick per request with the minimum total cost.
A pick keeps its request ID even when its visit is `none`. Equal totals
favor the first combination in request and choice order, with cancellation
last. `timetable` preserves the frozen history and appends selected visits
in request order. `optimize_spec` compares the result with every feasible
combination. The search prunes incompatible choices and uses cost lower
bounds, but the number of combinations can still grow exponentially.

If optimization returns `none`, call `isolate` with the same arguments.
An empty conflict means the frozen history itself is invalid. Otherwise
every proper sublist of the reported conflict has a solution
(`isolate_minimal`). Another conflict may involve fewer requests.
When the timetable is feasible, `isolate` returns `none`.

## Split independent appointments before optimization
%%%
tag := "planning-split-independent-appointments-before-optimization"
%%%

Use `Agenda.optimizeGroups` when conflicts cluster around separate rooms,
people or time periods. The planner links two requests if any pair of
available choices conflicts. It follows indirect links too. A guide who
can work in either of two rooms can connect both rooms' schedules.

Import `Gamelib.Time.AgendaPlan`.

```lean
namespace PlanningExamples.SplitIndependentAppointmentsBeforeOptimization
open Gamelib Agenda

def day : Agenda Nat Unit := {}
def booking (id room : Nat) : Request Nat Nat Unit :=
  ⟨id,[⟨⟨2,3,by decide⟩,(),[room]⟩]⟩

def meetings := [booking 1 10,booking 2 20,booking 3 10,booking 4 20]

private def checkResult1 : Bool :=
  match day.optimizeGroups [] {} meetings with
    | some (xs,2) =>
      xs.map Prod.fst == [1,2,3,4] &&
      (day.timetable [] xs).map Prod.fst == [1,2]
    | _ => false
#guard checkResult1
end PlanningExamples.SplitIndependentAppointmentsBeforeOptimization
```

Each group uses the same frozen history. The planner restores request
order and checks the combined picks against every pairwise rule.
`Agenda.optimizeGroups_cost` proves that both planners agree on feasibility
and minimum total cost. `Agenda.optimizeGroups_spec` certifies the returned
picks. Group discovery adds work when most requests are connected, and
search can still be exponential within a group.

For other assignment problems, `Assignment.minimizeComponents` takes a
pairwise compatibility test, a cost per candidate and a list of rows.
It checks both directions when grouping and applies the rule in original
row order when selecting. Use `Assignment.minimizeWithin` for constraints
that span groups, such as a shared quota.

## Notify players about visible timetable changes
%%%
tag := "planning-notify-players-about-visible-timetable-changes"
%%%

A meeting can move, change location or disappear from a player's calendar.
Use `Bulletin` to compare the fields the player can see. This calendar
shows only the start time and place for visits involving the player.
Participant changes alone stay silent.

Import `Gamelib.Simulation.Bulletin`, `Gamelib.Time.Agenda`, `Gamelib.Logic.Decision`.

```lean
namespace PlanningExamples.NotifyPlayersAboutVisibleTimetableChanges
open Gamelib

abbrev Timetable := List (Agenda.Entry String String String)
abbrev PublicVisit := Nat × String

def calendar : Bulletin Timetable String PublicVisit where
  keys := ["lesson","rehearsal"]
  read entries id := do
    let v ← entries.lookup id
    guard (v.resources.contains "player")
    return (v.slot.start,v.place)

def old : Timetable :=
  [("lesson",⟨⟨2,3,by decide⟩,"studio",["player","tutor"]⟩),
   ("rehearsal",⟨⟨4,5,by decide⟩,"hall",["band"]⟩)]
def revised : Timetable :=
  [("lesson",⟨⟨6,7,by decide⟩,"hall",["player","tutor"]⟩)]

def labels : Decision (Bulletin.Notice String PublicVisit) String :=
  [onValue "hidden" (fun n => n.after.isNone) "Removed from calendar",
   onValue "visible" (fun n => n.before.isNone) "Added to calendar",
   onValue "time" (fun n => n.before.map Prod.fst != n.after.map Prod.fst) "Time changed",
   onValue "place" (fun _ => true) "Location changed"]

def notices := calendar.diff old revised
#guard notices == [⟨"lesson",some (2,"studio"),some (6,"hall")⟩]
#guard notices.filterMap (Decision.run labels) == ["Time changed"]
end PlanningExamples.NotifyPlayersAboutVisibleTimetableChanges
```

The lesson changed both time and place. The first matching decision row
selects one label. The rehearsal was never visible, so removing it produces
no notice. A removal means the player lost visibility. The event alone
cannot tell whether anyone cancelled the meeting.

Use stable IDs in `keys` to set the display order. Only the first occurrence
of each key counts. `Bulletin.diff_congr` proves that identical public views
before and after produce identical ordered notices. The projection controls
which facts become public. Keep private fields out of its return value.

`calendar.system game` emits notices after each accepted action and preserves
the source game's endpoint and rejected inputs. Its state still contains
the full timetable. Give the UI the public view and notices only.
`Bulletin.apply_run` proves that folding the notices with `Bulletin.applyNotice`
reconstructs the final view. The fold checks the old value and rejects
no-op updates. It cannot detect a lost sequence that returns to the same value.

# Check warning changes against each input
%%%
tag := "planning-warning-batches"
%%%

A dispatch game shows a yellow warning when the balance goes negative and a red warning when debt exceeds half the current limit. At settlement the company closes only when debt exceeds the full limit. A change in operating costs can move the warning even if the player spends nothing.

Import `Gamelib.Simulation.Bulletin`.

```lean
namespace PlanningExamples.WarningBatches
open Gamelib

structure Company where
  balance : Int
  dailyCost : Nat
  closed : Bool := false

inductive Action where
  | post (amount : Int)
  | resize (cost : Nat)
  | settle

inductive Warning where
  | yellow | red
  deriving DecidableEq

def debt (s : Company) := (-s.balance).toNat

def game : Gamelib.System Company Action String where
  initial := ⟨0,5,false⟩
  step s a := if s.closed then none else
    match a with
    | .post n => some ⟨{s with balance := s.balance + n},["posted"]⟩
    | .resize cost => some ⟨{s with dailyCost := cost},["resized"]⟩
    | .settle => some ⟨{s with closed := decide (debt s > 2 * s.dailyCost)},["settled"]⟩

def display : Bulletin Company Unit Warning where
  keys := [()]
  read s _ := if debt s == 0 then none
    else if debt s > s.dailyCost then some .red else some .yellow

def path : List Action := [.post (-5),.settle,.resize 4,.post 5]
def batches : List (List (Bulletin.Notice Unit Warning)) :=
  [[⟨(),none,some .yellow⟩],[],[⟨(),some .yellow,some .red⟩],[⟨(),some .red,none⟩]]

#guard ((display.withNotices game).replay path).any fun out =>
  out.signals.filterMap Sum.getLeft? == ["posted","settled","resized","posted"] &&
  out.signals.filterMap Sum.getRight? == batches
#guard display.auditBatches game game.initial path batches == .matched
#guard display.auditBatches game game.initial path [[],[],[],[]] ==
  .mismatch ⟨0,some [⟨(),none,some .yellow⟩],some []⟩
#guard (game.replay [.post (-10),.settle]).any fun c => !c.state.closed
#guard (game.replay [.post (-11),.settle]).any fun c => c.state.closed
#guard display.auditBatches game game.initial [.post (-11),.settle,.post 1] [] ==
  .rejected
end PlanningExamples.WarningBatches
```

{name Gamelib.Bulletin.withNotices}`Bulletin.withNotices` appends one batch after each accepted input's game signals. Send only the right channel to the display. The left channel can contain private events. {name Gamelib.Bulletin.withNotices_game}`Bulletin.withNotices_game` recovers the game run, including any rejection. {name Gamelib.Bulletin.withNotices_spec}`Bulletin.withNotices_spec` proves that replaying the batches reconstructs the final public view.

Use {name Gamelib.Bulletin.auditBatches}`Bulletin.auditBatches` to catch mistakes that leave the final display unchanged. The example starts and ends without a warning, yet four silent batches miss both colors. {name Gamelib.Bulletin.auditBatches_spec}`Bulletin.auditBatches_spec` identifies the first unequal batch at a zero-based input index. A missing batch differs from an empty one. If the game rejects any input, the audit reports rejection before comparing batches.

# Compare an action with an uncertain deadline
%%%
tag := "planning-uncertain-deadline"
%%%

A shop closes between ticks 20 and 29. An order must arrive before closing.
Each window includes its start and excludes its stop. Use the same clock for both events.

Import `Gamelib.Time.Schedule.Window`.

```lean
namespace PlanningExamples.Closing
open Gamelib

def closing := Window.mk 20 30
#guard (Window.mk 18 20).strictlyBefore? closing == some true
#guard (Window.mk 20 21).strictlyBefore? closing == none
#guard (Window.mk 29 31).strictlyBefore? closing == some false
#guard (Window.mk 20 21).strictlyBefore? (Window.mk 20 21) == some false

end PlanningExamples.Closing
```

At tick 20 the order can arrive before closing or at closing.
{name Gamelib.Window.strictlyBefore?}`Window.strictlyBefore?` returns `none` when both answers are possible.
At tick 29 the shop has closed or closes at that tick. A tie fails the strict test.
The check allows every pair of ticks. If one event determines the other, check their joint trace.

# Check a deadline within a calendar day
%%%
tag := "planning-minute-deadline"
%%%

A shop closes at noon UTC on March 1. A purchase must arrive before noon.
Use {name Gamelib.DayGate.minuteYmd?}`DayGate.minuteYmd?` with a numeric date and minutes since midnight.
Supply both times in UTC or with the same fixed offset. The calculation uses 1440 minutes per day.

Import `Gamelib.Time.DayGate`.

```lean
namespace PlanningExamples.ShopDeadline
open Gamelib

def accepts (stamp minute : Nat) : Option Bool := do
  let arrival ← DayGate.minuteYmd? stamp minute
  let deadline ← DayGate.minuteYmd? 20240301 720
  return decide (arrival < deadline)

#guard accepts 20240229 1439 == some true
#guard accepts 20240301 719 == some true
#guard accepts 20240301 720 == some false
#guard accepts 20240230 0 == none
#guard accepts 20240229 1440 == none
end PlanningExamples.ShopDeadline
```

The shop rejects a purchase at noon. Invalid dates and minutes outside 0 through 1439 give `none`.
The theorem {name Gamelib.DayGate.minuteYmd?_lt_iff}`DayGate.minuteYmd?_lt_iff` compares valid results by day number and then by minute.

# Check a reward period across midnight
%%%
tag := "planning-reward-period"
%%%

Players can claim a reward from 23:59 UTC on February 29 until 00:01 UTC
on March 1. Use dates in YYYYMMDD form and minutes since midnight.

Import `Gamelib.Time.Schedule.DateWindow`.

```lean
namespace PlanningExamples.RewardPeriod
open Gamelib

def period := Window.ofYmd? 20240229 1439 20240301 1
def canClaim (day minute : Nat) :=
  period.bind fun w => w.activeYmd? day minute

#guard canClaim 20240229 1438 == some false
#guard canClaim 20240229 1439 == some true
#guard canClaim 20240301 0 == some true
#guard canClaim 20240301 1 == some false
#guard canClaim 20240230 0 == none
#guard Window.ofYmd? 20240301 1 20240301 1 == none
end PlanningExamples.RewardPeriod
```

{name Gamelib.Window.ofYmd?}`Window.ofYmd?` rejects invalid dates, minutes
above 1439 and periods with no positive duration. Use UTC or the same fixed
offset throughout. {name Gamelib.Window.activeYmd?}`Window.activeYmd?`
includes the start minute and excludes the stop minute. An invalid query
gives `none`. A valid query outside the period gives `some false`.

# Compare one deadline across time zones
%%%
tag := "planning-offset-deadline"
%%%

A tournament closes at 03:00 UTC on September 9.
The western notice gives 19:00 on September 8. The eastern notice gives 11:00 on September 9.
Use {name Gamelib.DayGate.utcMinuteYmd?}`DayGate.utcMinuteYmd?` to compare all three notices.
Pass the local date, minutes since local midnight and signed minutes east of UTC.

Import `Gamelib.Time.DayGate`.

```lean
namespace PlanningExamples.TournamentDeadline
open Gamelib

def deadline := DayGate.utcMinuteYmd? 20240909 (3 * 60) 0
#guard deadline.isSome
#guard DayGate.utcMinuteYmd? 20240908 (19 * 60) (-480) == deadline
#guard DayGate.utcMinuteYmd? 20240909 (11 * 60) 480 == deadline
#guard DayGate.utcMinuteYmd? 20240909 (19 * 60) (-480) != deadline
#guard DayGate.utcMinuteYmd? 20240908 1440 0 == none
end PlanningExamples.TournamentDeadline
```

Check that each timestamp is valid before you compare results. Two invalid inputs can both give `none`.
Supply the offset in effect on the local date. The function does not look up daylight saving rules.

# Collect one item after a calendar change
%%%
tag := "planning-next-day"
%%%

A player sends a parcel on day 10. The next visit occurs on day 13.
The player receives one parcel. A change to day 12 cannot release a second parcel.

Import `Gamelib.Time.DayGate`.

```lean
namespace PlanningExamples.Parcel
open Gamelib

#guard DayGate.ordinal? 2000 2 29 == some 730179
#guard DayGate.ordinal? 1900 2 29 == none
#guard DayGate.ordinalYmd? 20240230 == none
#guard DayGate.ordinalYmd? 20240301 == (DayGate.ordinalYmd? 20240228).map (· + 2)

def start : DayGate String := {latest := 10}
def collect := do
  let waiting ← start.close? 10 (some "apple")
  let (next,item) := waiting.openDay 13
  let again ← next.close? 12 (some "pear")
  return (item,(again.openDay 13).2,(again.openDay 14).2)

#guard collect == some (some "apple",none,some "pear")
end PlanningExamples.Parcel
```

Use {name Gamelib.DayGate.ordinal?}`DayGate.ordinal?` for Gregorian dates. It rejects invalid dates. Supply day numbers from one calendar. Check saved data with {name Gamelib.DayGate.valid}`DayGate.valid` before use.
Use {name Gamelib.DayGate.ordinalYmd?}`DayGate.ordinalYmd?` for a numeric date.
The last four digits give the month and day. In 2024, two days separate
February 28 and March 1. Subtract the day numbers to find that interval.
Save the state from {name Gamelib.DayGate.openDay}`DayGate.openDay` with the delivery.
The theorem {name Gamelib.DayGate.close_open_iff}`DayGate.close_open_iff` gives the first eligible date.

# Claim one reward per reset period
%%%
tag := "planning-periodic-claim"
%%%

The first offer opens on day 3. The shop resets every seven days.
A player who claims on day 9 can claim again on day 10.
Use {name Gamelib.Cycle.currentIndex?}`Cycle.currentIndex?` to find the period that contains a day.
Use {name Gamelib.Cycle.claimIndex?}`Cycle.claimIndex?` to compare it with the last paid period.

For a plan that keeps missed rewards, use {name Gamelib.Cycle.unpaidCount}`Cycle.unpaidCount`.
The plan below pays at most four installments. The player received the first two.
On day 31 the player can collect the two payments due on days 17 and 24.

Import `Gamelib.Time.CycleIndices`.

```lean
namespace PlanningExamples.Offer
open Gamelib

def offer : Cycle := { first := 3, period := 7 }
#guard offer.currentIndex? 2 == none
#guard offer.currentIndex? 9 == some 0
#guard offer.claimIndex? none 9 == some 0
#guard offer.claimIndex? (some 0) 10 == some 1
#guard offer.claimIndex? (some 1) 9 == none
#guard offer.claimIndex? (some 1) 31 == some 4
#guard offer.unpaidCount 4 2 31 == 2
#guard offer.unpaidCount 4 4 31 == 0
#guard offer.unpaidCount 4 4 17 == 0

end PlanningExamples.Offer
```

Save the returned index with the reward. Keep the previous index if delivery fails.
Day 31 gives one reward for period 4. The player missed periods 2 and 3.
{name Gamelib.Cycle.claimIndex_reject_before_next}`Cycle.claimIndex_reject_before_next` proves that
the same saved index rejects every tick before the next reset, including earlier periods.
Use one clock and one schedule for each saved index.

For installments, save the number of successful payments in order from the first one.
{name Gamelib.Cycle.unpaidCount_after_payment}`Cycle.unpaidCount_after_payment` proves that
after full payment the same tick and all earlier ticks give zero.
