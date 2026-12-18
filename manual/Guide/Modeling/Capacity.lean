import VersoManual
import Gamelib.Time.Channels
import Gamelib.Time.Routing.Audit
import Gamelib.Time.Routing.Indexed
import Gamelib.Time.Routing.Minimum
import Gamelib.Time.Routing.Pool
import Gamelib.Time.Routing.Search
import Gamelib.Time.Settings.Sampling

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Peak demand and slot assignments" =>

# Identify the bookings at peak demand
%%%
tag := "modeling-identify-the-bookings-at-peak-demand"
%%%

Two players share one notification slot. Demand exceeds the limit at tick 1 and reaches its maximum of three at tick 6. The first and third notifications have the same content and timing. Their input indices distinguish them.

Import `Gamelib.Time.Routing.Pool`.

```lean
namespace ModelingExamples.IdentifyTheBookingsAtPeakDemand
open Gamelib

def notices : List (Booking Nat String) :=
  [⟨0,"Ready",Window.mk 6 8⟩,⟨0,"Joined",Window.mk 0 3⟩,
   ⟨1,"Ready",Window.mk 6 8⟩,⟨1,"Joined",Window.mk 1 7⟩]

def peak := Booking.routingPeakWitness notices
#guard peak.1 == 6
#guard peak.2.map Prod.snd == [0,2,3]

def conflict := Booking.routingShortage? notices 1
private def checkResult1 : Bool :=
  conflict.map (fun (t,rows) => (t,rows.map Prod.snd)) == some (6,[0,2])
#guard checkResult1
#guard (Booking.routingShortage? notices 3).isNone

def plan := Booking.routeNumbered notices
#guard plan.map (fun p => (p.1.owner,p.1.task,p.2)) ==
  [(0,"Ready",1),(0,"Joined",0),(1,"Ready",0),(1,"Joined",2)]
end ModelingExamples.IdentifyTheBookingsAtPeakDemand
```

Use `routingPeakWitness` to get the earliest peak tick and all active bookings there. Each pair contains the original booking and its zero-based index. The list preserves input order and duplicates. Empty input gives tick zero and an empty list. See `routingPeakWitness_spec` for the ordering and maximum guarantees.

For a limit of `n` interchangeable slots, `routingShortage?` returns the first `n + 1` entries at that peak if demand exceeds the limit. The peak can occur after the first overload. By `routingShortage?_spec`, the returned bookings cannot fit and every smaller list fits when each booking may use any slot. The check requires no assignment search.

Use `Booking.routeNumbered` to assign the smallest possible pool of interchangeable slots. In the example, slot 0 shows the second notification and later the third. The output pairs each booking with a zero-based slot in input order, including duplicate bookings. The routing module imports `Gamelib.Time.Channels` to pack all owners together, then sorts the assignments by original index.

By `routeNumbered_valid`, the assignment respects the peak bound and no two bookings overlap on the same slot. `routable_numbered_iff` proves that a given slot count suffices exactly when it meets peak demand. By `routingShortage?_none_iff_routable`, a shortage result of `none` therefore guarantees a complete assignment for interchangeable slots. Eligibility restrictions and {ref "modeling-keep-returning-prompts-in-the-same-slot"}[stable placement] can still prevent a complete assignment.

# Assign shared slots by name
%%%
tag := "modeling-assign-shared-slots-by-name"
%%%

A HUD has two notification slots, `left` and `right`. Two messages overlap at tick 3. A third can reuse the first message's slot at tick 5. Listing `left` twice still gives the HUD only one left slot.

Import `Gamelib.Time.Routing.Pool`.

```lean
namespace ModelingExamples.AssignSharedSlotsByName
open Gamelib

def messages : List (Booking Nat String) :=
  [⟨0,"Ready",Window.mk 1 5⟩,⟨1,"Joined",Window.mk 3 7⟩,
   ⟨0,"Go",Window.mk 5 8⟩]

private def checkResult1 : Bool :=
  match Booking.routePool ["left","left","right"] messages with
    | .ok [(_,a),(_,b),(_,c)] => a == c && a != b
    | _ => false
#guard checkResult1

private def checkResult2 : Bool :=
  match Booking.routePool ["left","left"] messages with
    | .error (tick,core) => tick == 3 && core.map Prod.snd == [0,1]
    | .ok _ => false
#guard checkResult2
end ModelingExamples.AssignSharedSlotsByName
```

Use `routePool` when every booking can use any slot in one shared list. Choose any slot ID type with decidable equality. The first distinct name corresponds to slot 0, the next to slot 1 and so on. `routePool_numbered` proves that translating the assigned names back to numbers recovers `routeNumbered` in input order.

By `routable_pool_iff`, a complete assignment exists exactly when the number of distinct names covers peak demand. `routePool_spec` guarantees a valid assignment on success. On failure you get the earliest peak tick and a smallest conflicting list of bookings paired with their original indices. For different eligibility lists per booking, use {ref "audio-route-clips-to-eligible-channels"}[`routeChannels`].

# Check a proposed slot assignment
%%%
tag := "modeling-check-a-proposed-slot-assignment"
%%%

Help must appear on the right. Map can use either side but should return to its original side. The proposed list puts Help on the left while Map still occupies it, then moves Map to the right.

Import `Gamelib.Time.Routing.Audit`.

```lean
namespace ModelingExamples.CheckAProposedSlotAssignment
open Gamelib

def prompts : List (Booking Unit String) :=
  [⟨(),"Map",Window.mk 0 2⟩,⟨(),"Help",Window.mk 1 3⟩,⟨(),"Map",Window.mk 3 5⟩]
def allowed (b : Booking Unit String) :=
  if b.task == "Help" then ["right"] else ["left","right"]
def review := Booking.auditStable allowed Booking.task prompts
def proposed := review ["left","left","right"]

#guard proposed.ineligible == [1]
#guard proposed.overlaps == [(0,1)]
#guard proposed.moved == [(0,2)]
#guard Booking.checkRouting allowed prompts ["left","right","right"]
#guard !Booking.checkStable allowed Booking.task prompts ["left","right","right"]
#guard (review ["left","right","right"]).moved == [(0,2)]
#guard (review ["left","right","left"]).ok

def short := review ["left","right"]
#guard (short.expected,short.supplied) == (3,2)
#guard !short.ok
end ModelingExamples.CheckAProposedSlotAssignment
```

Supply one slot ID per booking in input order. For a yes or no answer, use `Booking.checkRouting` or `Booking.checkStable`. Both reject mismatched lengths and stop on failure. The theorems `checkRouting_eq` and `checkStable_eq` prove that these answers match the corresponding report’s `ok` field.

Use `Booking.auditRouting` for eligibility and overlap checks. It leaves `moved` empty. Use `Booking.auditStable` to check every pair of occurrences with the same key, including occurrences separated by a gap.

Indices start at zero. Both checks compare the paired prefix when the lengths differ. The unmatched suffix starts at the smaller of `expected` and `supplied`. Each pair list follows input order by first index, then second index. A booking can appear in several errors. When bookings arrive in start order, the compiled overlap scan visits only pairs with overlapping windows. For N paired entries and K overlapping pairs, it takes O(N + K) work with constant-time channel comparisons. Eligibility checks also scan the allowed lists. Unsorted input can require all pair comparisons. The report can contain quadratically many entries.

The two Map bookings can use different slots under `auditRouting`. `auditStable` compares all pairs for moves, including pairs separated by a gap.

`auditRouting_iff` and `auditStable_iff` equate a passing report with equal input lengths and the corresponding routing rules. Use `auditRouting_ineligible`, `auditRouting_overlaps` and `auditStable_moved` to reason about individual entries.

# Audit channel changes on long schedules
%%%
tag := "modeling-audit-indexed-channels"
%%%

Use `Booking.auditStableIndexed` when the key supports hashing. Only the key needs a hash function. A channel change affects every earlier occurrence of the same key on a different channel. Here the last Map prompt conflicts with the first and third prompts.

Import `Gamelib.Time.Routing.Indexed`.

```lean
namespace ModelingExamples.IndexedChannels
open Gamelib

def prompts : List (Booking Unit String) :=
  [⟨(),"Map",Window.mk 0 1⟩,⟨(),"Help",Window.mk 1 2⟩,
   ⟨(),"Map",Window.mk 2 3⟩,⟨(),"Map",Window.mk 3 4⟩]

def allowed (_ : Booking Unit String) := ["left","right"]

def review := Booking.auditStableIndexed allowed Booking.task prompts
def passes := Booking.checkStableIndexed allowed Booking.task prompts

#guard !passes ["left","left","left","right"]
#guard passes ["left","right","left","left"]

example (slots : List String) : passes slots = (review slots).ok :=
  Booking.checkStableIndexed_eq allowed Booking.task prompts slots

#guard (review ["left","left","left","right"]).moved == [(0,3),(2,3)]
#guard (review ["left","right","left","left"]).ok

example (slots : List String) :
    review slots = Booking.auditStable allowed Booking.task prompts slots :=
  Booking.auditStableIndexed_eq allowed Booking.task prompts slots

end ModelingExamples.IndexedChannels
```

Use `checkStableIndexed` to avoid storing pairs of failures. After ordinary routing passes, the check keeps the first channel per key and stops at the first change. With expected constant-time hash operations and equality, this extra check takes expected linear time and stores one entry per distinct key. The overlap check can still take quadratic time.

Use `auditStableIndexed` for the full report. The index groups consecutive equal channels within each key. For N paired entries and M reported moves, collecting moves takes O(N + M) expected work with constant-time equality and expected constant-time hash table operations. Hash collisions can slow the lookup. The report itself can contain quadratically many moves. Eligibility and overlap checks have the same cost as in {ref "modeling-check-a-proposed-slot-assignment"}[`auditRouting`].

For other data, `consistentBy` checks whether each key maps to one value. Use `conflictingPairsBy` to list all disagreements. The output lists zero-based positions in order of the first index and then the second.

# Repair a slot assignment within budget
%%%
tag := "modeling-repair-a-slot-assignment-within-budget"
%%%

Map appears twice and must keep its side. Moving its first appearance costs five points. Moving any other prompt costs three. Without a fixed slot, moving the last Map prompt to the left costs three. Fixing the last Map prompt on the right forces the first Map prompt to move right and Help to move left, for a total of eight.

Import `Gamelib.Time.Routing.Search`.

```lean
namespace ModelingExamples.RepairASlotAssignmentWithinBudget
open Gamelib

def prompts : List (Booking Unit String) :=
  [⟨(),"Map",Window.mk 0 1⟩,⟨(),"Help",Window.mk 0 2⟩,
   ⟨(),"Chat",Window.mk 2 3⟩,⟨(),"Map",Window.mk 3 4⟩]
def sides (_ : Booking Unit String) := ["left","right"]
def price (request : Nat × String) := if request.1 == 0 then 5 else 3
def draft := ["left","right","right","right"]
def repair := Booking.repairStable sides Booking.task price prompts
def fixed := [(3,"right")]

private def checkResult1 : Bool :=
  match repair [] draft with
    | .assigned _ edits total => edits == [(3,"right")] && total == 3
    | _ => false
#guard checkResult1
private def checkResult2 : Bool :=
  match repair fixed draft with
    | .assigned pairs edits total =>
      pairs.map Prod.snd == ["right","left","right","right"] &&
      edits == [(0,"left"),(1,"right")] && total == 8
    | _ => false
#guard checkResult2

def within := Booking.repairStableWithin sides Booking.task price prompts fixed draft
#guard (within 7).isNone
#guard (within 8).map Prod.snd == some 8
end ModelingExamples.RepairASlotAssignmentWithinBudget
```

Pass fixed requests as zero-based index and slot pairs. Supply the draft in booking order. A short draft leaves the remaining bookings free of change costs. Each edit records the index and *original* slot. Read the replacement from the returned assignment. For the fewest changed entries, use `fun _ => 1` as the price.

`repairStable` returns `.invalidRow` for an out-of-range fixed request or extra draft entry, and `.impossible` when no legal assignment honors the fixed requests. `repairStable_spec` proves that a successful assignment passes `auditStable` and minimizes the sum of edit prices. `mem_missedSlots` identifies the changed entries.

Use `repairStableWithin` for an inclusive budget. By `repairStableWithin_spec`, success still gives a minimum-cost assignment. A result of `none` covers invalid indices, infeasibility and costs above budget. Use the unbounded version to distinguish these cases. Both searches can take exponential time.

# Diagnose conflicting fixed slots
%%%
tag := "modeling-diagnose-conflicting-fixed-slots"
%%%

Map must stay on the same side each time it appears. The first request fixes Map on the left and the last fixes it on the right. The middle request fixes Chat on the right and can stay in place.

Import `Gamelib.Time.Routing.Search`.

```lean
namespace ModelingExamples.DiagnoseConflictingFixedSlots
open Gamelib

def prompts : List (Booking Unit String) :=
  [⟨(),"Map",Window.mk 0 1⟩,⟨(),"Help",Window.mk 0 2⟩,
   ⟨(),"Chat",Window.mk 2 3⟩,⟨(),"Map",Window.mk 3 4⟩]
def sides (_ : Booking Unit String) := ["left","right"]
def fixed := [(0,"left"),(2,"right"),(3,"right")]
def diagnose := Booking.routeStablePinned sides Booking.task prompts
def options := Booking.stableOptions sides Booking.task prompts

private def checkResult1 : Bool :=
  match diagnose fixed with
    | .conflict core => core == [(0,"left"),(3,"right")]
    | _ => false
#guard checkResult1

#guard options fixed 3 == some []
#guard options (fixed.eraseIdx 2) 3 == some ["left"]
#guard options fixed 4 == none
private def checkResult2 : Bool :=
  match diagnose ((3,"left") :: fixed.eraseIdx 2) with
    | .assigned pairs => pairs.map Prod.snd == ["left","right","right","left"]
    | _ => false
#guard checkResult2
end ModelingExamples.DiagnoseConflictingFixedSlots
```

Use `routeStablePinned` to investigate an impossible {ref "modeling-repair-a-slot-assignment-within-budget"}[repair]. An `.invalidRow` identifies a request outside the booking list. An `.impossible` result means the bookings cannot fit even without fixed requests. On `.conflict`, the returned requests alone prevent a complete stable assignment. Any proper sublist of those requests permits one. Other conflicts may remain in the original list. See `routeStablePinned_spec`.

To replace a request, remove it by its position in the request list and query the original booking index. Here request 2 refers to booking 3. `stableOptions` lists each eligible slot once in first appearance order, keeping only choices that extend to a complete stable assignment under the remaining requests. Each candidate can require a separate search.

`none` means the queried booking index is out of range. For an existing booking, `some []` means no assignment satisfies the supplied requests and routing rules. See `stableOptions_iff`, `stableOptions_nodup`, `stableOptions_none_iff` and `stableOptions_empty_iff`.

# Keep returning prompts in the same slot
%%%
tag := "modeling-keep-returning-prompts-in-the-same-slot"
%%%

The HUD shows Map and Help together, then Help and Chat, then Chat and Map. Two slots suffice if Map can move when it returns. Keeping each prompt in its original slot requires three slots because every pair appears together at some point.

Import `Gamelib.Time.Routing.Minimum`, `Gamelib.Time.Channels`.

```lean
namespace ModelingExamples.KeepReturningPromptsInTheSameSlot
open Gamelib

def prompts : List (Booking Unit String) :=
  [⟨(),"Map",Window.mk 0 1⟩,⟨(),"Help",Window.mk 0 2⟩,
   ⟨(),"Chat",Window.mk 1 3⟩,⟨(),"Map",Window.mk 2 3⟩]
def slots (_ : Booking Unit String) := ["left","right"]

#guard (Booking.channels () prompts).length == 2
#guard Booking.routingPeak prompts == 2
def blockedPrompts :=
  match Booking.routeStableOrConflict slots Booking.task prompts with
  | .ok _ => []
  | .error core => core.map Booking.task
#guard blockedPrompts == ["Map","Help","Chat","Map"]
#guard (Booking.minimumStable Booking.task prompts 2).isNone
#guard (Booking.minimumStable Booking.task prompts 3).map Prod.fst == some 3
#guard (Booking.minimumStable Booking.task prompts (10^30)).map Prod.fst == some 3
end ModelingExamples.KeepReturningPromptsInTheSameSlot
```

Use `routeStable` for named slots. Supply the eligible slots for each occurrence and a key for the item that must keep its slot. All bookings share one pool. The result lists booking and slot pairs in input order. Each occurrence occupies its slot until the exclusive stop. Overlapping occurrences of the same key make the assignment impossible. If they describe one visible item, {ref "modeling-count-distinct-items-on-screen"}[merge the windows by key] first.

`routeStable_valid` proves eligibility, non-overlap and consistent placement. `routeStable_none_iff` rules out all valid assignments on failure. Use `routeStableOrConflict` to return the same assignment or the failing sublist from `stableConflict`. Both Map occurrences belong to the conflict even though they have the same eligible slots. By `stableConflict_minimal`, removing any occurrence from that sublist restores feasibility. Other failing sublists may be smaller.

Use `minimumStable` for interchangeable slots numbered from zero. Pass an inclusive upper limit. `minimumStable_spec` guarantees a valid assignment at the smallest feasible size or rules out every size through the limit. An empty list needs zero slots. The routing module imports `Gamelib.Core.Threshold.Witness` for binary search.

If two occurrences of one key overlap, no pool size works. Otherwise, one slot per distinct key suffices by `stableDistinct_iff`. For the four occurrences above, even a limit of `10^30` requires at most three candidate slots per occurrence.

Use `Booking.routingPeak` to count the most bookings active at once across all owners. `routingPeak_spec` proves that some tick reaches this count and no tick exceeds it. By `routingPeak_le`, every valid assignment to numbered slots needs at least that many slots.

`minimumStable` tries this lower bound first and rejects smaller limits without building slot choices. If the peak count suffices, the search returns that assignment. Otherwise it uses binary search up to the smaller of the limit and the number of distinct keys. `minimumStable_eq` proves that these shortcuts preserve the original assignment, including tie choices. The overlap check can compare every pair of occurrences. The assignment search can still take exponential time.

# Combine a list of setting timelines
%%%
tag := "modeling-combine-a-list-of-setting-timelines"
%%%

Three audio channels change gain independently. Two channels change together at tick 2. The third keeps its initial gain. The output records one combined gain per distinct input tick.

Import `Gamelib.Time.Settings.Sampling`.

```lean
namespace ModelingExamples.CombineAListOfSettingTimelines
open Gamelib

def channels : List (Nat × Timeline Nat Nat) :=
  [(1,[⟨2,4⟩,⟨5,0⟩]),(2,[⟨2,0⟩]),(3,[])]
def mix := Timed.combineMany channels List.sum
#guard mix == [⟨2,7⟩,⟨5,3⟩]
#guard Timed.valueAt (channels.map Prod.fst).sum mix 1 == 6
#guard Timed.combineMany channels id == [⟨2,[4,0,3]⟩,⟨5,[0,0,3]⟩]
end ModelingExamples.CombineAListOfSettingTimelines
```

Use a common value type for all tracks. The combining function receives values in input order, including duplicate tracks. With no tracks it receives the empty list for the initial value and there are no updates. The compiled function advances one cursor per track. Each distinct timestamp still requires a visit to every track, even if only one changes.

`combineMany_times` and `combineMany_ordered` establish the update schedule. `combineMany_replay` proves that replay from the combined initial values agrees with querying every track separately.
