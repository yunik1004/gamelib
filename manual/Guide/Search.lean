import VersoManual
import Gamelib.Verification.CostRoute
import Gamelib.Verification.CostRoute.Budget
import Gamelib.Verification.CostRoute.Search
import Gamelib.Verification.CostRoute.Tradeoffs
import Gamelib.Verification.CostRoute.Tradeoffs.Certificate
import Gamelib.Verification.CostRoute.Tradeoffs.Plans
import Gamelib.Verification.LoopRoute.Basic
import Gamelib.Verification.LoopRoute.Limit
import Gamelib.Verification.LoopRoute.Longest
import Gamelib.Verification.LoopRoute.Search
import Gamelib.Verification.Reachability.Issues
import Gamelib.Verification.Reachability.Peak
import Gamelib.Verification.Reachability.Resume
import Gamelib.Verification.Reachability.Search
import Gamelib.Verification.Reachability.StateSet
import Gamelib.Verification.Reachability.StateSet.Certificate

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Search for plans and costs" =>
%%%
tag := "search"
%%%

A search tries sequences of actions from a start state. Its limit is part of the answer.

* Goals: {ref "planning-find-a-reachable-goal"}[a reachable goal] and {ref "planning-choose-actions-at-each-state"}[different actions in each state].
* States: {ref "planning-list-reachable-states"}[all reachable states] and {ref "planning-find-the-maximum-reachable-value"}[the highest value].
* Costs: {ref "planning-find-the-cheapest-action-sequence"}[the cheapest actions] and {ref "planning-minimize-energy-under-a-deadline"}[energy under a deadline].
* Loops: {ref "planning-check-recorded-loop"}[a recorded loop] and {ref "planning-find-a-repeatable-input-sequence"}[a loop from a search].

# Find a reachable goal
%%%
tag := "planning-find-a-reachable-goal"
%%%

Import `Gamelib.Verification.Reachability.Search`.

```lean
namespace PlanningExamples.FindAReachableGoal
open Gamelib

def meter : Gamelib.System Nat Nat Unit :=
  ⟨0, fun s a => if s + a ≤ 6 then some ⟨s+a,[]⟩ else none⟩

#guard meter.routeTo [1,2] 3 (· ≥ 5) == some [1,2,2]
#guard meter.findRoute [1,2] 3 (· ≥ 5) == .found [1,2,2]
#guard meter.findRoute [1,2] 2 (· ≥ 5) == .cutoff
#guard meter.findRoute [2] 3 (· == 5) == .unreachable
#guard !(meter.explore [1,2] 2).complete
#guard (meter.explore [1,2] 3).complete

def depths := Std.HashMap.ofList [(0,0),(1,1),(2,1),(3,2),(4,2)]
#guard meter.checkRoute [1,2] 3 (· ≥ 5) depths (.found [1,2,2])
#guard !meter.checkRoute [1,2] 4 (· ≥ 5) depths (.found [1,1,1,2])
#guard meter.checkRoute [1,2] 2 (· ≥ 5) depths .cutoff
#guard !meter.checkRoute [1,2] 2 (· ≥ 5) depths .unreachable
end PlanningExamples.FindAReachableGoal
```

Use `routeTo` for a predicate. Import `Gamelib.AI.Planning` for `plan` with an exact state. Breadth-first search minimizes action count and breaks ties in input order. Include all relevant history in the state. Equal states must hash equally. Use `counterexample` for checks that distinguish event histories. The order of `Reachability.violations` depends on hash table traversal.

A complete search has no unseen successors under the supplied actions. An incomplete search still includes all states within the depth limit. A missing plan then rules out only routes within that limit.

Use `findRoute` when you need a checked result. It records distances during the search and checks them against the transitions. `System.findRoute_sound` gives these guarantees for the supplied actions. The shared predicate `RouteResult.Spec` also applies to transition searches and grid routes. Use `RouteResult.Spec.transfer` to express the same guarantees for an equivalent path condition.

:::table +header
*
  * Result
  * Guarantee
*
  * `.found path`
  * The path replays successfully, reaches a goal within the limit and uses the fewest actions.
*
  * `.cutoff`
  * No path up to and including the limit reaches a goal. Longer paths remain undecided.
*
  * `.unreachable`
  * No finite path reaches a goal.
*
  * `.invalidCertificate`
  * The checks failed. The search gives no verdict.
:::

Use `checkRoute` or `checkRouteBy` to verify a claim without repeating the search. Import `Gamelib.Verification.Reachability.Certificate` for these checks alone. The table above covers states through depth two. It rules out shorter paths to five and supports a cutoff at two. The four-input path reaches five but fails the shortest-path check. The table cannot establish unreachability because two more charges from state four lead outside the table.

A failed check means the evidence was insufficient. The checker always rejects `.invalidCertificate`. A passing check gives the corresponding guarantee in the table above, as proved by `checkRoute_sound` and `checkRouteBy_sound`.

In the meter example, using only increments of two makes 5 unreachable. Adding increments of one changes the answer. To exclude a state for the entire system, prove that the list covers every enabled action at every reachable state.

Import `Gamelib.Verification.Reachability.Search`.

```lean
namespace PlanningExamples.FindAReachableGoal2
open Gamelib

def counter : Gamelib.System Nat Bool Unit :=
  ⟨0,fun s inc => some ⟨if inc then min 2 (s+1) else 0,[]⟩⟩

#guard counter.findRoute [false,true] 2 (· == 3) == .unreachable

example (s : Nat) (hr : counter.Reachable s) : s ≠ 3 := by
  have result : counter.findRoute [false,true] 2 (· == 3) = .unreachable := by native_decide
  have safe := counter.findRoute_unreachable result
    (fun _ _ a _ _ => by cases a <;> simp) hr
  simpa using safe
end PlanningExamples.FindAReachableGoal2
```

Here `native_decide` trusts Lean's compiled evaluation for the concrete search result. `findRoute_unreachable` combines that result with the coverage proof. The general theorem uses no native evaluation.

Stateless `Behavior` trees restart at the root each tick. A sequence stops on failure or a running action. A selector stops on success or a running action. Utility scores skip disabled choices and favor the first maximum. Check `shadowed` and `invalidActions` over the states you want to cover.

## Pause a room search between batches
%%%
tag := "planning-resume-exploration"
%%%

Room 0 lists exits to 2 and 1 in that order. Both rooms lead to 3, so the route through 2 wins. Stop after expanding two rooms, then finish the queue on the next update.

Import `Gamelib.Verification.Reachability.Resume`.

```lean
namespace PlanningExamples.RoomBatches
open Gamelib

def rooms : Gamelib.System Nat Nat Unit := ⟨0,fun _ dest => some ⟨dest,[]⟩⟩
def exits : Nat → List Nat
  | 0 => [2,1]
  | 1 | 2 => [0,3]
  | _ => []

def start := rooms.beginExploreBy exits
def paused := start.resume 2
#guard paused.discovered == #[0,2,1,3]
#guard paused.expanded == 2 && paused.pending == 2
#guard paused.route 3 == some [2,3]
#guard !paused.complete && (paused.resume 2).complete

example (n : Nat) : start.resume (2+n) = paused.resume n :=
  start.resume_add 2 n
end PlanningExamples.RoomBatches
```

The budget counts states. Expanding one state tries its entire action list, even if it has thousands of exits. A missing route while the queue is nonempty leaves the destination undecided.

Keep the latest cursor returned by {name Gamelib.System.Exploration.resume}`resume` to reuse the queue and visited table. {name Gamelib.System.Exploration.resume_preserves}`resume_preserves` proves that later batches append discoveries and retain existing routes. {name Gamelib.System.Exploration.route_sound}`route_sound` proves that a reported route follows the supplied menus and reaches the destination.

# Choose actions at each state
%%%
tag := "planning-choose-actions-at-each-state"
%%%

Use `findRouteBy` when the available actions depend on the current state. Here each action names the next room. Only the current room's exits need to be checked.

Import `Gamelib.Verification.Reachability.Issues`.

```lean
namespace PlanningExamples.ChooseActionsAtEachState
open Gamelib

def rooms : Gamelib.System Nat Nat Empty :=
  ⟨0, fun _ destination => some ⟨destination,[]⟩⟩

def exits : Nat → List Nat
  | 0 => [1,2]
  | 1 => [0]
  | 2 => [3]
  | _ => []

#guard rooms.endpointBy exits 0 [2,3] == some 3
#guard rooms.endpointBy exits 0 [3] == none
#guard rooms.endpointBy exits 2 [3] == some 3
#guard rooms.routeToBy exits 2 (· == 3) == some [2,3]
#guard (rooms.exploreBy exits 2).route 3 == some [2,3]
#guard rooms.findRouteBy exits 2 (· == 3) == .found [2,3]
#guard rooms.findRouteBy exits 1 (· == 3) == .cutoff
#guard rooms.findRouteBy exits 3 (· == 4) == .unreachable

def trapped (room : Nat) : Option String :=
  if (exits room).isEmpty then some "no exit" else none

#guard rooms.findStateIssueBy trapped exits 2 == .found [2,3] 3 "no exit"
#guard rooms.findStateIssueBy trapped exits 1 == .cutoff
#guard rooms.findStateIssue trapped [1,2,3] 1 == .found [3] 3 "no exit"
def report := rooms.findStateIssueBy trapped exits 2
#guard report.map String.length == .found [2,3] 3 7
#guard report.diagnostic == some "no exit"
#guard (rooms.findStateIssueBy trapped exits 1).diagnostic == none
#guard rooms.endpoint 0 [4] == some 4

def building : Gamelib.System Nat Nat Empty :=
  ⟨0,fun s t => if t ∈ exits s then some ⟨t,[]⟩ else none⟩

example (s : Nat) (seen : building.Reachable s) : s ≠ 4 := by
  have h : building.findRouteBy exits 2 (· == 4) = .unreachable := by native_decide
  have safe := building.findRouteBy_unreachable h (by
    intro source _ destination change step
    apply Classical.byContradiction
    intro missing
    simp [building,missing] at step) seen
  simpa using safe

def depths := (building.exploreDepthsBy exits 1).2
#guard depths[2]? == some 1
#guard building.excludesBy exits (· == 3) (some 2) depths
#guard !building.excludesBy exits (· == 3) (some 3) depths
end PlanningExamples.ChooseActionsAtEachState
```

Use `endpointBy` to replay a path from any state without hashing states. It returns `none` if a choice is unavailable or a step fails. `System.endpointBy_append` lets you check a path in two parts, starting the second part at the first part's endpoint.

Use `routeToBy` for one candidate path. A missing path can mean the search reached its limit. Use `exploreBy` to query several destinations and check whether the search was complete.

`System.findRouteBy_sound` gives the same shortest path and exclusion guarantees as `findRoute`, relative to the choices available at each step. A transition must also succeed in `System.step`. `System.ReachesBy` records both conditions. An empty list closes that branch. The initial state can still satisfy the goal with an empty path.

In `rooms`, the search reports room 4 as unreachable even though the system accepts `[4]`. In `building`, the transition itself checks the exits. The proof shows that every accepted move from a reachable room occurs in the list for that room. With this coverage, `findRouteBy_unreachable` rules out room 4 for every replay. `findRouteBy_sound_of_coverage` also transfers shortest paths and cutoffs to all successful replays.

Use `exploreDepthsBy` to keep discovery depths. The bound in `excludesBy` is exclusive. The table through depth 1 rules out room 3 in fewer than two moves. It cannot rule out a two-move route. For each permitted replay within a passing bound, `excludesBy_depth` proves that the table records an endpoint depth no greater than the replay length.

{name Gamelib.System.findStateIssueBy}`System.findStateIssueBy` returns the shortest path, the room it reaches and the diagnostic. Room three has no exit. Reaching it takes two moves through the doors. The fixed input list in {name Gamelib.System.findStateIssue}`System.findStateIssue` permits a direct jump because this example's step function accepts any destination.

{name Gamelib.RouteReport.map}`RouteReport.map` changes only the diagnostic. {name Gamelib.RouteReport.diagnostic}`RouteReport.diagnostic` returns `none` for a cutoff, an unreachable target or a failed certificate. Check the route to distinguish those outcomes.

{name Gamelib.RouteReport.route}`RouteReport.route` keeps the path and search status. {name Gamelib.System.findStateIssueBy_route}`System.findStateIssueBy_route` proves that this result agrees with the corresponding route search. {name Gamelib.System.findStateIssueBy_found}`System.findStateIssueBy_found` verifies the endpoint and the check's value there. A failed certificate gives no verdict.

Use this search to reduce branching only when the choice function covers every transition you want to consider. For example, {ref "modeling-search-every-valid-camera-origin"}[camera routing] proves that every legal step lies inside its local search region.

# List reachable states
%%%
tag := "planning-list-reachable-states"
%%%

Use `System.checkedStates` to compute a set of states for another check. A menu with three pages reaches its last page after two presses. Further presses leave the state unchanged.

Import `Gamelib.Verification.Reachability.StateSet`.

```lean
namespace PlanningExamples.ListReachableStates
open Gamelib

def pages : Gamelib.System Nat Unit Unit :=
  ⟨0,fun s _ => some ⟨min 2 (s+1),[]⟩⟩

#guard (pages.checkedStates [()] 1).map (fun xs => xs.mergeSort) == .throughLimit [0,1]
#guard (pages.checkedStates [()] 2).map (fun xs => xs.mergeSort) == .exact [0,1,2]
#guard pages.checkedStates [] 0 == .exact [0]
end PlanningExamples.ListReachableStates
```

The input limit counts successful steps from the initial state. `.throughLimit` includes every state reachable in at most that many steps. `.exact` covers paths of any finite length over the supplied actions. The state list has no specified order. `StateReport.map` preserves the range when transforming the result.

The checker verifies a transition from the preceding depth for each state after the initial one. It checks successor depths to rule out missing states. This avoids replaying every path from the start. `checkedStates_sound` proves both directions of the membership test. A failed check returns `.invalidCertificate`. Use `System.explore` if you need the stored paths themselves.

## Count the fewest inputs to each state
%%%
tag := "planning-count-the-fewest-inputs-to-each-state"
%%%

A shortcut opens the last page directly. The last page takes one input even though two forward presses also reach it.

Import `Gamelib.Verification.Reachability.StateSet`.

```lean
namespace PlanningExamples.CountTheFewestInputsToEachState
open Gamelib

def menu : Gamelib.System Nat Bool Unit :=
  ⟨0,fun s shortcut => some ⟨if shortcut then 2 else min 2 (s+1),[]⟩⟩

#guard (menu.checkedDepths [false,true] 1).map (fun rows => rows.mergeSort (fun a b => a.1 ≤ b.1)) ==
  .exact [(0,0),(1,1),(2,1)]
#guard (menu.checkedDepths [false] 1).map (fun rows => rows.mergeSort (fun a b => a.1 ≤ b.1)) ==
  .throughLimit [(0,0),(1,1)]

def distances := Std.HashMap.ofList [(0,0),(1,1),(2,2)]
#guard menu.checkDepths [false] none distances
#guard !menu.checkDepths [false,true] none distances
#guard menu.depthIssues [false,true] none distances == [.successor 0 0 true 2 (some 2)]

def buttons : Nat → List Bool
  | 0 => [false]
  | 1 => [true]
  | _ => []

#guard (menu.checkedStatesBy buttons 1).map (fun xs => xs.mergeSort) == .throughLimit [0,1]
#guard (menu.checkedDepthsBy buttons 2).map (fun rows => rows.mergeSort (fun a b => a.1 ≤ b.1)) ==
  .exact [(0,0),(1,1),(2,2)]
#guard menu.checkDepthsBy buttons none distances
#guard menu.depthIssuesBy buttons none (Std.HashMap.ofList [(0,0),(1,1)]) ==
  [.successor 1 1 true 2 none]
end PlanningExamples.CountTheFewestInputsToEachState
```

Use `checkDepths` to verify a supplied table. Pass `none` for an exhaustive table or `some n` for exactly the states reachable within `n` inputs. A missing successor, an unreachable state or a wrong depth fails the check. The table maps the initial state to zero.

With both buttons available on every page, the shortcut takes state 0 at depth 0 to state 2 in one step. The table still lists depth 2 for that state. `depthIssues` reports the input and both states so you can reproduce the discrepancy.

With `buttons`, only page 1 offers the shortcut. The same distance table now passes. Removing the row for page 2 leaves a missing successor on page 1. `checkedStatesBy` and `checkedDepthsBy` count only inputs available at their source page. An empty list ends that branch.

Import `Gamelib.Verification.Reachability.StateSet.Certificate` alone to check tables without importing the search. `checkDepthsBy_iff` proves that a table passes exactly when it covers all permitted paths in range and records a shortest distance for each listed state. `depthIssuesBy_nil_iff` relates an empty diagnostic list to the same check.

:::table +header
*
  * Issue
  * What to check
*
  * `.initial state actual`
  * The initial row is missing or its recorded depth differs from zero.
*
  * `.outside state depth`
  * The row exceeds the requested limit.
*
  * `.unsupported state depth`
  * No listed action from a row one level earlier reaches this noninitial state.
*
  * `.successor source depth action target actual`
  * The target row is missing (`none`) or its depth exceeds `depth + 1`.
:::

The initial issue comes first if present. Other issues follow hash map order, with actions in input order for each source. An incorrect row can cause several issues. A bounded check skips outgoing transitions from the last level.

`depthIssues_nil_iff` and `checkDepths_iff` prove that the issue list is empty exactly when the table satisfies `System.DepthSpec`. For generated tables, `checkedDepths_sound` establishes the same specification. Each row has a path of the recorded length. `DepthSpec.minimal` proves that no shorter path over the listed actions reaches that state, even for a bounded report.

# Check a recorded input loop
%%%
tag := "planning-check-recorded-loop"
%%%

A player opens a panel with a sound and switches tabs twice in silence. The recording can repeat from the open panel if the switches return to the same tab. One switch also stays silent, but leaves the player on the other tab.

Import `Gamelib.Verification.LoopRoute.Basic`.

```lean
namespace PlanningExamples.RecordedLoop
open Gamelib

inductive Key where
  | enter | switchTab
  deriving DecidableEq

def panel : System (Option Bool) Key Unit where
  initial := none
  step s a := match s,a with
    | none,.enter => some ⟨some false,[()]⟩
    | some tab,.switchTab => some ⟨some (!tab),[]⟩
    | _,_ => none

def silent (_ : Option Bool) (_ : Key) (c : Change (Option Bool) Unit) := c.signals.isEmpty
def keys : List Key := [.enter,.switchTab]
def switches : List Key := [.switchTab,.switchTab]

#guard panel.checkRun silent keys [.enter] [.switchTab]
#guard !panel.checkLoop silent keys [.enter] [.switchTab]
#guard panel.checkLoop silent keys [.enter] switches

example (n : Nat) : ∃ run, panel.HasRun silent keys [.enter] run ∧ run.length = n := by
  have loop := (panel.checkLoop_iff silent keys [.enter] switches).mp (by decide)
  exact loop.exactRun panel silent n
end PlanningExamples.RecordedLoop
```

Both checks reject unlisted or unavailable inputs in either part. The step predicate applies only after setup. `checkRun` accepts an empty run after a valid setup. `checkLoop` requires at least one step and compares the final state with the state after setup. Neither check needs a state hash.

`Loops.exactRun` allows a run to stop midway through a repetition. `Loops.exceedsRun` proves that any finite cap can fail after the setup and exactly `cap + 1` qualifying steps. These results concern the supplied recording. Use {ref "planning-find-a-repeatable-input-sequence"}[loop search] to minimize the total input count.

# Find a repeatable input sequence
%%%
tag := "planning-find-a-repeatable-input-sequence"
%%%

A menu can open once and switch between two tabs indefinitely. The opening action may emit a sound. Only the repeated part must stay silent.

Import `Gamelib.Verification.LoopRoute.Search`, `Gamelib.Verification.LoopRoute.Longest`.

```lean
namespace PlanningExamples.FindARepeatableInputSequence
open Gamelib

inductive Key where
  | enter | next | back
  deriving DecidableEq

def menu : System Nat Key Unit where
  initial := 0
  step s a := match s,a with
    | 0,.enter => some ⟨1,[()]⟩
    | 1,.next => some ⟨2,[]⟩
    | 2,.back => some ⟨1,[]⟩
    | _,_ => none

def silent (_ : Nat) (_ : Key) (out : Change Nat Unit) := out.signals.isEmpty
def keys : List Key := [.enter,.next,.back]

#guard menu.findLoop silent keys 2 == .cutoff
#guard menu.findLoop silent keys 3 == .found [.enter] [.next,.back]
#guard menu.findLoop silent [.enter,.next] 3 == .unreachable
#guard menu.longestRun silent [.enter,.next] 2 == .longest [.enter] [.next]
#guard menu.longestRun silent keys 1 == .cutoff
private def checkResult1 : Bool :=
  match menu.longestRun silent keys 2 with
    | .unbounded _ _ => true
    | _ => false
#guard checkResult1
end PlanningExamples.FindARepeatableInputSequence
```

`System.findLoop` minimizes the combined input count of the setup and one nonempty loop. The predicate sees the source state, input and resulting change of each loop step. Setup inputs can use any accepted transition from the supplied list. The search tracks both the current state and the state where repetition started, so the number of state pairs can grow quadratically.

`System.findLoop_sound` proves that a found loop returns to the exact state after setup. `System.Loops.repeatable` extends this to any finite number of repetitions. A cutoff rules out a witness within the combined length limit. An unreachable result rules out every such finite witness for the listed inputs. A system with infinitely many states may run forever without repeating a state. An invalid certificate gives no guarantee.

Use `System.longestRun` to measure how many qualifying inputs can occur in a row after any setup. With Back disabled, only Next can follow Enter silently. With Back enabled, the player can alternate tabs indefinitely.

- `.longest setup run` gives a replay attaining the maximum. An empty run means that no qualifying step is reachable.
- `.unbounded setup loop` gives a repeatable witness. A loop inside the discovered states is enough, even when another branch continues beyond the depth limit. The loop need not be the shortest. `System.Loops.arbitrarilyLong` proves that the same setup permits runs of any requested minimum length.
- `.cutoff` means the search did not finish discovering states and returned no loop witness. The limit bounds discovery depth only. A qualifying run may be longer than this limit. Neither cutoff nor an invalid certificate gives a bound.

`System.longestRun_sound` checks the replay and proves the maximum across every reachable setup using the supplied inputs. For a finite maximum, the checker verifies that the state table covers every transition and that the remaining count decreases on every qualifying step.

## Detect a loop before state discovery finishes
%%%
tag := "planning-detect-a-loop-before-state-discovery-finishes"
%%%

A counter can increase forever. At one, the player can reset it to zero. Discovery at depth one sees both zero and one. The return to zero proves that the player can repeat the two inputs, even though incrementing again would reach an unexplored state.

Import `Gamelib.Verification.LoopRoute.Longest`, `Gamelib.Verification.LoopRoute.Limit`.

```lean
namespace PlanningExamples.DetectALoopBeforeStateDiscoveryFinishes
open Gamelib

inductive Key where
  | increment | reset
  deriving DecidableEq

def counter : System Nat Key Unit where
  initial := 0
  step n key := match key with
    | .increment => some ⟨n+1,[]⟩
    | .reset => if n == 1 then some ⟨0,[]⟩ else none

def keys : List Key := [.increment,.reset]
def anyStep (_ : Nat) (_ : Key) (_ : Change Nat Unit) := true

#guard counter.longestRun anyStep keys 0 == .cutoff
private def checkResult1 : Bool :=
  match counter.longestRun anyStep keys 1 with
    | .unbounded _ loop => loop.length == 2
    | _ => false
#guard checkResult1
#guard counter.longestRun anyStep [.increment] 5 == .cutoff
#guard counter.findRunOver anyStep [.increment] 3 3 == .cutoff
#guard counter.findRunOver anyStep [.increment] 3 4 ==
  .found [.increment,.increment,.increment,.increment]
end PlanningExamples.DetectALoopBeforeStateDiscoveryFinishes
```

With only Increment, arbitrarily long runs are possible but no state repeats. The search needs either a repeatable witness or a closed state table to give a definitive answer.

## Check a limit on consecutive inputs
%%%
tag := "planning-check-a-limit-on-consecutive-inputs"
%%%

Use `System.findRunOver` when the design sets an inclusive cap. The counter example permits three consecutive increments. The fourth violates the rule even though the game never repeats a state. The search tracks the current count alongside the game state. An accepted step that fails the predicate resets the count to zero. A rejected step ends that path.

The last argument limits the entire replay, including setup. `findRunOver_found` proves that a shortest witness ends with the violating input. Its last `cap + 1` steps qualify and no shorter replay violates the rule. `findRunOver_unreachable` proves the cap for all reachable setups using the supplied actions. `findRunOver_cutoff` proves it only through the specified replay length. An invalid certificate gives no guarantee.

See the example in {ref "planning-detect-a-loop-before-state-discovery-finishes"}[Detect a loop before state discovery finishes].

# Find the cheapest action sequence
%%%
tag := "planning-find-the-cheapest-action-sequence"
%%%

A shuttle can skip stops. A direct trip to stop 3 takes one action and costs 20. Visiting each stop costs 2 per leg. The system emits the fare on each accepted move.

Import `Gamelib.Verification.CostRoute.Search`, `Gamelib.Verification.Reachability.Search`.

```lean
namespace PlanningExamples.FindTheCheapestActionSequence
open Gamelib

def shuttle : Gamelib.System Nat Nat Nat where
  initial := 0
  step s a :=
    if a ≤ s || a > 3 then none
    else some ⟨a,[if a == s+1 then 2 else 20]⟩

def fare (_ _ : Nat) (c : Change Nat Nat) := c.signals.sum
def search := shuttle.cheapest fare [3,2,1] (· == 3)

#guard shuttle.findRoute [3,2,1] 1 (· == 3) == .found [3]
#guard search 2 == .cutoff 4
#guard search 3 == .found 6 [1,2,3]
#guard shuttle.pricedFrom fare 0 0 [1,2,3] == some (3,6)
end PlanningExamples.FindTheCheapestActionSequence
```

`System.cheapest` takes a cost function, a list of actions, a goal predicate and an expansion limit. The function receives the source state, action and resulting change. Costs are natural numbers, including zero. Include any history that affects future prices in the state.

Dijkstra search expands the lowest known cost first. Equal costs follow discovery order. A cheaper path replaces an earlier one. An equal price keeps the earlier path. The limit counts expanded non-goal states. Checking the initial state or accepting a queued goal costs no expansion.

- `.found cost path` gives a replay with minimum total cost among all finite paths using the supplied actions. The number of actions can vary among optimal paths.
- `.cutoff lowerBound` proves every goal path costs at least that much. It leaves reachability open.
- `.unreachable` excludes every goal path using those actions.
- `.invalidCertificate` means the independent check failed. It gives no guarantee.

`System.checkCost` replays a proposed solution and checks a distance table against the allowed transitions. `System.cheapest_sound` proves the result guarantees. Use `System.findRoute` when each action counts as one step and the limit should bound path length.

## Price actions available at each state
%%%
tag := "planning-price-actions-available-at-each-state"
%%%

Each station offers different departures. The direct trip costs 9. Changing trains costs 4 and takes two turns. A one-turn deadline forces the direct trip.

Import `Gamelib.Verification.CostRoute`.

```lean
namespace PlanningExamples.PriceActionsAvailableAtEachState
open Gamelib

def train : Gamelib.System Nat Nat Empty :=
  ⟨0,fun _ stop => some ⟨stop,[]⟩⟩

def departures : Nat → List Nat
  | 0 => [1,3]
  | 1 => [3]
  | _ => []

def fare (s stop : Nat) (_ : Change Nat Empty) :=
  if s == 0 && stop == 3 then 9 else 2

def trip (turns : Nat) :=
  train.cheapestWithinBy fare (fun _ _ _ => 1) turns departures (· == 3) 4

#guard train.cheapestBy fare departures (· == 3) 2 == .found 4 [1,3]
#guard trip 2 == .found 4 [1,3]
#guard trip 1 == .found 9 [3]
#guard trip 0 == .unreachable
#guard train.pricedFromBy fare departures 0 0 [1,2,3] == none

def fares := Std.HashMap.ofList [((0,0),0),((1,1),2)]
#guard train.checkCostWithinBy fare (fun _ _ _ => 1) 2 departures (· == 3) fares (.found 4 [1,3])
#guard !train.checkCostWithinBy fare (fun _ _ _ => 1) 1 departures (· == 3) fares (.found 4 [1,3])
end PlanningExamples.PriceActionsAvailableAtEachState
```

`cheapestBy` takes a function from the current state to a list of actions. `pricedFromBy` checks membership before applying each transition. `checkCostBy` checks both the replay and the lower bounds against the same choices.

To price a saved trip in chunks, pass the previous stop and fare to `pricedFromBy`. `pricedFromBy_append` proves that this gives the same result as pricing the combined trip, including a rejection in either chunk. Import `Gamelib.Verification.CostRoute.Replay` for replay alone.

`cheapestWithinBy` also takes a second cost function and an inclusive budget. The choice function receives the original state. To vary the choices with usage, call `cheapestBy` on `System.capped` and inspect the state and usage pair.

`cheapestBy_sound` and `cheapestWithinBy_sound` use `CostRoute.Spec`. Each guarantee applies to paths that satisfy the local action lists and the transition rules. The budgeted version also requires total usage within the cap. The expansion limit still bounds search work, so a cutoff leaves feasibility open.

## Minimize energy under a deadline
%%%
tag := "planning-minimize-energy-under-a-deadline"
%%%

Two services reach a hub. The local service costs one energy unit and takes eight ticks. The express costs five and takes four ticks. From the hub, a transfer costs two more units and takes three ticks.

Import `Gamelib.Verification.CostRoute`.

```lean
namespace PlanningExamples.MinimizeEnergyUnderADeadline
open Gamelib

inductive Ride where
  | slow | express | transfer
  deriving Repr, DecidableEq

def network : Gamelib.System Nat Ride Unit where
  initial := 0
  step stop ride := match stop,ride with
    | 0,.slow | 0,.express => some ⟨1,[]⟩
    | 1,.transfer => some ⟨2,[]⟩
    | _,_ => none

def energy (_ : Nat) (ride : Ride) (_ : Change Nat Unit) :=
  match ride with | .slow => 1 | .express => 5 | .transfer => 2

def ticks (_ : Nat) (ride : Ride) (_ : Change Nat Unit) :=
  match ride with | .slow => 8 | .express => 4 | .transfer => 3

def route (deadline : Nat) :=
  network.cheapestWithin energy ticks deadline [.slow,.express,.transfer] (· == 2) 5

#guard route 11 == .found 3 [.slow,.transfer]
#guard route 10 == .found 7 [.express,.transfer]
#guard route 6 == .unreachable

def arrivals := Std.HashMap.ofList [((0,0),0),((1,4),5),((1,8),1)]
def check (deadline : Nat) :=
  network.checkCostWithin energy ticks deadline [.slow,.express,.transfer] (· == 2) arrivals

#guard check 10 (.found 7 [.express,.transfer])
#guard !check 10 (.found 3 [.slow,.transfer])
#guard !check 11 (.found 7 [.express,.transfer])
#guard check 11 (.found 3 [.slow,.transfer])
end PlanningExamples.MinimizeEnergyUnderADeadline
```

`System.cheapestWithin` minimizes the first measure and caps the second. Both accept natural numbers, including zero. The deadline is inclusive. The final argument limits how many pairs of world state and usage the search expands. At the hub, four ticks and eight ticks spent represent different states.

Import `Gamelib.Verification.CostRoute.Budget` to verify a proposed result without running the search. For `checkCostWithin` and `checkCostWithinBy`, key each energy lower bound by the stop and elapsed ticks. The table records both arrivals at the hub. At ten ticks the slow route misses the deadline. At eleven ticks it meets the deadline, so the express route fails the minimum-cost check. A failed check can also mean that the table lacks evidence.

To cap the number of inputs, pass `fun _ _ _ => 1` as the second measure. `System.priced_one_iff` identifies the charge for a successful path with its length. `System.within_steps_iff` reduces the budget condition to an inclusive length bound.

`System.cheapestWithin_sound` states the guarantees in terms of the original replays. A cutoff bounds the cost of feasible paths from below. An unreachable result rules out every path meeting the deadline with the supplied actions. An invalid certificate gives no guarantee.

Use `network.capped ticks deadline` directly to track elapsed time with other searches. `System.capped_run_iff` proves that a replay succeeds exactly when the original replay succeeds within the cap. It preserves the final world state and the ordered signals. For resources that refill, model the balance in the world state.

## Compare time and energy across deadlines
%%%
tag := "planning-compare-time-and-energy-across-deadlines"
%%%

Use `System.tradeoffs` when you need the best alternatives for several budgets. Each plan records its price, usage and action list. The example uses energy as price and travel time as usage.

Import `Gamelib.Verification.CostRoute.Tradeoffs`.

```lean
namespace PlanningExamples.CompareTimeAndEnergyAcrossDeadlines
open Gamelib

inductive Trip where
  | walk | ride | wait
  deriving DecidableEq, Repr

def network : Gamelib.System Bool Trip Unit where
  initial := false
  step _ trip := some ⟨trip != .wait,[]⟩

def energy (_ : Bool) (a : Trip) (_ : Change Bool Unit) :=
  match a with | .walk => 2 | .ride => 5 | .wait => 0

def ticks (_ : Bool) (a : Trip) (_ : Change Bool Unit) :=
  match a with | .walk => 9 | .ride => 3 | .wait => 1

private def checkResult1 : Bool :=
  match network.tradeoffs energy ticks [.wait,.walk,.ride] id 1 with
    | .complete plans =>
      plans.length == 2 &&
      Tradeoff.bestWithin plans 9 == some ⟨2,9,[.walk]⟩ &&
      Tradeoff.bestWithin plans 4 == some ⟨5,3,[.ride]⟩ &&
      (Tradeoff.bestWithin plans 2).isNone
    | _ => false
#guard checkResult1

def bounds := Std.HashMap.ofList [(false,[(0,0)]),(true,[(2,9),(5,3)])]
def candidates : List (Tradeoff Trip) := [⟨2,9,[.walk]⟩,⟨5,3,[.ride]⟩]
def certify := network.certifyTradeoffs energy ticks [.wait,.walk,.ride] id
#guard certify bounds candidates == .complete candidates
#guard certify bounds candidates.tail == .invalidCertificate
#guard certify (bounds.erase true) candidates == .invalidCertificate
end PlanningExamples.CompareTimeAndEnergyAcrossDeadlines
```

Waiting returns to the same state, spends time and saves no energy. The search drops it. Each state stores pairs of price and resource usage. Queue entries also carry the path. A new label survives only if no existing label costs at most as much on both measures. If waiting changes later options, include the clock in the state.

At a given state, equal price and usage keep the first arrival. The search orders surviving labels by usage. As usage increases, price must decrease. To check a new arrival, the search looks up the highest usage that still fits. If its price is low enough, that label covers the new arrival. Otherwise the search inserts the arrival and removes any labels it dominates.

Import `Gamelib.Verification.CostRoute.Tradeoffs.Certificate` to check saved candidates without running the search. Give `certifyTradeoffs` a list of lower bounds for each state. Each pair lists price first and usage second. In the example the initial pair covers waiting. The destination needs both pairs because walking saves energy and riding saves time. Omitting the walk leaves a feasible route uncovered. Use `certifyTradeoffsBy` when the input list depends on the current state.

The checker filters candidates before replay. For equal cost pairs it keeps the last candidate. Only the returned plans carry replay guarantees. Missing bounds or a failed replay can produce `.invalidCertificate`. A complete empty list rules out every goal path under the supplied inputs.

The verifier builds separate budget indexes from the proposed labels and finished plans. It checks coverage of the initial state, transitions and goal paths. It also replays every returned plan. The number of paths to replay and the number of available actions per state still affect total runtime.

`tradeoffs_sound` proves that every returned plan replays and that no two of them dominate each other. Every feasible path has a returned alternative at least as good on both measures. The final {ref "economy-minimize-two-costs"}[two-cost filter] keeps one representative per equal pair. `FrontierSpec.bestWithin` proves that the cheapest plan within an inclusive budget is optimal among all feasible paths.

`FrontierSpec.pair_iff` characterizes the cost pairs in a complete result. A pair appears exactly when some replay achieves it and no replay improves one measure without worsening the other.

A completed route can also rule out an entire branch. If both costs of the unfinished route already meet or exceed those of a completed route, no extension can improve either cost. The search checks this before counting an expansion. This can finish a search even when waiting creates infinitely many clock states.

Import `Gamelib.Verification.CostRoute.Tradeoffs`.

```lean
namespace PlanningExamples.CompareTimeAndEnergyAcrossDeadlines2
open Gamelib

def timer : Gamelib.System Nat Bool Unit :=
  ⟨0,fun t finish => some ⟨if finish then 1 else t+2,[]⟩⟩

def unitCost (_ : Nat) (_ : Bool) (_ : Change Nat Unit) := 1
def fare (t : Nat) (finish : Bool) (_ : Change Nat Unit) :=
  if finish && t == 0 then 2 else 0

#guard timer.tradeoffs unitCost unitCost [false,true] (· == 1) 1 ==
  .complete [⟨1,1,[true]⟩]
#guard timer.tradeoffs unitCost fare [false,true] (· == 1) 2 ==
  .complete [⟨1,2,[true]⟩,⟨2,0,[false,true]⟩]
end PlanningExamples.CompareTimeAndEnergyAcrossDeadlines2
```

In the second search, waiting once makes the trip free. Waiting twice cannot reduce the fare further. Both immediate departure and a single wait remain in the result.

The limit counts expansions of non-goal labels, including labels replaced later. A complete empty list rules out every goal path. A cutoff leaves the frontier unknown. An invalid certificate gives no guarantee. The number of incomparable labels can be large. Use `cheapestWithin` when you only need one deadline and want a lower bound on cutoff.

## Reuse local choices across budgets
%%%
tag := "planning-reuse-local-choices-across-budgets"
%%%

A route through room 1 saves energy, but takes two turns. The direct route to room 3 takes one turn. Room 2 has no exit, so any route through it fails even though the transition function accepts every destination.

Import `Gamelib.Verification.CostRoute.Tradeoffs`.

```lean
namespace PlanningExamples.ReuseLocalChoicesAcrossBudgets
open Gamelib

def rooms : Gamelib.System Nat Nat Empty :=
  ⟨0,fun _ destination => some ⟨destination,[]⟩⟩

def exits : Nat → List Nat
  | 0 => [1,2,3]
  | 1 => [3]
  | _ => []

def energy (s next : Nat) (_ : Change Nat Empty) :=
  if s == 0 && next == 3 then 9 else 2

def routes := rooms.tradeoffsBy energy (fun _ _ _ => 1) exits (· == 3) 3

private def checkResult1 : Bool :=
  match routes with
    | .complete plans =>
      plans.length == 2 &&
      Tradeoff.bestWithin plans 1 == some ⟨9,1,[3]⟩ &&
      Tradeoff.bestWithin plans 2 == some ⟨4,2,[1,3]⟩ &&
      (Tradeoff.bestWithin plans 0).isNone
    | _ => false
#guard checkResult1
end PlanningExamples.ReuseLocalChoicesAcrossBudgets
```

`tradeoffsBy_sound` proves coverage for every successful replay that uses an allowed action at each state. `FrontierBySpec.pair_iff` identifies the attainable cost pairs on the frontier. `FrontierBySpec.bestWithin` proves optimality at any inclusive budget, including budgets chosen after the search. Store the result once and query it with `Tradeoff.bestWithin`.

The expansion limit counts only labels the search expands. A cheaper arrival that also uses no more time can replace a queued label before its turn. Skipping that old entry costs no expansion. A cutoff leaves the set of alternatives unknown.

## Query many budgets
%%%
tag := "planning-query-many-budgets"
%%%

Build a `Tradeoff.index` once when a menu or a balance test asks about the same plans at many budgets. The index returns the cheapest affordable plan, including the original action list.

Import `Gamelib.Verification.CostRoute.Tradeoffs.Plans`.

```lean
namespace PlanningExamples.QueryManyBudgets
open Gamelib

def plans : List (Tradeoff Nat) :=
  [⟨9,1,[3]⟩,⟨4,2,[1,3]⟩,⟨2,5,[1,2,3]⟩]
def costs := Tradeoff.index plans

#guard costs.minimum == some 1
#guard costs.lookup 0 == none
#guard costs.lookup 2 == some ⟨4,2,[1,3]⟩
#guard costs.lookup 5 == some ⟨2,5,[1,2,3]⟩
end PlanningExamples.QueryManyBudgets
```

`Tradeoff.lookup_index` proves agreement with `Tradeoff.bestWithin` for every list and budget. If several affordable choices have the same lowest price, the earliest in the input wins. An empty index has no minimum and returns `none` for every budget.

For other types, use `BudgetIndex.build price usage choices` with two natural-number measures. `BudgetIndex.minimum_iff` characterizes feasibility. `BudgetIndex.lookup_any_le` proves that the selected price meets a second cap exactly when some input meets both caps. Building the index takes O(n log n) time and stores O(n) entries. Each lookup follows one branch at each level of a balanced tree in O(log n) time. For a single query, `Tradeoff.bestWithin` takes one linear scan after filtering.

If the list already gives the priority order, use `BudgetIndex.inOrder usage choices`. For example, with costs `[7,2,5,1]` and a budget of 6, it selects 2. `lookup_inOrder` proves agreement with the first affordable item in the list.

# Find the maximum reachable value
%%%
tag := "planning-find-the-maximum-reachable-value"
%%%

A meter starts at zero and holds up to five charges. An input either adds two charges or empties the meter. Two inputs reach four. Three reach five, and further inputs cannot exceed it.

Import `Gamelib.Verification.Reachability.Peak`.

```lean
namespace PlanningExamples.FindTheMaximumReachableValue
open Gamelib

def meter : Gamelib.System Nat Bool Unit :=
  ⟨0,fun s add => some ⟨if add then min 5 (s+2) else 0,[]⟩⟩

#guard meter.peak [false,true] 2 id == .throughLimit 4 [true,true]
#guard meter.peak [false,true] 3 id == .exact 5 [true,true,true]
#guard meter.peak [false] 3 id == .exact 0 []

def buttons (s : Nat) := if s < 4 then [true,false] else [false]
#guard meter.peakBy buttons 1 id == .throughLimit 2 [true]
#guard meter.peakBy buttons 2 id == .exact 4 [true,true]

example (s : Nat) (reachable : meter.Reachable s) : s ≤ 5 := by
  have result : meter.peak [false,true] 3 id = .exact 5 [true,true,true] := by native_decide
  exact meter.peak_le result (fun _ _ a _ _ => by cases a <;> simp) reachable
end PlanningExamples.FindTheMaximumReachableValue
```

Supply actions, an inclusive input limit and a state measurement with a total order. The search includes the initial state. `System.peak_sound` proves that the returned path reaches the reported value with the fewest actions. If several shortest paths reach the maximum, any one can appear.

Use `peakBy` when the available inputs depend on the state. Here the charge button disappears at four. The exact maximum drops to four even though the transition function still accepts another charge. `peakBy_sound` bounds replays that respect the buttons. To apply `peakBy_le` to the full system, prove that every reachable state offers each input its transition function accepts.

An `.exact` result bounds all finite replays over the supplied actions. A `.throughLimit` result bounds replays up to the input limit. Treat `.invalidCertificate` as inconclusive. Use `System.peak_le` with an action coverage proof to extend an exact maximum to all reachable states. The example uses `native_decide` for the concrete computation.
