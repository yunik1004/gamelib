import VersoManual
import Gamelib.AI.Flock
import Gamelib.AI.Perception
import Gamelib.AI.Routine
import Gamelib.Core.Probability.Expectation
import Gamelib.Logic.Ranking
import Gamelib.Simulation.Policy
import Gamelib.Space.Hex
import Gamelib.Space.Itinerary
import Gamelib.Tactic.Brief.Topic
import Gamelib.Space.Navigation
import Gamelib.Space.Network
import Gamelib.Space.Network.Cost
import Gamelib.Space.Route
import Gamelib.Verification.Orbit.Basic
import Gamelib.Verification.Reachability.Search

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Planning routes and AI behavior" =>
%%%
tag := "planning"
%%%

* Senses and targets: {ref "planning-hear-signal"}[a sound], {ref "planning-rank-target"}[a target] and {ref "planning-patrol"}[a shared sighting].
* Routes: {ref "planning-nearest-exit"}[the nearest exit], {ref "planning-route-cost"}[travel times], {ref "planning-blocked-route"}[a closed door] and {ref "planning-hex"}[hex cells].
* Groups: {ref "planning-shared-routes"}[a limit on a shared route] and {ref "verification-itinerary"}[exits that several people use].
* Behavior: {ref "planning-resume-or-interrupt-a-running-behavior"}[a behavior that resumes] and {ref "planning-counterattack"}[a counterattack].

For plans with costs, see {ref "search"}[search for plans]. For rooms without an exit, see {ref "traps"}[traps].

# Choose a sound for a guard to investigate
%%%
tag := "planning-hear-signal"
%%%

A corridor carries sound from room 0 toward room 3. A guard in room 2 hears a bell two doors away and a knock one door away. A third sound comes from room 3, against the direction of the edges.

Import `Gamelib.Space.Navigation`.

```lean
namespace PlanningExamples.Guard
open Gamelib

def corridor : Network Nat := ⟨fun n => if n < 3 then [n+1] else []⟩
def sounds : List (Stimulus Nat) := [⟨"bell",0,2⟩, ⟨"knock",1,1⟩, ⟨"alarm",3,5⟩]

#guard (perceive corridor 2 sounds).map Stimulus.id == some "knock"
#guard (perceive corridor 2 [⟨"alarm",3,5⟩]).isNone

-- Both sounds originate in room 0. Only the bell reaches room 2.
def shared : List (Stimulus Nat) := [⟨"alarm",0,1⟩, ⟨"bell",0,2⟩]
#guard (perceive corridor 2 shared).map Stimulus.id == some "bell"

def remembered : Memory String := ⟨"knock",10⟩
def investigate : Gate String := ⟨["on duty"], ["locked"], [["bell"], ["knock"]]⟩
def canLeave (now : Nat) (facts : List String) :=
  investigate.opened (facts ++ (remembered.recall now).toList)

#guard canLeave 9 ["on duty"]
#guard !canLeave 9 ["on duty", "locked"]
#guard !canLeave 10 ["on duty"]
end PlanningExamples.Guard
```

{name Gamelib.perceive}`perceive` measures the shortest directed path from each origin to the listener. A signal at exactly its radius qualifies. The nearest wins, with ties broken by ascending ID and then input order. {name Gamelib.perceive_eq_none_iff}`perceive_eq_none_iff` characterizes silence. {name Gamelib.perceive_spec}`perceive_spec` proves that the chosen signal comes from the input and reaches the listener. It ranks at least as high as every other signal that reaches the listener. Compiled code searches once per origin up to the largest radius there and keeps one candidate while it scans the signals.

The alarm in room 0 falls short, although the bell from the same room does not. {name Gamelib.Network.distance_restrict}`Network.distance_restrict` shows that filtering the distance by a smaller radius gives the same result as a shorter search.

{name Gamelib.Memory.recall}`Memory.recall` forgets the sound at tick 10. {name Gamelib.Gate.opened}`Gate.opened` checks every required fact, rejects any forbidden fact and accepts either sound. With no alternative paths the guard only checks the required and forbidden facts.

# Choose a target by distance and health
%%%
tag := "planning-rank-target"
%%%

A sentry prefers the nearest enemy. Among enemies at the same distance, it chooses the one with the least health. If both values tie, the earlier entry wins.

Import `Gamelib.Logic.Ranking`.

```lean
namespace PlanningExamples.Targets
open Gamelib

structure Target where
  name : String
  distance : Nat
  health : Nat

def prefer : Target → Target → Bool :=
  preferBy [ascending Target.distance, ascending Target.health]

def enemies : List Target :=
  [⟨"scout",4,1⟩, ⟨"guard",2,8⟩, ⟨"archer",2,3⟩, ⟨"rider",2,3⟩]

#guard (bestBy? prefer enemies).map Target.name == some "archer"
#guard (bestBy? prefer []).isNone
end PlanningExamples.Targets
```

{name Gamelib.preferBy}`preferBy` compares keys from left to right. {name Gamelib.ascending}`ascending` puts smaller values first. {name Gamelib.bestBy?}`bestBy?` compares each new candidate with the current winner. A strict comparison would replace the winner on a tie.

For a total, transitive comparator, {name Gamelib.bestBy?_eq_head?_mergeSort}`bestBy?_eq_head?_mergeSort` proves that the scan returns the first entry of a stable sort. {name Gamelib.bestBy?_spec}`bestBy?_spec` proves that a result belongs to the input and wins or ties against every candidate.

# Route around a blocked hex
%%%
tag := "planning-hex"
%%%

Use {name Gamelib.Hex.distance}`Hex.distance` to count steps on an open grid. The two coordinates
give the position along two axes of the grid. The direct route takes two steps.
Block the middle tile with {name Gamelib.Hex.network}`Hex.network`. A unit with two moves
cannot reach the target this turn. A unit with three moves can go around the tile.

Import `Gamelib.Space.Hex`.

```lean
namespace PlanningExamples.HexRoute
open Gamelib

def start : Hex := ⟨0, 0⟩
def target : Hex := ⟨2, 0⟩
def rock : Hex := ⟨1, 0⟩
def field := Hex.network (fun tile => tile != rock)

#guard start.distance target == 2
#guard field.distance start target 2 == none
#guard field.distance start target 3 == some 3
#guard field.distance rock rock 0 == some 0

end PlanningExamples.HexRoute
```

The last check uses no edges. Check the starting tile before the search if a unit
cannot occupy a blocked tile.

# Check which rooms are beyond a patrol radius
%%%
tag := "planning-patrol-radius"
%%%

A guard can cross two doors per turn. Room 2 is exactly in range. Room 3 takes another step, and no hallway leads to room 4. Both rooms appear in the result because the search stops at the patrol radius.

Import `Gamelib.Space.Network`.

```lean
namespace PlanningExamples.Patrol
open Gamelib

def halls : Network Nat := ⟨fun n => if n < 3 then [n + 1, n + 1] else []⟩

#guard halls.distance 0 2 2 == some 2
#guard (halls.distance 0 3 2).isNone
#guard halls.unreachable 0 [3, 1, 4, 3, 0] 2 == [3, 4, 3]

example : halls.Walk 0 2 2 ∧ ∀ n, halls.Walk 0 2 n → 2 ≤ n := by
  exact ((halls.distance_eq_some_iff 0 2 2 2).mp (by decide)).2

example : ∀ n, halls.Walk 0 3 n → 2 < n := by
  exact (halls.distance_eq_none_iff 0 3 2).mp (by decide)

example (targets : List Nat) (limit : Nat) :
    halls.unreachable 0 targets limit =
      targets.filter (fun t => (halls.distance 0 t limit).isNone) := by
  rw [Network.unreachable_eq_filter]

end PlanningExamples.Patrol
```

Count each directed door crossing as one edge. {name Gamelib.Network.Walk}`Network.Walk` records the exact number of edges. Use {name Gamelib.Network.distance_eq_some_iff}`distance_eq_some_iff` to prove that two crossings suffice for room 2 and that no shorter route exists. With {name Gamelib.Network.distance_eq_none_iff}`distance_eq_none_iff`, the failed search for room 3 rules out routes of at most two crossings. A longer route can still reach it.

For several targets, {name Gamelib.Network.unreachable}`unreachable` checks all of them in one search and keeps both entries for room 3 in input order.

# Find the nearest exit and replay the route
%%%
tag := "planning-nearest-exit"
%%%

The player starts in room 0. The first corridor leads to exit 7 in three moves. Exits 5 and 6 each take two moves. The map lists room 2 before room 1, so the player heads to exit 6.

Import `Gamelib.Space.Route`.

```lean
namespace PlanningExamples.NearestExit
open Gamelib

def rooms : Network Nat := ⟨fun room => match room with
  | 0 => [3, 2, 1]
  | 3 => [4]
  | 4 => [7]
  | 2 => [6]
  | 1 => [5]
  | _ => []⟩

def isExit (room : Nat) := [5, 6, 7].contains room

#guard rooms.route 0 isExit 3 == some [2, 6]
#guard rooms.route 0 isExit 2 == some [2, 6]
#guard rooms.route 0 isExit 1 == none
#guard rooms.route 6 isExit 0 == some []
#guard (rooms.route 0 isExit 2).bind (rooms.follow 0) == some 6
#guard rooms.follow 0 [2, 5] == none

def patrol : Network Nat := ⟨fun n => if n == 0 then [1] else [0]⟩
#guard patrol.route 0 (· == 0) 2 == some []
#guard patrol.returnRoute? 0 1 == none
#guard patrol.returnRoute? 0 2 == some [1, 0]
#guard rooms.returnRoute? 0 3 == none

example (dst limit : Nat) :
    (rooms.route 0 (· == dst) limit).map List.length = rooms.distance 0 dst limit :=
  rooms.route_length_eq_distance 0 dst limit

end PlanningExamples.NearestExit
```

A patrol must move before it can return. Use {name Gamelib.Network.returnRoute?}`returnRoute?`
to find a shortest trip back to the start with at least one edge.
The patrol needs two steps. The exit map has no door back to room 0.
{name Gamelib.Network.returnRoute?_minimal}`returnRoute?_minimal` compares the result with every positive-length walk back to the start.
{name Gamelib.Network.returnRoute?_none_iff}`returnRoute?_none_iff` rules out such walks within the limit when the search fails.

{name Gamelib.Network.route}`Network.route` counts edges and includes the limit. It uses a hash set to track visited rooms. The steps omit the starting room, so an empty route succeeds when the player already stands at an exit. Pass the start and steps to {name Gamelib.Network.follow}`Network.follow` to check each door. Room 2 has no door to room 5, so that replay fails.

{name Gamelib.Network.route_sound}`route_sound` guarantees that replay reaches a matching room. {name Gamelib.Network.route_le}`route_le` bounds the number of moves by the search limit. {name Gamelib.Network.route_minimal}`route_minimal` rules out a shorter route to any matching room. By {name Gamelib.Network.route_none_iff}`route_none_iff`, a failed search rules out exits within the limit. Use {name Gamelib.Network.follow_walk}`follow_walk` to turn a successful replay into a walk of the same length.

# Compare travel times on proposed routes
%%%
tag := "planning-route-cost"
%%%

A direct trip from the depot to the dock takes nine minutes.
The two roads through the yard take three minutes each.
Each list starts with the first stop after the depot.

Import `Gamelib.Space.Network.Cost`.

```lean
namespace PlanningExamples.Dock
open Gamelib

def roads : Network Nat := ⟨fun
  | 0 => [1,2]
  | 1 => [2]
  | _ => []⟩

def minutes (a b : Nat) := if a == 0 && b == 2 then 9 else 3

#guard roads.routeCost? 0 [2] minutes == some 9
#guard roads.routeCost? 0 [2,1] minutes == none
#guard roads.cheapestRoute? 0 (· == 2) [[2],[1],[1,2]] minutes == some ([1,2],6)
#guard roads.cheapestRoute? 0 (· == 2) [[1],[2,1]] minutes == none
end PlanningExamples.Dock
```

{name Gamelib.Network.routeCost?}`routeCost?` checks each road before it adds the cost.
{name Gamelib.Network.cheapestRoute?}`cheapestRoute?` also checks the destination.
It compares only the routes you supply. The first route wins a tie.
An empty route costs zero and qualifies only if the start meets the destination test.

# Update terrain on a return trip
%%%
tag := "planning-track-return"
%%%

A wheel crosses soft ground between two plots. The first crossing leaves a rut.
The return trip takes three ticks through the rut. Both directions share the same ground.

Import `Gamelib.Space.Network.Cost`.

```lean
namespace PlanningExamples.Rut
open Gamelib

def plots : Network Nat := ⟨fun
  | 0 => [1]
  | 1 => [0]
  | _ => []⟩

structure Ground where
  rut : Bool := false
  ticks : Nat := 0
  deriving BEq

def cross (g : Ground) (_from _to : Nat) : Ground :=
  ⟨true,g.ticks + if g.rut then 3 else 1⟩

#guard plots.foldRoute? 0 [1,0] {} cross == some (0,⟨true,4⟩)
#guard plots.foldRoute? 0 [1,2] {} cross == none
end PlanningExamples.Rut
```

{name Gamelib.Network.foldRoute?}`foldRoute?` passes the current state and both endpoints to each update.
A missing edge gives no result. The graph stays fixed during the trip.
{name Gamelib.Network.foldRoute?_append}`foldRoute?_append` lets you resume with the last node and state.
{name Gamelib.Network.foldRoute?_fst}`foldRoute?_fst` gives the same destination as ordinary replay.

# Check shared routes against a capacity limit
%%%
tag := "planning-shared-routes"
%%%

Two districts draw power through the same line from node 0 to node 1.
Each branch can carry its own load. The shared line needs seven units.
Use {name Gamelib.Network.RouteLoad}`Network.RouteLoad` for each route.
Give the starting node, the destinations in order and the units per period.

Import `Gamelib.Space.Route`.

```lean
namespace PlanningExamples.Power
open Gamelib

def grid : Network Nat := ⟨fun n => match n with
  | 0 => [1]
  | 1 => [2,3]
  | _ => []⟩
def demand : List (Network.RouteLoad Nat) := [⟨0,[1,2],4⟩,⟨0,[1,3],3⟩]
#guard Network.edgeLoad demand (0,1) == 7
#guard grid.failedEdges (fun _ _ => 6) demand == [(0,1)]
#guard grid.failedEdges (fun _ _ => 7) demand == []
#guard grid.failedEdges (fun _ _ => 7) [⟨2,[1],1⟩] == [(2,1)]
end PlanningExamples.Power
```

{name Gamelib.Network.failedEdges}`Network.failedEdges` lists missing and overloaded edges in first traversal order.
Each crossing adds the full load, even on a repeated visit. The reverse direction has its own limit.
{name Gamelib.Network.mem_failedEdges}`Network.mem_failedEdges` gives the failure conditions for one edge.
Check each period separately. The check evaluates the supplied routes and does not select a new path.

# Reroute after a door closes
%%%
tag := "planning-blocked-route"
%%%

The player has reached room 3 when the door to exit 4 locks. Keep the two moves already spent and find an exit from room 3. The blocked move costs nothing in this example.

Import `Gamelib.Space.Route`.

```lean
namespace PlanningExamples.LockedDoor
open Gamelib

def building (locked : Bool) : Network Nat := ⟨fun room => match room with
  | 0 => [2]
  | 2 => [3]
  | 3 => if locked then [5] else [4, 5]
  | 5 => [6]
  | _ => []⟩

def isExit (room : Nat) := room == 4 || room == 6
def planned := [2, 3, 4]
def current := building true

#guard (building false).route 0 isExit 4 == some planned
theorem blocked : current.followChecked 0 planned = .error ⟨2, 3, 4⟩ := rfl

def reroute (budget : Nat) : Option (List Nat) :=
  match current.followChecked 0 planned with
  | .ok room => if isExit room && planned.length ≤ budget then some planned else none
  | .error e => do
    guard (e.index ≤ budget)
    let detour ← current.route e.source isExit (budget - e.index)
    return planned.take e.index ++ detour

#guard reroute 3 == none
#guard reroute 4 == some [2, 3, 5, 6]
#guard (reroute 4).bind (current.follow 0) == some 6

example (detour : List Nat) :
    current.follow 0 ([2, 3] ++ detour) = current.follow 3 detour := by
  exact current.follow_replace blocked detour

end PlanningExamples.LockedDoor
```

{name Gamelib.Network.followChecked}`followChecked` reports the first blocked edge. The zero-based index in {name Gamelib.Network.BlockedEdge}`BlockedEdge` counts valid moves before that edge. By {name Gamelib.Network.followChecked_error_iff}`followChecked_error_iff`, replaying that prefix reaches the reported source. With four moves in total, the player can spend the remaining two on the detour.

Use {name Gamelib.Network.follow_append}`follow_append` to split replay at the join. After a blocked move, {name Gamelib.Network.follow_replace}`follow_replace` lets you check any detour from room 3. The result is the same as replaying the revised route from room 0. {name Gamelib.Network.followChecked_ok_iff}`followChecked_ok_iff` relates a successful check to the room returned by {name Gamelib.Network.follow}`follow`.

# Resume or interrupt a running behavior
%%%
tag := "planning-resume-or-interrupt-a-running-behavior"
%%%

A station accepts work while open. An AI tick starts work, then an external action closes the station. A sequence that resumes the work skips the opening check on the next tick. Search for a state where the next AI action would be rejected.

Import `Gamelib.AI.Routine`, `Gamelib.Verification.Reachability.Search`.

```lean
namespace PlanningExamples.ResumeOrInterruptARunningBehavior
open Gamelib

inductive Action where
  | work | close
  deriving DecidableEq, Repr

def station : Gamelib.System Bool Action Unit where
  initial := true
  step isOpen a := match a with
    | .close => some ⟨false,[]⟩
    | .work => if isOpen then some ⟨true,[]⟩ else none

def ready : Routine Bool Action Unit := Routine.leaf (Behavior.condition id)

def job : Routine Bool Action Nat where
  initial := 0
  tick n _ := if n < 2 then (.running .work,n+1) else (.success,0)

def resumeJob := ready.sequence .resume job
def checkAgain := ready.sequence .reactive job
def inputs : List (Routine.Input Action) := [.tick,.external .close]

#guard (resumeJob.system station).findRoute inputs 2 (resumeJob.rejected station) ==
  .found [.tick,.external .close]
#guard (checkAgain.system station).findRoute inputs 5 (checkAgain.rejected station) ==
  .unreachable
end PlanningExamples.ResumeOrInterruptARunningBehavior
```

`Routine.step` resets memory on success or failure. A running leaf requests one action and supplies its next memory. A sequence advances on success. A selector advances on failure. Both try the next child in the same tick. Nest binary nodes to choose a mode at each decision.

- In `.resume` mode a running right child continues directly.
- In `.reactive` mode the left child starts again. If it still lets the right child run, the right child keeps its progress. Otherwise the right child loses that progress. A higher-priority action can interrupt a selector this way.

Use `trace` for a supplied list of observations. It returns the statuses and final memory. Use `system` to apply actions and search the combined world and memory states. An external action leaves the memory unchanged. A terminal tick leaves the world unchanged and emits no signals. The path to `rejected` stops just before the rejected tick.

`run_world` proves that every accepted input trace has a replay in the original system with the same final world state and signals. The search above covers AI ticks and external closures. Include every external input of interest and check for `.cutoff` when the search limit may leave states unexplored.

## Detect a routine that keeps running
%%%
tag := "planning-detect-a-routine-that-keeps-running"
%%%

An attendant visits stations 1, 2 and 3, then returns to station 1. Its memory records the station. The world accepts every action and stays unchanged.

Import `Gamelib.AI.Routine`.

```lean
namespace PlanningExamples.DetectARoutineThatKeepsRunning
open Gamelib

def world : Gamelib.System Unit Nat Unit :=
  ⟨(),fun _ _ => some ⟨(),[]⟩⟩

def patrol : Routine Unit Nat Nat where
  initial := 0
  tick station _ :=
    (.running station,if station == 3 then 1 else station+1)

#guard patrol.inspect world 3 == .cutoff ((),3)
#guard patrol.inspect world 4 == .cycle 1 4 ((),1)

def shift : Routine Unit Nat Nat where
  initial := 0
  tick station _ :=
    if station == 3 then (.success,0) else (.running station,station+1)

#guard shift.inspect world 4 == .stopped 3 ((),3) .success
end PlanningExamples.DetectARoutineThatKeepsRunning
```

`Routine.inspect` runs from the initial world and memory without external inputs. Include any clock, random seed or pending event that affects the next decision in the state. Signals are outputs. If they affect later choices, model their effects in the world transition.

- `.stopped i state reason` records the state before attempt `i`, counting from zero. The reason is success, failure or a rejected action.
- `.cycle i j state` means the first repeat occurred after `j` accepted actions. The period is `j - i`. A repeat at the limit still counts. `Routine.cycle_running` proves every future tick requests an accepted action. A patrol may require this behavior. A finite job may forbid it.
- `.cutoff state` leaves the next decision unknown. A limit of zero always returns the initial state this way.

For other deterministic systems, use `Orbit.scan next start limit`. Return `.ok state` to continue or `.error reason` to stop. The scan stores the first index of each visited state. `Orbit.scan_spec` proves that all states before the first repeat are distinct. `Orbit.periodic` and `Orbit.forever` show that the cycle repeats indefinitely.

## Query a distant tick
%%%
tag := "planning-query-a-distant-tick"
%%%

A moving platform visits stops 0 and 1 once, then cycles through stops 2, 3 and 4. Cache the first five transitions to query any later tick.

Import `Gamelib.Verification.Orbit.Basic`.

```lean
namespace PlanningExamples.QueryADistantTick
open Gamelib

def platform (stop : Nat) : Except Unit Nat :=
  .ok (if stop == 4 then 2 else stop+1)

def route := Orbit.prepare platform 0 5
#guard route.result == .cycle 2 5 2
private def checkResult1 : Bool :=
  match route.get? (10^30) with
    | some (.ok 4) => true
    | _ => false
#guard checkResult1
#guard ((Orbit.prepare platform 0 4).get? 5).isNone
end PlanningExamples.QueryADistantTick
```

`Orbit.prepare` records each state before an accepted transition. The table's `result` holds the final observation. `get?` uses the period to index the array and never calls the transition function again. `Orbit.get?_spec` proves agreement with direct execution for tables produced by `prepare`.

Tick zero is the initial state. A stop at index `i` leaves the state at tick `i` available as `some (.ok state)`. From tick `i+1` onward the answer is `some (.error reason)`. A cutoff leaves only ticks strictly beyond the limit unknown (`none`). Use `Routine.timeline` for the same queries on an autonomous AI. Its states pair the world with the routine's memory.

# Share a sighting across a patrol
%%%
tag := "planning-patrol"
%%%

A wall blocks the rear guard's view of an intruder. The forward guard reports the intruder once. Both guards steer from the same snapshot, so neither reacts to a position reached during this tick.

Import `Gamelib.AI.Perception`, `Gamelib.AI.Flock`.

```lean
namespace PlanningExamples.Patrol
open Gamelib

def patrol (front : Bool) : Flock.Member :=
  ⟨⟨if front then 4 else 0,0,0⟩,⟨0,0,0⟩⟩
def view (front : Bool) : Sight := ⟨(patrol front).position,⟨1,0,0⟩,8,1/2⟩
def wall : Box3 := ⟨⟨2,-1,-1⟩,⟨2,1,1⟩⟩
def intruder : Vec3 := ⟨6,1,0⟩
def alerts := Sight.shared [view false,view true] [wall] id [intruder]
#guard !(view false).sees [wall] intruder
#guard alerts == [intruder]

def regroup : Flock := ⟨5,1,1,0,2,1⟩
def next := if alerts.isEmpty then [] else regroup.step [false,true] patrol
#guard next.map (fun p => p.2.position.x) == [1,3]

end PlanningExamples.Patrol
```

# Plan around a counterattack
%%%
tag := "planning-counterattack"
%%%

Holding the gate earns one point and ends the encounter. Charging earns three points but lets the opponent retaliate for a loss of four. The first turn alone favors charging. Looking two turns ahead favors holding.

Import `Gamelib.Simulation.Policy`, `Gamelib.Core.Probability.Expectation`.

```lean
namespace PlanningExamples.Gate
open Gamelib

def gate : Gamelib.Process Nat Bool where
  actions := [false,true]
  step
    | 0, false => some (.certain (2,1))
    | 0, true => some (.certain (1,3))
    | 1, retaliate => some (.certain (2,if retaliate then -4 else 0))
    | _, _ => none

def opening (depth : Nat) :=
  (gate.minimax (· != 1) [0,1,2] depth).toOption.bind (·.get? 0)

#guard opening 1 == some ⟨some true,3⟩
#guard opening 2 == some ⟨some false,1⟩

end PlanningExamples.Gate
```

# Check every route through shared exits
%%%
tag := "verification-itinerary"
%%%

A shortcut skips the stairs. Both paths reach the same door before the last room. Check the two paths separately and reuse the last room.

Import `Gamelib.Space.Itinerary`.

```lean
namespace VerificationExamples.Itinerary
open Gamelib

def rooms : Network Nat := ⟨fun n => [n+1,n+2]⟩
def stages : List (Network.Stage Nat) :=
  [⟨2,[[2],[1,2]]⟩,⟨4,[[4],[3,4]]⟩]

#guard rooms.itinerary? 0 stages == some 4
#guard rooms.itinerary? 0 [⟨2,[[2],[1]]⟩] == none

example (path : List Nat) (selected : Network.Selection stages path) :
    rooms.follow 0 path = some 4 :=
  (rooms.itinerary?_spec (entry := 0) (finish := 4) (stages := stages)
    (by decide)).2 path selected
end VerificationExamples.Itinerary
```

{name Gamelib.Network.itinerary?}`Network.itinerary?` rejects a stage without alternatives. {name Gamelib.Network.itinerary?_spec}`Network.itinerary?_spec` covers every combination of listed paths. If the door requires a key, include key ownership in the node. A room number alone only checks connectivity.
