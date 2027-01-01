import VersoManual
import Gamelib.Simulation.Equilibrium
import Gamelib.Simulation.Strategy
import Gamelib.Verification.Generation.Audit
import Gamelib.Verification.Markov.Deadline
import Gamelib.Verification.Markov.Passage
import Gamelib.Verification.Markov.Power
import Gamelib.Verification.Markov.Stationary
import Gamelib.Verification.Model
import Gamelib.Verification.Model.LinearTime
import Gamelib.Verification.Model.Replay
import Gamelib.Verification.Model.Shortest
import Gamelib.Verification.Model.Softlock
import Gamelib.Verification.Model.SoftlockInputs
import Gamelib.Verification.Model.System
import Gamelib.Verification.Model.Witness

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Checking finite games" =>
%%%
tag := "finite"
%%%

A finite game has a list of states or outcomes, so Lean can calculate exact answers.

* Progress: {ref "finite-compare-possible-and-inevitable-progress"}[possible and inevitable progress] and {ref "finite-replay-a-progress-failure"}[a replay of a failure].
* Strategies: {ref "finite-check-a-strategy-profile"}[a strategy profile] and {ref "finite-find-mixtures-beyond-two-choices"}[mixed choices].
* Chances over time: {ref "finite-estimate-progression-and-audit-generated-content"}[progress under fixed chances], {ref "verification-markov-power"}[a distant probability] and {ref "finite-which-outcome-comes-first"}[which outcome comes first].

For drop tables, see {ref "rewards"}[random rewards]. For repeated draws, see {ref "attempts"}[attempts and guarantees].

# Compare possible and inevitable progress
%%%
tag := "finite-compare-possible-and-inevitable-progress"
%%%

Import `Gamelib.Verification.Model`.

```lean
namespace FiniteExamples.ComparePossibleAndInevitableProgress
open Gamelib

def lobby : Model Bool := ⟨[false,true],fun done => if done then [] else [false,true]⟩
#guard lobby.playable false id
#guard lobby.holds false (.af (.atom id)) == some false
#guard lobby.deadlocks id == []

def waiting : Lasso Bool := ⟨[],false,[]⟩
#guard waiting.follows lobby
#guard !waiting.holds (.eventually (.atom id))
#guard !waiting.weakFair (fun _ => true) id
end FiniteExamples.ComparePossibleAndInevitableProgress
```

Players can always finish from the lobby. They can also wait forever. `Model.playable` checks AG EF goal, meaning every reachable state has some route to a goal. AF goal requires every path to visit a goal.

Declare distinct states and include all successors. `holds` returns `none` for invalid graphs or undeclared starts. Use `System.model` to supply the state and action lists for an existing system. Include any relevant history in the state. Ensure equal states hash equally.

Import `Gamelib.Verification.Model.System` for `System.model_path_iff_run`. Each graph path corresponds to an accepted input sequence using only the listed actions, and every such sequence yields a path. The list of states controls validation. It does not restrict which transitions the step function can compute.

With `Gamelib.Verification.Model`, use `System.model_playable_iff` to reason about continuations. On a valid graph with a declared initial state, every accepted recording must admit a continuation to the goal. Both sequences use the chosen actions. Omitting an action can hide a trap or remove an escape route.

:::table +header
*
  * CTL operator
  * Condition
*
  * `ex`, `ax`
  * Some or every successor satisfies the formula.
*
  * `ef`, `af`
  * Some or every path eventually satisfies it, possibly now.
*
  * `eg`, `ag`
  * Some or every path satisfies it at every position.
*
  * `eu`, `au`
  * On some or every path, the second formula eventually holds and the first holds until then.
:::

Temporal evaluation repeats the last state at dead ends. Call `deadlocks` separately to list nonterminal states with no outgoing edges, including unreachable ones. Until checks propagate backward from the goal set. The order of the result has no semantic meaning.

For LTL, supply a finite stem and a nonempty loop. `Lasso.follows` checks the edges, including the return to the loop start. `Lasso.holds` evaluates one infinite trace. `weakFair` requires recurring execution when continuously enabled on the loop. `strongFair` requires recurring execution when enabled anywhere on the loop. Encode execution in state labels. Fairness checks do not filter CTL paths.

Use `Lasso.evaluate` to check a formula at a specific tick. Here the run starts at 0 and repeats 1, 2, 3. At tick 3, the next state is 1. The until condition fails at tick 2 because neither operand holds there.

Import `Gamelib.Verification.Model.Replay`.

```lean
namespace FiniteExamples.ComparePossibleAndInevitableProgress2
open Gamelib

def route : Lasso Nat := ⟨[0],1,[2,3]⟩
def returnToOne : LTL Nat := .untilOp (.atom (· == 3)) (.atom (· == 1))

#guard !route.evaluate returnToOne 2
#guard route.evaluate returnToOne 3
example : returnToOne.Holds route.read 3 :=
  (route.evaluate_iff returnToOne 3).mp (by decide)
end FiniteExamples.ComparePossibleAndInevitableProgress2
```

For each until expression, the evaluator scans backward over the stem and two copies of the loop. A later witness can move back one loop at a time until it fits in that window. `Lasso.evaluate_iff` covers arbitrary ticks, and `Lasso.holds_iff` specializes it to tick zero.

# Prove a bound for unbounded play
%%%
tag := "finite-prove-a-bound-for-unbounded-play"
%%%

Import `Gamelib.Verification.Model`.

```lean
namespace FiniteExamples.ProveABoundForUnboundedPlay
open Gamelib

def meter : Gamelib.System Nat Bool Unit :=
  ⟨0,fun s up => some ⟨if up then min 2 (s+1) else s-1,[]⟩⟩
def cap : Check Nat := ⟨"limit",fun n => n ≤ 2⟩

example (s : Nat) (h : meter.Reachable s) : s ≤ 2 := by
  have ok := meter.certified [0,1,2] [false,true] cap (by decide)
    (fun a => by cases a <;> decide) h
  exact of_decide_eq_true ok
end FiniteExamples.ProveABoundForUnboundedPlay
```

The certificate checks initial membership, closure and the rule on the supplied states. The proof that the action list is exhaustive lets `System.certified` extend the result to arbitrary reachable states.

# Check a strategy profile
%%%
tag := "finite-check-a-strategy-profile"
%%%

Import `Gamelib.Simulation.Strategy`.

```lean
namespace FiniteExamples.CheckAStrategyProfile
open Gamelib

def duel : Contest Bool Bool := ⟨[false,true],[false,true],fun a b =>
  if a == b then (1,-1) else (-1,1)⟩
def coin := Distribution.percent [(true,50),(false,50)]
#guard duel.pureEquilibria.isEmpty
#guard duel.nash coin coin
#guard duel.balanced coin coin 0
end FiniteExamples.CheckAStrategyProfile
```

Give each player a list of choices and an independent distribution. `nash_iff` checks support and rules out strictly profitable unilateral pure deviations. `interior` solves the nondegenerate two-by-two indifference equations. A missing result leaves boundary equilibria and degenerate games open. Use `balanced` only when utilities have a shared scale. Equal expected payoffs alone do not establish strategic fairness.

For private information, give `Bayesian.strategic` a common prior, observation functions and named plans mapping observations to actions. The resulting contest compares ex ante payoffs over those plans. Supply all admissible plans before interpreting the check as exhaustive.

# Estimate progression under a fixed transition law
%%%
tag := "finite-estimate-progression-and-audit-generated-content"
%%%

Import `Gamelib.Verification.Markov.Passage`, `Gamelib.Verification.Markov.Stationary`.

```lean
namespace FiniteExamples.EstimateProgression
open Gamelib

def retry : Chain Bool := ⟨[false,true],fun done =>
  if done then .certain true else .percent [(true,25),(false,75)]⟩
#guard retry.hitting id == some [(false,⟨1,some 4⟩),(true,⟨1,some 0⟩)]
#guard retry.stationary == some [(false,0),(true,1)]
#guard retry.invariantLaw (fun done => if done then 1 else 0)
#guard !retry.invariantLaw (fun _ => 1/2)
end FiniteExamples.EstimateProgression
```

Use `Chain.hitting` for a fixed transition law. It identifies states with no route to the target, then solves rational linear equations for the remaining states. An outer `none` indicates an invalid model or failed solve. Inside a result, `expectedSteps = none` means the unconditional expected time is infinite because the hit probability is below one. The initial target takes zero steps. Only positive weights contribute edges.

`Chain.stationary` returns a unique stationary law when the normalized balance equations have a unique solution. A periodic chain can alternate forever. A chain with several absorbing classes can have many stationary laws. Use `Chain.invariantLaw` to check a proposed law. The dense solver uses quadratic storage and cubic arithmetic operations. Rational numerators and denominators can grow.

# Audit generated content
%%%
tag := "finite-generator-screen"
%%%

The generator assigns each map a weight. Map 0 fails the size check. The remaining maps have three distinct identifiers but only two layouts when the layout depends on parity.

Import `Gamelib.Verification.Generation.Audit`.

```lean
namespace FiniteExamples.GeneratorScreen
open Gamelib

def maps := Distribution.percent [(0,20),(1,20),(2,20),(3,40),(4,0)]
def valid : Check Nat := ⟨"nonempty",fun n => n > 0⟩
def checkedMaps := maps.screen [valid]

#guard checkedMaps.rejected == [(0,["nonempty"])]
#guard checkedMaps.acceptance == 4/5
#guard checkedMaps.accepted.map (·.entries) == some [(1,20),(2,20),(3,40)]
#guard checkedMaps.audit (· % 2) == ⟨[(0,["nonempty"])],4/5,2,3/8⟩
#guard checkedMaps.audit id == ⟨[(0,["nonempty"])],4/5,3,5/8⟩
#guard maps.audit [valid] id == checkedMaps.audit id
end FiniteExamples.GeneratorScreen
```

`screen` runs every rule once per positive-weight row. Rejected rows retain all messages in rule order. Repeated rows remain separate. `accepted` skips map 4 because its weight is zero. Use `maps.passing [valid]` to keep all matching rows when their combined weight is positive. `screen_expectation` proves that dropping zero weights preserves every conditional mean.

Reuse the screen to compare signatures without rerunning the checks. Among passing tickets, odd maps have probability `3/4` and even maps have probability `1/4`. Two independent draws have different parity with probability `3/8`. Comparing map IDs instead gives `5/8`. `audit_diversity` proves agreement with independent draws. With no passing tickets, `accepted` is `none`, and both the kind count and diversity are zero.

The audit covers the supplied table. For a rule that rejects softlocks, import `Gamelib.Verification.Model` and use {ref "finite-compare-possible-and-inevitable-progress"}[`Model.playable`].

# Replay a progress failure
%%%
tag := "finite-replay-a-progress-failure"
%%%

Find a shortest path to a room with no route to the exit.

Import `Gamelib.Verification.Model.Softlock`.

```lean
namespace FiniteExamples.ReplayAProgressFailure
open Gamelib

def fork : Model Nat := ⟨[0,1,2,3],fun s => match s with
  | 0 => [1,3]
  | 1 => [2]
  | 2 => [1]
  | _ => []⟩
def finish (s : Nat) := s == 3

#guard fork.playable? 0 finish == some false
#guard fork.playable? 9 finish == none
#guard fork.trapRegion? finish == some [1,2]
#guard fork.shortest 0 finish == some [3]
#guard (fork.softlock 0 finish).any fun w => w.path == [1] && fork.trapped 0 finish w
end FiniteExamples.ReplayAProgressFailure
```

The fork has an exit at state 3. Taking the other branch leaves the player cycling between 1 and 2. `Model.playable?` returns `some false` for that choice of starting state and `none` for an invalid graph or unknown start. `Model.playable` returns `false` in both cases.

`Model.trapRegion?` lists every state with no route to the goal in declaration order, including unreachable states. It returns `none` for an invalid model. `Model.mem_trapRegion` characterizes membership using paths.

Import `Gamelib.Verification.Model.Shortest` for `shortest` and `follow` alone. A path omits the start and includes the endpoint. Ties follow successor order. `Model.shortest_minimal` compares the edge count with any route that replays to a target.

On a valid model with a declared start, `Model.softlock_none_iff` proves that the search returns `none` exactly when `playable` passes. A witness gives the full trap region and a shortest path into it. `Model.softlock_minimal` compares the path with routes to any trapped state.

Now add a door from room 2 to the exit. The player can finish from every reachable room.
They can also keep choosing room 1 each time they return to room 2.

Import `Gamelib.Verification.Model.Witness`.

```lean
namespace FiniteExamples.OptionalLoop
open Gamelib

def rooms : Model Nat := ⟨[0,1,2,3],fun s => match s with
  | 0 => [1,3]
  | 1 => [2]
  | 2 => [1,3]
  | _ => []⟩
def finish (s : Nat) := s == 3

#guard rooms.playable? 0 finish == some true
#guard (rooms.avoiding 0 finish).any fun l => l.stem == [0] && l.loop == [1,2]
#guard (rooms.avoiding 3 finish).isNone

example (l : Lasso Nat) (found : rooms.avoiding 0 finish = some l) (i : Nat) :
    l.read i ≠ 3 := by
  simpa [finish] using Model.avoiding_never found i

end FiniteExamples.OptionalLoop
```

Use {name}`Gamelib.Model.avoiding` to find one infinite run that skips the goal.
The player visits room 0 once and then repeats rooms 1 and 2. The proof uses
{name}`Gamelib.Model.avoiding_never` to check every position in that run.
A trap would require a room with no route to the exit.
Both witness searches return `none` for an invalid model or an unknown start.

Import `Gamelib.Verification.Model.SoftlockInputs`.

```lean
namespace FiniteExamples.ReplayTrapInputs
open Gamelib

def rooms : Gamelib.System Nat String String :=
  ⟨0,fun s a => match s,a with
    | 0,"walk" | 0,"dash" => some ⟨1,[a]⟩
    | 1,"drop" => some ⟨2,["fall"]⟩
    | 1,"leave" => some ⟨3,["exit"]⟩
    | _,_ => none⟩
def buttons := ["dash","walk","drop","leave"]
def inputs := rooms.softlockInputs [0,1,2,3] buttons (· == 3)

#guard rooms.inputsForPath buttons 0 [1,2] == some ["dash","drop"]
#guard inputs == some ["dash","drop"]
#guard (inputs >>= rooms.replay).any fun c => c.state == 2 && c.signals == ["dash","fall"]

def menu : Nat → List String
  | 0 => ["walk"]
  | 1 => ["leave"]
  | _ => []

#guard rooms.inputsForPathBy menu 0 [1,3] == some ["walk","leave"]
#guard rooms.inputsForPathBy menu 0 [1,2] == none
#guard (rooms.modelBy [0,1,3] menu).playable? 0 (· == 3) == some true
#guard rooms.softlockInputsBy [0,1,3] menu (· == 3) == none
#guard rooms.certifiesBy [0,1,3] menu ⟨"avoid the drop",(· != 2)⟩
#guard !rooms.certifies [0,1,3] buttons ⟨"avoid the drop",(· != 2)⟩
end FiniteExamples.ReplayTrapInputs
```

Both `dash` and `walk` reach room 1. `inputsForPath` chooses the first matching button at each step. The recording reproduces every intermediate state. Its signals depend on the chosen buttons. An impossible step returns `none`.

`softlockInputs` returns `some []` when the player starts trapped. It returns `none` for an invalid model, an unknown start or a playable game. Use `playable?` on the same model to distinguish those cases. `System.softlockInputs_sound` rules out every successful escape using the supplied buttons. `System.softlockInputs_minimal` proves that no shorter recording can trap the player.

The menu offers only `walk` in room 0 and `leave` in room 1. The system still accepts `drop` in room 1. Omitting that button hides a trap. `modelBy`, `inputsForPathBy` and `softlockInputsBy` consult the menu at each step. They skip inputs the system rejects and preserve the order of the remaining choices.

`System.certifiedBy_replay` applies to recordings that obey the menu and replay successfully. To apply `System.certifiedBy` to every reachable state, prove that each reachable state offers every input the system accepts there. Use {ref "planning-find-a-missing-menu-input"}[a menu audit] to obtain this proof from an exhaustive search and a complete candidate list. With the same coverage proof, `System.modelBy_playable_iff_of_coverage` in `Gamelib.Verification.Model` characterizes playability over unrestricted runs.

# Search for an LTL violation
%%%
tag := "finite-search-for-an-ltl-violation"
%%%

Import `Gamelib.Verification.Model.LinearTime`.

```lean
namespace FiniteExamples.SearchForAnLtlViolation
open Gamelib

def queue : Model Bool := ⟨[false,true],fun done => if done then [] else [false,true]⟩
def eventuallyServed : LTL Bool := .eventually (.atom id)
def fair : LTL Bool := .weakFair (· == false) id

private def checkResult1 : Bool :=
  match queue.countertrace false eventuallyServed with
    | .ok (some l) => l.loop == [false]
    | _ => false
#guard checkResult1
private def checkResult2 : Bool :=
  match queue.countertrace false (.implies fair eventuallyServed) with
    | .ok none => true
    | _ => false
#guard checkResult2

example (run : Nat → Bool) (hr : queue.Run false run)
    (checked : queue.countertrace false (.implies fair eventuallyServed) = .ok none) :
    (fair.implies eventuallyServed).Holds run 0 :=
  queue.countertrace_complete checked run hr
end FiniteExamples.SearchForAnLtlViolation
```

Without a fairness assumption, waiting forever violates the requirement. To search only fair runs, use an implication whose premise describes fairness. Weak fairness covers continuous enablement. Strong fairness covers repeated enablement. Record the relevant action in the state when a state alone cannot show whether it occurred.

:::table +header
*
  * Result
  * Interpretation
*
  * `.ok (some l)`
  * `Model.countertrace_run` proves that `l.read` is a legal infinite run from the start and that `p.Holds l.read 0` is false.
*
  * `.ok none`
  * `Model.countertrace_complete` proves `p.Holds run 0` for every `Model.Run` from the start, including runs that never repeat a fixed loop.
*
  * `.error .unknownStart` or `.error .invalidModel`
  * Fix the state list or transition table.
*
  * `.error (.budget n)`
  * The product requires a budget of at least `n`.
*
  * `.error .invalidWitness`
  * The internal search or replay check failed. Treat the result as inconclusive.
:::

For any successful result, `Model.countertrace_iff` relates the absence of a witness to validity on all runs. On a single trace, `Lasso.weakFair_iff_holds` and `Lasso.strongFair_iff_holds` connect the loop checks to the corresponding LTL formulas at any tick.

The algorithm assigns one truth bit to each occurrence of next or until after expanding operators. It computes predecessor bits from successor bits, then searches reachable strongly connected components for a cycle that can revisit every acceptance set. Each until obligation must either become false or reach its right operand.

Before returning `.ok none`, the checker verifies a rank for each reachable product node. Ranks cannot increase along edges. At a fixed rank, every edge must skip the same acceptance set. An infinite counterexample would eventually stay at one rank and still visit all acceptance sets, which contradicts that check. The theorem assumes a successful result. It does not rule out errors.

With `k` bits, the product contains `2^k` copies of each state and edge, including stuttering edges. The default budget of 100,000 counts product states plus edges. It does not bound elapsed time. Use CTL for branching properties that it can express directly.

# Find mixtures beyond two choices
%%%
tag := "finite-find-mixtures-beyond-two-choices"
%%%

Import `Gamelib.Simulation.Equilibrium`.

```lean
namespace FiniteExamples.FindMixturesBeyondTwoChoices
open Gamelib

def cycleGame : Contest Nat Nat := ⟨[0,1,2],[0,1,2],fun a b =>
  if a == b then (0,0) else if (a+1)%3 == b then (1,-1) else (-1,1)⟩
private def checkResult1 : Bool :=
  cycleGame.equilibria.any fun (x,y) =>
    cycleGame.balancedNash x y 0 && x.probability (· == 0) == 1/3
#guard checkResult1
end FiniteExamples.FindMixturesBeyondTwoChoices
```

`equilibria` enumerates best-response vertices for each player independently. It accepts unequal support sizes and includes pure equilibria. The search grows exponentially with the number of actions. A degenerate game can have infinitely many equilibria between vertices. Use `nash` to check a particular mixture. `equilibria_sound` guarantees that each returned pair passes that check. `balancedNash` also checks the expected payoff gap.

The equilibrium and Markov solvers use `Linear.solve`. For an input with n rows, the first n columns contain the coefficient matrix and each remaining column supplies a right-hand side. The output has one row per variable and one column per right-hand side. The solver checks the result against the original equations using exact rationals. It returns `none` for singular systems or invalid dimensions and accepts the empty system.

# Separate successful runs from abandoned attempts
%%%
tag := "finite-separate-successful-runs-from-abandoned-attempts"
%%%

Import `Gamelib.Verification.Markov.Deadline`, `Gamelib.Verification.Markov.Passage`.

```lean
namespace FiniteExamples.SeparateSuccessfulRunsFromAbandonedAttempts
open Gamelib

def attempt : Chain Nat := ⟨[0,1,2,3],fun s => match s with
  | 0 => .percent [(1,50),(3,50)]
  | 1 => .certain 2
  | _ => .certain s⟩
def won (s : Nat) := s == 2
#guard attempt.byStep 0 won 3 == some #[0,0,1/2,1/2]
#guard FirstHit.expectedSteps attempt.step won 0 3 == 5/2

example (out : Array Rat) (h : attempt.byStep 0 won 3 = some out) :
    (out.toList.dropLast.map (fun p => 1 - p)).sum =
      FirstHit.expectedSteps attempt.step won 0 3 :=
  attempt.byStep_expectedSteps h

#guard ((attempt.passage won).bind (·.lookup 0)) == some ⟨1/2,3/2,some 2⟩
#guard ((attempt.hitting won).bind (·.lookup 0)) == some ⟨1/2,none⟩
#guard ({attempt with states := [0,1,2]}).byStep 0 won 0 == none
#guard ({attempt with states := [0,1,2,3,3]}).byStep 0 won 0 == none

example (out : Array Rat) (h : attempt.byStep 0 won 3 = some out) :
    out.toList.Pairwise (· ≤ ·) := attempt.byStep_mono h

example (out : Array Rat) (h : attempt.byStep 0 won 3 = some out)
    (p : Rat) (mem : p ∈ out) : 0 ≤ p ∧ p ≤ 1 := attempt.byStep_bounds h mem

example (out : Array Rat) (h : attempt.byStep 0 won 3 = some out) (next : 2 < out.size) :
    out[2] - out[1] = FirstHit.atStep attempt.step won 0 2 :=
  attempt.byStep_increment h (i := 1) next
end FiniteExamples.SeparateSuccessfulRunsFromAbandonedAttempts
```

Half the attempts enter a permanent failure state after one step. The rest succeed after two. The mean time to a decision is 3/2 steps. Successful runs take two steps. The unconditional time to success has infinite expectation.

If the game keeps running until a win or step three, the failed runs use all three steps. The mean rises to 5/2. To calculate it from the cumulative table, add the probabilities of needing steps one, two and three. These are 1, 1 and 1/2. Omit the final table entry because the game ends before a fourth step. {name Gamelib.Chain.byStep_expectedSteps}`Chain.byStep_expectedSteps` proves this calculation for every valid table returned by `byStep`.

`byStep` includes step zero and records cumulative first hits even if the process leaves the goal later. `passage` stops the decision clock at the first goal or first state with no route to a goal. Its `onSuccess` field is absent when the success probability is zero.

The table rises from 0 to 1/2 at step two. The next entry stays at 1/2, so no run wins for the first time at step three. Use `byStep_increment` to read an exact first-hit probability from two adjacent entries without rerunning the process.

Even at step zero, `byStep` checks the start and the entire state list. Removing state 3 leaves a positive-weight exit from state 0. Listing state 3 twice also invalidates the table. A zero-weight exit would be harmless. See {name Gamelib.Chain.support_valid_iff}`Chain.support_valid_iff` and {name Gamelib.Chain.byStep_eq_none_iff}`Chain.byStep_eq_none_iff` for the exact conditions.

Use `Chain.byStep_get` to rewrite entry `i` of a successful result as `Chain.within goal i start`. The recurrence returns 1 at a goal, 0 at any other state with no steps left, and the expected value for one fewer step otherwise. `byStep_iff` also proves that the array contains exactly the entries from zero through the deadline. Evaluating `within` directly can expand the full tree of paths.

For a table of probabilities, use `byStep`. With a positive deadline, compiled code looks up each transition destination once per call. Each step then reads the previous probabilities by array index. The initial lookups still scan the state list. Repeated destinations keep their individual weights. Lean proves that this implementation agrees with the list calculation for every input.

# Which outcome comes first?
%%%
tag := "finite-which-outcome-comes-first"
%%%

A match starts at state 0. A win ends play at 1. A loss at 2 allows a restart. State 3 loops forever without a result.

Import `Gamelib.Verification.Markov.Deadline`, `Gamelib.Verification.Markov.Passage`.

```lean
namespace FiniteExamples.WhichOutcomeComesFirst
open Gamelib

def matchPlay : Chain Nat := ⟨[0,1,2,3],fun s => match s with
  | 0 => .percent [(1,30),(2,30),(3,40)]
  | 2 => .certain 0
  | _ => .certain s⟩

def result : Nat → Option Bool
  | 1 => some true
  | 2 => some false
  | _ => none

def win (s : Nat) := result s == some true
#guard (matchPlay.firstOutcome result).bind (·.lookup 0) ==
  some [(none,2/5),(some true,3/10),(some false,3/10)]
#guard (matchPlay.hitting win).bind (·.lookup 0) == some ⟨3/7,none⟩

def firstMatch := matchPlay.absorb (fun s => (result s).isSome)
#guard firstMatch.byStep 0 win 3 == some #[0,3/10,3/10,3/10]
end FiniteExamples.WhichOutcomeComesFirst
```

The first match has a 30% chance of a win. With restarts the chance of ever winning rises to 3/7. Use `absorb` to freeze the first terminal state before asking for a deadline or a conditional time.

Choose any label type with decidable equality. In the input, `none` means play continues at that state. In each output row, the `none` column measures the probability of never reaching any label. The remaining columns follow the order in which labels first appear in the state list. States with the same label contribute to one column. An outer `none` means validation or the linear solve failed.

`firstOutcome_total` proves that each row sums to one. `firstOutcome_terminal` gives the starting label probability one for a terminal state. Use `outcomeLaw_iff` to inspect the bounds, boundary values and one-step equations that `firstOutcome_sound` certifies.

# Compute a distant probability
%%%
tag := "verification-markov-power"
%%%

A gate alternates between closed and open. It opens on the first tick but is closed on every even tick. Use {name Gamelib.Chain.power}`Chain.power` for the state at a given tick and {name Gamelib.Chain.withinFast}`Chain.withinFast` for a first visit by that tick.

Import `Gamelib.Verification.Markov.Power`.

```lean
namespace VerificationExamples.Gate
open Gamelib

def gate : Chain Bool := ⟨[true,false],fun x => .certain (!x)⟩
def horizon := 10^12
#guard ((gate.power horizon).run false).probability id == 0
#guard gate.withinFast id horizon false == 1

example (n : Nat) : gate.withinFast id n false = gate.within id n false :=
  gate.withinFast_eq id n false
end VerificationExamples.Gate
```

List all states to share the intermediate transition distributions. Repeated squaring takes one level per binary digit. The cost of each level depends on the number of states and the size of exact weights.
