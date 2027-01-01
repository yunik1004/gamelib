import VersoManual
import Gamelib.Core.Foundation.Checks
import Gamelib.Logic.BandImpact
import Gamelib.Logic.Bands.Diff
import Gamelib.Logic.Bands.Table
import Gamelib.Logic.Decision
import Gamelib.Logic.Readings
import Gamelib.Logic.RuleSuite
import Gamelib.Logic.Specification
import Gamelib.Tactic.Brief.Trace
import Gamelib.Tactic.DesignTrace
import Gamelib.Tactic.Logic
import Gamelib.Tactic.RuleSuite
import Gamelib.Verification.Branch.Decision
import Gamelib.Verification.Evaluation
import Gamelib.Verification.Evaluation.Brief
import Gamelib.Verification.Model
import Gamelib.Verification.Outcome
import Gamelib.Verification.Reachability.Search

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Verification guide" =>
%%%
tag := "verification"
%%%

Choose the scope of your check.

* For one recording, {ref "verification-2-find-the-first-violation-in-a-trace"}[find the first violation]. The chapter {ref "recordings"}[Traces and recordings] has more checks.
* For a sample, {ref "verification-distinguish-sampled-histories-from-exhaustive-checks"}[check which histories it covers].
* For a finite model, {ref "verification-3-prove-that-a-goal-remains-reachable"}[check reachability from every reachable state].
* For a written design, {ref "brief-rows"}[link requirements to checks] and {ref "verification-evaluation"}[review observations].
* After a change, {ref "verification-trace-design"}[find the rules to check again].
* For dialogue and mysteries, see {ref "stories"}[Stories, clues and mysteries].

# Find overlapping rules
%%%
tag := "verification-1-find-overlapping-rules"
%%%

The input 10 satisfies both `≤ 10` and `≥ 10`. In a [decision table](https://github.com/yunik1004/gamelib/blob/main/Gamelib/Logic/Decision.lean), `explain` returns the first match, `low`. Use `audit` to find both matches, then change the first condition to `< 10`.

Import `Gamelib.Logic.Decision`.

```lean
namespace VerificationExamples.FindOverlappingRules
open Gamelib

def rules : Decision Nat Bool := [
  onValue "low" (· ≤ 10) false,
  onValue "high" (· ≥ 10) true
]

#guard rules.explain 10 == some ("low", false)
#guard (rules.audit [9, 10, 11]).overlaps == [(10, ["low", "high"])]

def disjoint : Decision Nat Bool := [
  onValue "low" (· < 10) false,
  onValue "high" (· ≥ 10) true
]

#guard (disjoint.audit [9, 10, 11]).unique
end VerificationExamples.FindOverlappingRules
```

A result of `unique = true` means each input in the sample matches exactly one row and all row names are distinct. This example covers 9, 10 and 11. Check `unused` for rows the sample never selects.

## Check a result with incomplete input
%%%
tag := "verification-input-agreement"
%%%

A replay records a score range. The exact score is missing. Test the
possible scores against the reward table before you assign a medal.

Import `Gamelib.Logic.Decision`.

```lean
namespace VerificationExamples.InputAgreement
open Gamelib

def medals : Decision Nat String := [
  onValue "silver" (fun n => 80 ≤ n && n < 90) "silver",
  onValue "gold" (· ≥ 90) "gold"]

#guard medals.agreement [90,91,92] == .agreed "gold"
#guard medals.agreement [89,90,91] == .conflict 89 "silver" 90 "gold"
#guard medals.agreement [80,79,90] == .gap 79
#guard medals.agreement [] == .empty
end VerificationExamples.InputAgreement
```

{name Gamelib.Decision.agreement}`Decision.agreement` uses the first matching row for each input.
It stops at the first missing result or disagreement. A conflict shows the
first input and the first input with a different result.
{name Gamelib.Decision.agreement_agreed_iff}`Decision.agreement_agreed_iff` applies to the supplied list.
Check that the list includes all possible scores for the replay.

## Test a rule when sources disagree
%%%
tag := "verification-readings"
%%%

The patch notes limit a party to six players. A later guide gives eight.
Find the party sizes that both rules treat alike. Then choose one test that can tell
the rules apart.

Import `Gamelib.Logic.Readings`.

```lean
namespace VerificationExamples.PartyReadings
open Gamelib

def capacity : Readings Nat Bool := [
  ⟨"patch notes", (· ≤ 6)⟩,
  ⟨"guide", (· ≤ 8)⟩]

#guard capacity.verdict 6 == .agreed true
#guard capacity.verdict 9 == .agreed false
#guard capacity.verdict 7 == .split [("patch notes", false), ("guide", true)]

#guard capacity.firstSeparating? (List.range 12) == some 7
#guard (capacity.consistent [(7, true)]).labels == ["guide"]
#guard (capacity.consistent [(6, true)]).labels == ["patch notes", "guide"]
#guard (capacity.consistent [(6, false)]).labels == []

example (size : Nat) (small : size ≤ 6) : capacity.verdict size = .agreed true := by
  rw [Readings.verdict_agreed_iff]
  simp [capacity]
  omega
end VerificationExamples.PartyReadings
```

{name Gamelib.Readings.verdict}`Readings.verdict` gives a common result for six and nine players.
The design can use these results before you settle the dispute.
{name Gamelib.Readings.firstSeparating?}`Readings.firstSeparating?` selects seven players for the test.
It reads only the supplied cases.

Pass each observation to {name Gamelib.Readings.consistent}`Readings.consistent`.
If seven players can join, only the guide remains. A test with six players leaves both rules.
An empty result means that neither source explains the observation.

With three or more readings, one separating case can leave several of them.
Use {name Gamelib.Readings.firstDecisive?}`Readings.firstDecisive?` to find a case where every reading gives a different result.
{name Gamelib.Readings.firstDecisive?_spec}`Readings.firstDecisive?_spec` proves that one observation of this case leaves at most one reading.

Agreement covers the supplied readings. The game can follow a rule that no source describes.
Record the disagreement with {name Gamelib.DesignDoc.Brief.Note.dispute}`dispute` and keep it open until you have evidence.

## Find a playable route to a choice
%%%
tag := "verification-find-a-playable-route-to-a-choice"
%%%

Use {name Gamelib.Decision.branch}`Decision.branch` to check a row from the initial state. Pass the allowed inputs, the maximum number of inputs and the zero-based row index. Labels may repeat.

Import `Gamelib.Verification.Branch.Decision`.

```lean
namespace VerificationExamples.FindAPlayableRouteToAChoice
open Gamelib

def dialogue : Decision (Nat × String) (Change Nat String) := [
  onValue "read" (· == (0,"read")) ⟨1,["clue"]⟩,
  onValue "ask" (· == (1,"ask")) ⟨1,["answer"]⟩,
  onValue "ask" (· == (1,"ask")) ⟨2,["secret"]⟩,
  onValue "leave" (· == (2,"leave")) ⟨3,["exit"]⟩
]

def inputs := ["read","ask","leave"]
#guard dialogue.branch 0 inputs 1 1 == .cutoff
#guard dialogue.branch 0 inputs 2 1 == .selected ["read","ask"]
#guard dialogue.branch 0 inputs 2 2 == .shadowed ["read","ask"]
#guard dialogue.branch 0 inputs 2 3 == .disabled
#guard dialogue.blocker 0 2 ["read","ask"] == some 1
#guard (dialogue.system 0).findTransition (dialogue.blocks 2 1) inputs 2 ==
  .found ["read","ask"]
end VerificationExamples.FindAPlayableRouteToAChoice
```

After `read`, both `ask` rows accept the same input. Row 1 wins. Row 2 can never win, so the player cannot enter state 2 to leave.

Use `blocker start i path` to identify the earlier row that won over row `i` on the last input. Both rows here have the label `ask`. The index identifies the winner even when labels repeat. You get `none` for an empty or rejected path, a missing row, a false guard or a win by row `i`.

One loss can coexist with a win on another path. Use `branch` to check whether the row ever wins. For a `shadowed` result, `shadowed_blocker` proves that an earlier row won on the returned path. Different rows may win elsewhere. Search with `rows.blocks i j` to find a shortest path where row `j` takes priority over row `i` while both accept.

`branch_sound` proves that `selected` gives a shortest winning path. `shadowed` gives a shortest path satisfying the guard and rules out a win at any depth. Both paths include the final input. For `disabled`, `disabled_guard` proves the guard stays false after every playable sequence. All guarantees use the supplied inputs. A `cutoff` rules out wins only through the bound. Check the index for `unknownRow`. Treat `invalidCertificate` as inconclusive.

For any `System`, use `findTransition` with a predicate on the prior state, input and resulting change. It can find a signal even when the action leaves the state unchanged. Rejected actions never trigger the predicate.

## Check every natural number
%%%
tag := "verification-check-every-natural-number"
%%%

Use {name Gamelib.Band}`Band` for rules with constant outputs on half-open ranges. Membership can change at a start or an exclusive stop. `Band.representative` proves that every input has the same matching labels as one of those boundaries or zero.

Import `Gamelib.Logic.Bands.Table`.

```lean
namespace VerificationExamples.CheckEveryNaturalNumber
open Gamelib

def prices : List (Band Nat) :=
  [⟨"free", 0, some 5, 0⟩, ⟨"paid", 5, none, 10⟩]

example (level : Nat) : ((Band.table prices).labels level).length = 1 :=
  (Band.partitioned_iff prices).mp (by decide) level

def charge := Band.resolve prices (by decide)
#guard charge 4 == 0 && charge 5 == 10

def gap := [Band.mk "free" 0 (some 4) 0, Band.mk "paid" 5 none 10]
#guard (Band.audit gap).gaps == [4]
end VerificationExamples.CheckEveryNaturalNumber
```

`Band.partitioned_iff` covers the unbounded tail as well. Each input must match exactly one row. Check `Band.audit` separately for duplicate labels or unused rows, including empty ranges.

## Compare two versions of a range table
%%%
tag := "verification-compare-two-versions-of-a-range-table"
%%%

A daily reward used to pay 10 coins through level 9, then 20 coins. A revision pays 15 coins at levels 5 through 11 and removes rewards from level 30 onward. The designer split the 15-coin rule at level 8. Players see no change at that split.

Import `Gamelib.Logic.Bands.Diff`.

```lean
namespace VerificationExamples.CompareTwoVersionsOfARangeTable
open Gamelib

def original : List (Band Nat) :=
  [⟨"starter",0,some 10,10⟩,⟨"regular",10,none,20⟩]
def revised : List (Band Nat) :=
  [⟨"intro",0,some 5,10⟩,⟨"early",5,some 8,15⟩,⟨"middle",8,some 12,15⟩,
   ⟨"regular",12,some 30,20⟩]

def changes := Band.diff original revised
#guard changes.map (fun r => (r.first,r.stop,r.output)) ==
  [(5,some 10,some 10,some 15),(10,some 12,some 20,some 15),(30,none,some 20,none)]
#guard (Band.table changes).run 8 == some (some 10,some 15)
#guard (Band.table changes).run 12 == none
#guard (Band.table changes).run (10^40) == some (some 20,none)

-- Compare only whether a matching rule grants at least 15 coins.
def qualifies := Band.mapOutput (fun amount : Nat => decide (15 ≤ amount))
#guard (Band.diff (original.map qualifies) (revised.map qualifies)).map
    (fun r => (r.first,r.stop)) == [(5,some 10),(30,none)]
end VerificationExamples.CompareTwoVersionsOfARangeTable
```

:::table +header
*
  * Level
  * Previous reward
  * Revised reward
*
  * 5–9
  * 10
  * 15
*
  * 10–11
  * 20
  * 15
*
  * 30 or more
  * 20
  * No matching rule
:::

`Band.diff` compares the first matching output in each table. A label change alone leaves the result unchanged. A missing match differs from a match that pays zero. With overlapping rules, reordering can change the selected output. Use `Band.audit` to inspect overlaps separately.

`diff_spec` proves that every input with different results matches exactly one change row and every other input matches none. `diff_endpoints` proves that each reported interval is nonempty and its finite edges mark actual changes. `diff_empty` characterizes agreement over all natural numbers. The comparison tests rule boundaries and their predecessors, so a large level cap does not require scanning every level.

## Measure the impact of a reward change
%%%
tag := "verification-measure-the-impact-of-a-reward-change"
%%%

Suppose the same seven players claim one daily reward each under both {ref "verification-compare-two-versions-of-a-range-table"}[versions of the level table]. Three players gain five coins each, one loses five and one loses twenty. The other two keep their rewards.

:::table +header
*
  * Level
  * Players
  * Change per player
  * Total change
*
  * 2
  * 2
  * 0
  * 0
*
  * 5
  * 3
  * +5
  * +15
*
  * 10
  * 1
  * −5
  * −5
*
  * 30
  * 1
  * −20
  * −20
:::

Import `Gamelib.Logic.BandImpact`.

```lean
namespace VerificationExamples.MeasureTheImpactOfARewardChange
open Gamelib

def old : List (Band Nat) :=
  [⟨"starter",0,some 10,10⟩,⟨"regular",10,none,20⟩]
def new : List (Band Nat) :=
  [⟨"intro",0,some 5,10⟩,⟨"middle",5,some 12,15⟩,⟨"regular",12,some 30,20⟩]
def levels : Distribution Nat := ⟨[(2,2),(5,3),(10,1),(30,1)],by decide⟩
def changes := Band.impact old new levels
def coins (reward : Option Nat) : Rat := reward.getD 0
def loss (a b : Option Nat) := decide (coins b < coins a)

#guard changes.map (·.share) == [3/7,1/7,1/7]
#guard Band.affectedShare changes == 5/7
#guard Band.affectedShare changes loss == 2/7
#guard Band.affectedShare changes (fun _ b => b.isNone) == 1/7
#guard Band.meanChange changes coins == -10/7
#guard Band.meanAmong? changes coins == some (-2)
#guard Band.meanAmong? changes coins loss == some (-25/2)
end VerificationExamples.MeasureTheImpactOfARewardChange
```

`impact` keeps each changed range and its exact share of the supplied population, including ranges with zero weight. `affectedShare` uses the entire population as the denominator even when a test selects only losses. The example treats a missing reward as zero coins. Removing a rule that pays zero still changes coverage.

`meanChange` averages the signed change over all players. `meanAmong?` considers only players whose selected output changes and passes the optional test. It returns `none` when that group has zero weight. Use `weightedImpact` to supply a custom score for each changed pair.

`meanChange_eq` proves that the range totals give the difference between the new and old means. `meanAmong_eq` proves agreement with conditioning the input distribution. Both versions use the same level distribution. To compare independent reward distributions, see {ref "finite-compare-two-versions-of-a-reward-table"}[total variation].

## Budget compensation for a reward change
%%%
tag := "verification-budget-compensation-for-a-reward-change"
%%%

The seven players lose 10 coins in total after gains and losses cancel out. Restoring each player's previous reward takes 25 coins. The level 10 player needs 5 coins and the level 30 player needs 20. The three level 5 players keep their gains.

Use actual player counts for each level. Doubling every count preserves the shares but doubles the cost of full compensation. Choose a value in whole units for each reward, including missing rewards.

Import `Gamelib.Logic.BandImpact`.

```lean
namespace VerificationExamples.BudgetCompensationForARewardChange
open Gamelib

def old : List (Band Nat) :=
  [⟨"starter",0,some 10,10⟩,⟨"regular",10,none,20⟩]
def new : List (Band Nat) :=
  [⟨"intro",0,some 5,10⟩,⟨"middle",5,some 12,15⟩,⟨"regular",12,some 30,20⟩]
def levels : Distribution Nat := ⟨[(2,2),(5,3),(10,1),(30,1)],by decide⟩
def report := Band.impact old new levels
def plan := Band.compensation old new (·.getD 0) levels.entries
#guard Band.recipientShare report (·.getD 0) == 2/7
#guard Band.meanPayment report (·.getD 0) == 25/7
#guard plan.cost (plan.payment 0) == 25
#guard plan.minimumLoss 24 == 1
#guard plan.minimumLoss 25 == 0

def limit := plan.minimumLoss 16
#guard limit == 5
#guard plan.payment limit 10 == 0
#guard plan.payment limit 30 == 15
#guard plan.cost (plan.payment limit) == 15
#guard Band.meanPayment report (·.getD 0) limit == 15/7
#guard Band.recipientShare report (·.getD 0) limit == 1/7
#guard plan.recipients limit == 1
#guard plan.recipients 4 == 2
#guard plan.minimumLoss 17 == 4
end VerificationExamples.BudgetCompensationForARewardChange
```

Both fractions use all seven players as the denominator. Multiply by the original headcount to recover the payout and the number of recipients. `meanPayment_total` and `recipientShare_total` prove these identities for every loss limit. Keep the original counts when planning payments. Compacting a distribution can reduce its total weight.

With a budget of 16 coins, paying 15 to the level 30 player leaves both players short by 5. Reducing both losses to 4 requires one more coin per player, for a total of 17. By `cost_step`, each one-unit reduction costs exactly the number of recipients at the tighter limit. At a positive optimum, `remaining_lt_recipients` proves the remaining budget falls short of that amount.

`minimumLoss_spec` proves that the plan meets the budget and minimizes the largest unpaid loss. `payment_minimal` proves that no plan meeting the same limit costs less. Repeated entries add to the player count. Empty groups do not affect the limit.

# Prove that a goal remains reachable
%%%
tag := "verification-3-prove-that-a-goal-remains-reachable"
%%%

Start a counter at 2. At each step, keep its value or subtract 1. To prove that a path leads to 0, use the counter itself as the [progress rank](https://github.com/yunik1004/gamelib/blob/main/Gamelib/Verification/Model/Progress.lean). The steps from 2 to 1 and from 1 to 0 each decrease the rank.

Import `Gamelib.Verification.Model`.

```lean
namespace VerificationExamples.ProveThatAGoalRemainsReachable
open Gamelib

def countdown : Progress Nat where
  states := [0, 1, 2]
  next := fun n => [n, n - 1]
  goal := (· == 0)
  rank := id

#guard countdown.issues.isEmpty

theorem canFinish : countdown.SoftlockFree 2 :=
  countdown.safe (countdown.checked (by decide)) (by decide)

theorem passes : countdown.model.playable 2 countdown.goal :=
  countdown.playable (countdown.checked (by decide)) (by decide) (by decide)

def stuck : Progress Nat := { countdown with next := fun n => [n] }
#guard stuck.issues == [1, 2]
end VerificationExamples.ProveThatAGoalRemainsReachable
```

`Progress.issues_iff` proves that the issue list is empty if and only if `Progress.valid` holds. Use `checked` to derive validity from an empty list. Pass that proof to `safe` along with a proof that the starting state belongs to `states`.

`Progress.playable` also needs a proof that the state list has no duplicates. The rank check allows repeated entries. The model checker rejects them. Import `Gamelib.Verification.Model.Progress` alone if you only need the rank check.

`canFinish` guarantees a finite path to 0 from every state reachable from 2. A player can still choose to stay at 2 forever.

In `stuck`, each state can only transition to itself. Starting at 2, you cannot reach 1. Both 1 and 2 appear in `faults` because the check covers every entry in `states`.

## Diagnose a failed progress check
%%%
tag := "verification-diagnose-a-failed-progress-check"
%%%

1. Check that `states` includes every successor of each listed state.
2. For each state outside the goal, find a successor with a lower rank. A poor choice of rank can fail this check even when a path exists. Use [progressTo](https://github.com/yunik1004/gamelib/blob/main/Gamelib/Verification/Model/Progress.lean) to compute ranks by following edges backward from the goal.

# Document model assumptions
%%%
tag := "verification-document-model-assumptions"
%%%

If you model a successful chase as a single transition, state in the proof that you assume the player can complete the chase. To verify that the player can reach the exit, include movement speed and collision rules in the model.

# Compose design requirements
%%%
tag := "verification-compose-design-requirements"
%%%

Import `Gamelib.Tactic.Logic`.

```lean
namespace VerificationExamples.ComposeDesignRequirements
open Gamelib

def stock : Specification Nat :=
  .ofChecks "stock" [⟨"positive",fun n => 0 < n⟩] ["review opening quantity"]
def price : Specification Nat := .ofChecks "price" [⟨"cap",fun n => n ≤ 10⟩]
def offer : Specification (Nat × Nat) :=
  (stock.on Prod.fst).combine (price.on Prod.snd)

example : offer.Valid (1,10) := by
  simp only [offer,stock,price,game_simps]
  decide
end VerificationExamples.ComposeDesignRequirements
```

Use `Specification.on` to read a subsystem from shared state. `combine` keeps the requirements and review notes of both components. A validity proof covers formal requirements only. `Specification.ofChecks_iff` connects executable checks to the proof through `Check.failures`. The default diagnostic labels for `objective` and `invariant` are now `reachable objective` and `state invariant`.

## Check an offer and report the first failure
%%%
tag := "verification-first-failure"
%%%

The shop requires stock and caps the price at ten coins. When both checks fail, the shop displays the stock message first. The review screen lists both messages.

Import `Gamelib.Core.Foundation.Checks`.

```lean
namespace VerificationExamples.OfferChecks
open Gamelib

def rules : List (Check (Nat × Nat)) :=
  [⟨"out of stock", fun offer => offer.1 > 0⟩,
   ⟨"price above cap", fun offer => offer.2 ≤ 10⟩]

#guard Check.passes rules (1,10)
#guard Check.firstFailure? rules (1,10) == none
#guard !Check.passes rules (0,11)
#guard Check.firstFailure? rules (0,11) == some "out of stock"
#guard Check.failures rules (0,11) == ["out of stock","price above cap"]
end VerificationExamples.OfferChecks
```

`Check.passes` and `Check.firstFailure?` stop at the first failed rule. `Check.failures` evaluates every rule and preserves repeated messages. `Check.passes_eq_isEmpty` and `Check.firstFailure_eq_head` prove that the two shorter checks agree with the full list for every input.

# Distinguish sampled histories from exhaustive checks
%%%
tag := "verification-distinguish-sampled-histories-from-exhaustive-checks"
%%%

Import `Gamelib.Logic.Specification`.

```lean
namespace VerificationExamples.DistinguishSampledHistoriesFromExhaustiveChecks
open Gamelib

def allowed (limit spent : Nat) := decide (spent ≤ limit)
def checks : List (Check (Nat × Nat)) := [⟨"reserve",fun x => x.2 < x.1⟩]
#guard (Rulebook.audit allowed checks 1 [0,2]).passed
#guard (Rulebook.audit allowed checks 1 [0,1,2]).violations == [(1,["reserve"])]

example : ¬(Rulebook.ofChecks allowed checks).Valid 1 := by
  rw [← Rulebook.exhaustive_iff allowed checks 1 [0,1] [] (by
    intro n h
    simp [allowed] at h
    simp
    omega)]
  decide
end VerificationExamples.DistinguishSampledHistoriesFromExhaustiveChecks
```

The first sample omits the only failure, spending one unit.
Spending two units is impossible. It contributes neither a violation nor a witness.
An audit needs at least one possible history. Each possible history in the sample must pass every check.
To prove {name Gamelib.Rulebook.Valid}`Rulebook.Valid`, show that the sample covers every possible history for this design.

# Check several systems with one rule suite
%%%
tag := "verification-rule-suite"
%%%

A shop has a stock limit and a separate limit on the displayed price. Use {name Gamelib.RuleSuite.on}`RuleSuite.on` to apply each subsystem's checks to a view of the shared model. {name Gamelib.RuleSuite.combine}`RuleSuite.combine` keeps the checks in order.

Import `Gamelib.Tactic.RuleSuite`.

```lean
namespace VerificationExamples.Shop
open Gamelib

def stock : RuleSuite String Nat :=
  ⟨[("stock",⟨"reserve one item",fun n => n ≥ 1⟩)]⟩
def price : RuleSuite String Nat :=
  ⟨[("price",⟨"at most five coins",fun n => n ≤ 5⟩)]⟩
def shop : RuleSuite String (Nat × Nat) :=
  (stock.on Prod.fst).combine (price.on Prod.snd)

example (n : Nat) (h : n < 5) : shop.valid (1,n+1) := by
  game_verify [shop,stock,price]

run_cmd shop.guardCases [("opening",1,5),("sale",2,3)]
#guard shop.audit [("empty",0,7)] ==
  [("empty","stock","reserve one item"),("empty","price","at most five coins")]
#guard shop.repairs [("restock",2,7),("both",2,5)] == [("both",2,5)]

end VerificationExamples.Shop
```

{name Gamelib.RuleSuite.guardCases}`RuleSuite.guardCases` rejects an empty suite or sample and reports the first failed case during elaboration. {name Gamelib.RuleSuite.audit}`RuleSuite.audit` lists every failure. The proof above covers every natural price of the form `n+1` with `n < 5` and stock one.

# Evaluate an artifact with external observations
%%%
tag := "verification-evaluation"
%%%

The beacon must be red. Ask two evaluators to identify its color.
{name Gamelib.Evaluation.Request.task}`Request.task` omits the accepted answers and the voting policy.
Send the task, the artifact and the schema from {name Gamelib.Evaluation.Request.responseSchema}`Request.responseSchema` to each evaluator.
Keep the request local.

Import `Gamelib.Verification.Evaluation`.

```lean
open Gamelib.Evaluation
namespace VerificationExamples.Beacon

def request : Request :=
  ⟨"beacon", "v1", "beacon.png",
    [⟨"hue", "What color is the beacon?", ["blue", "red"], ["red"]⟩],
    ⟨["observer", "reader"], 2⟩⟩

def response (id color : String) : Evidence :=
  ⟨"beacon", "v1", "beacon.png", id,
    [⟨"hue", .observed, color, "The lamp has a solid fill.", "Tower roof"⟩]⟩

def verdict (a b : String) : Option Verdict :=
  let batch := Lean.toJson [response "observer" a, response "reader" b]
  (request.evaluateJson batch).toOption.map (·.verdict)

#guard (request.task "observer").isOk
#guard verdict "red" "red" == some .passed
#guard verdict "blue" "blue" == some .failed
#guard verdict "blue" "red" == some .inconclusive
#guard verdict "green" "red" == none
#guard (request.evaluate []).toOption.map (·.verdict) == some .missingEvidence
#guard (request.evaluate [response "observer" "blue",response "reader" "red"]).toOption.any
  fun report => report.agreementDistribution == [(.split,1)]
#guard (request.evaluate [response "observer" "red"]).toOption.any
  fun report => report.agreementDistribution == [(.incomplete,1)]
end VerificationExamples.Beacon
```

These responses are test data. {name Gamelib.Evaluation.Request.evaluateJson}`Request.evaluateJson` rejects green because the choices exclude it.
A vote for red and a vote for blue give an inconclusive result, even if you lower the quorum to one.
A pass establishes that the submitted observations meet the policy.
Lean does not inspect the pixels or confirm the cited location.

Use {name Gamelib.Evaluation.Report.agreementDistribution}`Report.agreementDistribution` to count exact matches.
Each result contributes one count. Read the categories in order of first appearance.
An absent evaluator or a missing or uncertain vote gives `incomplete`.
For a complete panel, different choices give `split`, even when both choices pass.
Matching choices give `unanimous` with the common value.
Use {name Gamelib.Evaluation.Request.indexResponses}`Request.indexResponses` to look up a vote by evaluator and criterion.
The index rejects invalid batches before you can use it.

To review a written design, ask each evaluator to predict the effect of a rule or cue.
Use {name Gamelib.Evaluation.Criterion.designReview}`Criterion.designReview` for each question.
Give both evaluators the same text.

Import `Gamelib.Verification.Evaluation`.

```lean
open Gamelib.Evaluation
namespace VerificationExamples.DesignReview

def review : Request :=
  ⟨"chase", "v1", "chase.txt",
    [Criterion.designReview "retry" "Would the shortcut reward justify another attempt?",
     Criterion.designReview "music" "Would the drum loop sustain tension during a chase?"],
    ⟨["codex", "claude"], 2⟩⟩

#guard review.validate.isOk
#guard (review.task "codex").isOk
end VerificationExamples.DesignReview
```

Both evaluators must rate each choice `favorable` for this review to pass.
One `mixed` rating and one `favorable` rating give an inconclusive result.
If the text gives no basis for a prediction, use `missing`.
The ratings describe expected effects. They do not measure player behavior or audio quality.

Give each check a key that you can keep when you reorder the plan.
Use {name Gamelib.Evaluation.Review.route}`Review.route` to separate predictions and factual questions from local checks.
In this chase, the guard starts a drum loop when the runner comes into view.

Import `Gamelib.Verification.Evaluation.Brief`.

```lean
open Gamelib.Evaluation
namespace VerificationExamples.Chase

def music : MusicDirection :=
  ⟨"Chase", "Tension", "When the guard sees the runner", .score "Drum loop"⟩

def checks : List Review :=
  [⟨"tension", "Will the loop sustain tension?", .prediction⟩,
   ⟨"cue", "Which instrument starts the chase?", .fact ["drums","flute"] ["drums"]⟩,
   ⟨"delay", "Check the 100 ms limit.", .executable (80 ≤ 100)⟩,
   ⟨"music", "Check the music direction.", .structural music.missingFields⟩]

def saved := ["delay","music","cue","tension"]
#guard (Review.route checks saved).toOption.any fun plan =>
  plan.localPassed && plan.criteria.map Criterion.key == ["tension","cue"]
#guard (Review.route checks.tail saved).toOption.isNone
#guard {music with choice := .silence "Listen for footsteps"}.missingFields == []
#guard {music with transition := ""}.missingFields == ["transition"]
end VerificationExamples.Chase
```

Save the keys separately. The check rejects a missing key or a duplicate across any two checks.
It does not compare the meaning of two instructions with the same key.
Use only `plan.criteria` in the external request. Check `plan.localPassed` separately.
{name Gamelib.Evaluation.MusicDirection.missingFields}`MusicDirection.missingFields` checks the scene, mood and transition condition.
Supply a cue or a reason for silence. A complete description gives no evidence of the sound in a build.

# Detect a weaker timing check
%%%
tag := "verification-check-revision"
%%%

Both versions accept an 80 ms delay. The new limit also accepts 101 ms.
Use {name Gamelib.Check.newlyAccepted}`Check.newlyAccepted` to find that change.

Import `Gamelib.Logic.RuleSuite`.

```lean
namespace VerificationExamples.DelayRevision
open Gamelib
def limit (ms : Nat) : Check Nat := ⟨"cue delay", (· ≤ ms)⟩
#guard (limit 120).newlyAccepted (limit 100) [80] == []
#guard (limit 120).newlyAccepted (limit 100) [80,100,101,120,121] == [101,120]
example : (limit 90).Refines (limit 100) := by
  simp [Check.Refines, limit]
  omega
end VerificationExamples.DelayRevision
```

{name Gamelib.Check.Refines}`Check.Refines` requires every input that passes the new rule to pass the old rule.
The proof covers all natural numbers. For a finite domain, use
{name Gamelib.Check.refines_iff}`Check.refines_iff` with a proof that the list contains every input.

# Trace the impact of an implementation change
%%%
tag := "verification-trace-design"
%%%

A shop charges twice the base cost. Find the rule that needs a new check after a cost change.

Declare each rule and the sample list as separate {name Gamelib.DesignDoc.Tracked}`Tracked` definitions.
Use {name Gamelib.DesignDoc.Tracked.of}`Tracked.of` in a definition without parameters.
Keep the name and declaration context that Lean supplies.
Do not override the context with `with_decl_name%`. This can cause the checker to skip a changed rule or sample.
Pass the definitions to {name Gamelib.DesignDoc.Review}`Review` without changing their fields.
Use checks and labeled samples with the same input type. Let Lean infer the domain from a closed type name or a `Lean.ToExpr` instance.
For a generic helper, supply `[Lean.ToExpr D]`. The check compares types. It cannot compare the stored values.

Import `Gamelib.Tactic.DesignTrace`, `Gamelib.Tactic.RuleSuite`.

```lean
namespace TraceWorkshop
open Lean Gamelib Gamelib.DesignDoc

def base := 4
def cost := base * 2
def allowed : Tracked (Check Nat) :=
  .of ⟨"Not enough coins",fun n => n ≥ cost⟩
def samples : Tracked (List (String × Nat)) :=
  .of [("exact",8),("extra",9)]
def shop : Review Nat := ⟨[allowed],samples⟩

run_cmd do
  let laws := findSignatures (← getEnv) [`Gamelib.RuleSuite] [``Gamelib.RuleSuite.affected] true
  unless laws.contains ``Gamelib.RuleSuite.mem_affected do throwError "Missing selection theorem"
  let current ← shop.guardChanges [`TraceWorkshop]
  let old := current.map fun s =>
    if s.key == "TraceWorkshop.base" then {s with revision := "earlier"} else s
  let .ok delta := diff (attach old) (attach current) | throwError "Invalid links"
  let paths := delta.paths (attach old) (attach current)
  unless paths.contains ⟨"TraceWorkshop.allowed",2,["TraceWorkshop.cost","TraceWorkshop.base"]⟩ do
    throwError "Missing the path from eligibility to base cost"
  discard <| shop.guardChanges [`TraceWorkshop] old toString

end TraceWorkshop
```

Use {name Gamelib.DesignDoc.findSignatures}`findSignatures` to find related definitions and theorems.
The example restricts the search to theorems about {name Gamelib.RuleSuite.affected}`RuleSuite.affected`.
The search checks names in signatures. It skips bodies and keeps aliases intact.

The first call to {name Gamelib.DesignDoc.Review.guardChanges}`Review.guardChanges` checks both samples.
The example changes one fingerprint to simulate an earlier revision.
{name Gamelib.DesignDoc.Comparison.paths}`Comparison.paths` shows one shortest path from each affected declaration to a change.
The eligibility rule uses the cost. The cost uses the base cost.
The second call checks the affected rule. If a case fails, `toString` supplies its input for the error message.

To compare builds, save the source list from a successful check with {name Lean.toJson}`Lean.toJson`.
Read the list with {name Lean.fromJson?}`Lean.fromJson?`.
A change to the sample list selects all rules.
{name Gamelib.DesignDoc.capture}`DesignDoc.capture` follows references in types and available bodies within the specified namespaces.
It includes `partial` definitions and `implemented_by` targets. It does not see code behind `extern` or `csimp`.
Fingerprints include constructor order. Different declarations can have the same fingerprint.
If the snapshot format, namespaces, external inputs or toolchain change, run all checks without the saved snapshot.
Save a new snapshot only after all checks pass.

For runtime inputs, use {name Gamelib.DesignDoc.Source.checkedRow}`Source.checkedRow` to record the case data.
Use {name Gamelib.DesignDoc.attach}`DesignDoc.attach` to add the dependencies.
It preserves duplicate source keys even when a row supplies evidence for that key.
{name Gamelib.DesignDoc.diff}`DesignDoc.diff` rejects these duplicates.
{name Gamelib.RuleSuite.guardAffected}`RuleSuite.guardAffected` returns zero if no rule key matches.
It rejects an empty suite or sample list.

# Distinguish a cutoff from an exclusion
%%%
tag := "verification-outcomes"
%%%

A switch starts off. The first query stops before it can reach the on state. The last query exhausts both states.

Import `Gamelib.Verification.Outcome`, `Gamelib.Verification.Reachability.Search`.

```lean
namespace VerificationExamples.Switch
open Gamelib Gamelib.Verification

def toggle : Gamelib.System Bool Unit Unit := ⟨false,fun s _ => some ⟨!s,[]⟩⟩
#guard Outcome.route (toggle.findRoute [()] 0 id) == .cutoff
#guard Outcome.route (toggle.findRoute [()] 1 id) == .witness
#guard Outcome.route (toggle.findRoute [()] 1 (fun _ => false)) == .excluded
#guard !(Outcome.contact (.unresolved 0 1)).conclusive
end VerificationExamples.Switch
```

Keep the original result for diagnostics. {name Gamelib.Verification.Outcome.conclusive}`Outcome.conclusive` says whether the search settled its question. A witness to a violation means that the design failed the check.
