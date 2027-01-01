import VersoManual
import Gamelib.Core.Budget
import Gamelib.Core.Pareto.Pairs
import Gamelib.Core.Rounding
import Gamelib.Simulation.AttemptPlan.Stock
import Gamelib.Simulation.Exchange.Sequence
import Gamelib.Verification.Balance
import Gamelib.Verification.Balance.Cash
import Gamelib.Verification.Balance.Growth
import Gamelib.Verification.Economy
import Gamelib.Verification.Ledger
import Gamelib.Verification.Orbit.Reserve
import Gamelib.Verification.Orbit.Shortage
import Gamelib.Verification.Orbit.Totals
import Gamelib.Verification.Production
import Gamelib.Verification.Production.Cost
import Gamelib.Verification.Production.Planning
import Gamelib.Verification.Production.Requirements

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Economy and production" =>
%%%
tag := "economy"
%%%

* Payments: {ref "economy-count-batches"}[batches for an order], {ref "economy-fund-a-sequence-of-payments"}[a sequence of payments] and {ref "economy-reconcile-item-counts-with-events"}[item counts].
* Money loops: {ref "economy-find-repeatable-gains"}[repeatable gains] and {ref "economy-bound-cash-over-any-number-of-trades"}[a bound for any number of trades].
* Crafting: {ref "economy-check-crafting-and-exchanges-across-several-resources"}[exchanges across several resources].
* Production: {ref "economy-sum-production-and-consumption-over-many-cycles"}[many cycles].

For win rates, cards and progress, see {ref "balance"}[simulations and balance].

# Count batches for an order
%%%
tag := "economy-count-batches"
%%%

A furnace produces four tiles per batch. Twelve tiles need three batches.
One more tile requires a fourth batch. Use {name Gamelib.Rounding.ceilDiv?}`Rounding.ceilDiv?`
if the player can select a recipe with an unknown yield.

Import `Gamelib.Core.Rounding`.

```lean
namespace EconomyExamples.Batches
open Gamelib

#guard Rounding.ceilDiv 12 4 == 3
#guard Rounding.ceilDiv 13 4 == 4
#guard Rounding.ceilDiv? 0 4 == some 0
#guard Rounding.ceilDiv? 0 0 == none

example (tiles batches : Nat) : Rounding.ceilDiv tiles 4 ≤ batches ↔ tiles ≤ batches * 4 :=
  Rounding.ceilDiv_le_iff tiles 4 batches (by decide)
end EconomyExamples.Batches
```

The size must be positive. {name Gamelib.Rounding.ceilDiv?_eq_some}`Rounding.ceilDiv?_eq_some`
proves that the returned count covers the order and that every smaller count falls short.

# Fund a sequence of payments
%%%
tag := "economy-fund-a-sequence-of-payments"
%%%

A workshop spends four coins on materials, earns two, pays three for delivery and collects six on completion. The order earns one coin overall. Before the last payment arrives, the workshop has spent five more coins than it has received.

Import `Gamelib.Core.Budget`.

```lean
namespace EconomyExamples.Workshop
open Gamelib

def order : List Int := [-4, 2, -3, 6]
#guard Budget.required order == 5
#guard Budget.closing? 5 order == some 6
#guard Budget.closing? 4 order == none
#guard Budget.statement? 5 order == some ⟨6,8,7⟩
#guard (Budget.statement? 5 [-4,2]).bind (·.apply? [-3,6]) == some ⟨6,8,7⟩
#guard Budget.statement? 4 order == none
#guard Budget.required ([5, -2] ++ [-6]) == 3
#guard Budget.required ([-6] ++ [5, -2]) == 6
#guard Budget.required [6, -4, 2, -3] == 0

example (coins : Int) : Budget.solvent coins order ↔ 5 ≤ coins := by
  rw [Budget.solvent_iff]
  have reserve : Budget.required order = 5 := by decide
  rw [reserve]

example : ¬ Budget.solvent 4 order := by
  rw [Budget.solvent_iff]
  decide
end EconomyExamples.Workshop
```

Use {name Gamelib.Budget.statement?}`Budget.statement?` to track a reward that depends on total receipts or spending.
The workshop starts with five coins. It receives eight, spends seven and ends with six.
The starting coins do not count toward either total. A positive refund counts as a receipt.
Use {name Gamelib.Budget.Statement.apply?}`Statement.apply?` to continue with another batch.
{name Gamelib.Budget.Statement.apply_append}`Statement.apply_append` proves that splitting the order preserves the result.

{name Gamelib.Budget.solvent_iff}`Budget.solvent_iff` covers the opening balance and every settlement. {name Gamelib.Budget.closing?}`Budget.closing?` computes the final balance in one pass. With 4 coins the balance falls to −1 before the payment of 6 arrives. `Budget.closing_isSome` proves that the calculation succeeds exactly when the order stays solvent. Moving the final payment to the start lets the workshop accept the order with no reserve.

To combine two batches, subtract the first batch’s net change from the second batch’s reserve. Take the larger of that amount and the first batch’s reserve. {name Gamelib.Budget.required_append}`Budget.required_append` proves this rule. In the example, receiving 5 and paying 2 leaves 3 toward the bill of 6. Paying that bill first requires the full 6 up front.

{name Gamelib.Budget.closing_append}`Budget.closing_append` lets you settle the batches separately. Pass the first closing balance to the second batch. If the first batch fails, the combined order fails too.

# Reconcile item counts with events
%%%
tag := "economy-reconcile-item-counts-with-events"
%%%

A player earns one token. A second action silently adds a duplicate. Use `Ledger.findIssue` to locate the first unexplained inventory change.

Import `Gamelib.Verification.Ledger`.

```lean
namespace EconomyExamples.ReconcileItemCountsWithEvents
open Gamelib

def rewards : System Nat Unit String where
  initial := 0
  step n _ := match n with
    | 0 => some ⟨1,["award"]⟩
    | 1 => some ⟨2,[]⟩
    | _ => none

def credit : Exchange String := ⟨[],[("token",1)]⟩
def debit : Exchange String := ⟨[("token",1)],[]⟩

def book : Ledger Nat String String where
  items n := List.replicate n "token"
  entries e := if e == "award" then [credit] else []

#guard (book.audit ["token"]).findIssue rewards [] 0 == .found []
#guard (book.audit ["token"]).diagnose rewards [] == some (.count "token" 1 0)
#guard book.findIssue rewards [()] 2 == .found [(),()]
#guard book.diagnose rewards [(),()] == some (.count "token" 1 2)
#guard Exchange.discrepancy? [] [] [credit,debit] == none
#guard Exchange.discrepancy? [] [] [debit,credit] == some (.unfunded 0)
#guard (book.audit []).diagnose rewards [(),()] == some (.count "token" 1 2)
#guard Exchange.firstMissingItem? ["gem","coin","gem"] ["gem"] == some ("gem",1)
#guard Exchange.firstMissingItem? ["gem","gem"] ["coin","gem","gem"] == none
#guard Exchange.discrepancy? ["gem","gem","coin"] ["coin","coin"] [] ==
  some (.count "gem" 2 0)
#guard Exchange.discrepancy? ["coin","gem","gem"] ["coin","coin"] [] ==
  some (.count "coin" 1 2)
end EconomyExamples.ReconcileItemCountsWithEvents
```

Use {name Gamelib.Exchange.firstMissingItem?}`Exchange.firstMissingItem?` to check a recipe.
Pass the required items first and the available items second. Each entry counts as one unit.
The first recipe needs two gems and a coin. Only one gem is available. The check reports
the missing gem because gems appear first in the recipe. The second recipe permits the extra coin. An empty recipe also passes.
Use {name Gamelib.Exchange.firstMissingItem_eq_none_iff}`Exchange.firstMissingItem_eq_none_iff`
to relate a successful check to the count of each kind.

Each list entry represents one item. Order does not affect counts. `entries` turns each emitted event into zero or more exchanges. The ledger applies them in order and charges costs before crediting outputs. It checks inventory after every accepted action. `Ledger.findIssue` uses the observed opening inventory as its starting balance. Use `book.audit opening` to require specific opening counts. This check can {ref "verification-search-several-checks-in-one-pass"}[run alongside other audits].

`.unfunded i` identifies the first unpaid exchange, numbered from zero within the action. `.count kind expected actual` reports the first discrepancy in the order of the opening items, closing items and exchange kinds for that step. The check includes items mentioned only by the events. `Exchange.discrepancy_none` proves that a clear result means settlement succeeds and every count agrees.

`book.audit opening` and `Exchange.discrepancy?` count items in a hash map, so item kinds must be hashable. The last two checks have the same counts. Moving the coin to the front changes which error appears first.

`Ledger.findIssue_spec` and `findIssue_last` prove that the shortest failing replay ends at the reported discrepancy. Rejected inputs stop a branch. A cutoff covers the supplied depth. If the input list covers every enabled action and the search returns `.unreachable`, `Ledger.replay_balance` covers every successful replay. Its complete event history settles to the observed final inventory.

## Verify the sender and recipient
%%%
tag := "economy-verify-the-sender-and-recipient"
%%%

A player gives a gem to a teammate. If the gem stays with the sender, the team still has one gem. Use `Ledger.byOwner` to check each player's balance against the transfer.

Import `Gamelib.Verification.Ledger`.

```lean
namespace EconomyExamples.VerifyTheSenderAndRecipient
open Gamelib

def trade : Ledger Bool Unit (String × String) :=
  Ledger.byOwner (fun _ => ["Ada","Bo"])
    (fun owner moved => if owner == (if moved then "Bo" else "Ada") then ["gem"] else [])
    (fun _ => [.transfer "Ada" "Bo" "gem" 1])

def handoff (moved : Bool) : System Bool Unit Unit :=
  ⟨false,fun _ _ => some ⟨moved,[()]⟩⟩

#guard trade.diagnose (handoff true) [()] == none
#guard trade.diagnose (handoff false) [()] == some (.count ("Ada","gem") 0 1)
#guard trade.diagnose (handoff true) [(),()] == some (.unfunded 0)

example (s out : Stock (String × String)) (n : Nat)
    (paid : (Exchange.transfer "Ada" "Bo" "gem" n).settle s = some out) :
    out ("Ada","gem") + out ("Bo","gem") = s ("Ada","gem") + s ("Bo","gem") ∧
      out ("Ada","coin") = s ("Ada","coin") :=
  ⟨Exchange.transfer_total paid, Exchange.transfer_other paid _ (by decide) (by decide)⟩

def shipment := Exchange.transferVia "Ada" "Bo" ["Depot"] "gem" 1
#guard shipment == [.transfer "Ada" "Depot" "gem" 1, .transfer "Depot" "Bo" "gem" 1]
#guard Exchange.discrepancy? [("Ada","gem")] [("Bo","gem")] shipment == none
#guard Exchange.discrepancy? [] [] shipment == some (.unfunded 0)
end EconomyExamples.VerifyTheSenderAndRecipient
```

{name Gamelib.Exchange.transfer}`Exchange.transfer` charges the sender before it credits the recipient.
A transfer to the same owner still requires enough stock.
For every successful transfer, {name Gamelib.Exchange.transfer_total}`Exchange.transfer_total`
proves that both owners together keep the same number of gems.
{name Gamelib.Exchange.transfer_other}`Exchange.transfer_other` proves that Ada keeps her coins.

Use {name Gamelib.Exchange.transferVia}`Exchange.transferVia` to record each handoff.
The depot receives the gem before it sends the gem to Bo.
{name Gamelib.Exchange.run_transferVia}`Exchange.run_transferVia` proves that a route
and a direct transfer give the same final balances or both fail.
The theorem assumes that each stop forwards the full quantity.
Record fees and other actions as separate exchanges.

For grants and costs, use `(owner,item)` as the exchange key. The ledger compares counts
after each accepted action. It checks affordability in event order, so a recipient
can pass an item on within that action.

`Ledger.byOwner_stock` gives each listed owner's count and zero for anyone outside the list. Repeating a name does not double the balance. The roster determines which holdings you observe. Check membership separately if the rules forbid temporary transfers through unlisted owners. For mounted items, see {ref "assets-check-inventory-across-several-characters"}[character inventories].

# Find repeatable gains
%%%
tag := "economy-find-repeatable-gains"
%%%

Import `Gamelib.Verification.Balance.Cash`.

```lean
namespace EconomyExamples.FindRepeatableGains
open Gamelib

def shop : Gamelib.System Bool Bool Int :=
  ⟨false, fun owned buy =>
    if owned == buy then none else some ⟨buy, [if buy then -4 else 5]⟩⟩

#guard (shop.profitable [true, false] 2 3).isNone
#guard (shop.profitable [true, false] 2 4).map Trace.actions == some [true, false]
end EconomyExamples.FindRepeatableGains
```

Use signed signals for cash changes in settlement order. Include inventory, remaining stock, cooldowns and other constraints in the state. The model assumes cash affects feasibility only through solvency. The search requires a return to the initial state. Use `opportunity` with separate setup and cycle limits when a purchase or unlock must come first.

For a custom search, pass {name Gamelib.System.findTraceResult}`System.findTraceResult` an evaluator that returns `none` to skip a trace or `some result` to keep it. The search tries the empty trace first, then accepted histories up to the input limit in increasing length and action-list order. It returns the first successful trace together with the evaluator’s result. Histories that end in the same state remain distinct.

`findTraceResult_sound` proves that replay produces the reported outcome and that the evaluator returns the reported value. `findTraceResult_none` rules out success only for accepted histories built from the supplied choices through the limit.

`profitable_sound` proves that the first run stays solvent and repeating the same actions yields a positive gain multiplied by the repetition count. `Budget.solvent_repeat` proves that every repetition stays solvent given the same cash flows.

Import `Gamelib.Verification.Balance` for `dominates`, which checks weak dominance over the listed opposing choices. One strategy must do at least as well on each and better on at least one.

## Find the first invalid reward increase
%%%
tag := "economy-reward-increase"
%%%

Import `Gamelib.Verification.Balance.Growth`.

```lean
namespace EconomyExamples.RewardIncrease
open Gamelib

def rewards : Growth Nat := ⟨[1, 2], 4, 2⟩
#guard (List.range 4).map rewards.value == [1, 2, 4, 8]
#guard rewards.firstJump 2 2 == none
#guard rewards.firstJump 2 3 == some 3
#guard (Growth.mk [5] 4 1 : Growth Nat).firstJump 2 1 == some 1
end EconomyExamples.RewardIncrease
```

Levels start at zero. The increase from 2 to 4 meets the cap of 2 exactly. The next increase reaches 8, so the first invalid destination is level 3. A decrease also fails, as the last check shows.

`firstJump` scans up to and including the requested destination level and stops at the first failure. `Growth.firstJump_eq_some_iff` proves that the reported step fails and all earlier steps pass. `Growth.firstJump_iff` describes what a result of `none` guarantees through the selected level.

## Bound cash over any number of trades
%%%
tag := "economy-bound-cash-over-any-number-of-trades"
%%%

Use `System.auditCash` to check all finite sequences of the supplied actions. In this shop action 0 pays an unlock fee of 2. Action 1 buys an item for 4 and action 2 sells it for 5.

Import `Gamelib.Verification.Economy`.

```lean
namespace EconomyExamples.BoundCashOverAnyNumberOfTrades
open Gamelib

def market : Gamelib.System Nat Nat Int :=
  ⟨0,fun s a => match s,a with
    | 0,0 => some ⟨1,[-2]⟩
    | 1,1 => some ⟨2,[-4]⟩
    | 2,2 => some ⟨1,[5]⟩
    | _,_ => none⟩

#guard market.auditCash [0,1,2] 5 3 == .bounded 5 []
#guard market.auditCash [0,1,2] 6 3 == .gain [0] [1,2]
#guard market.auditCash [0,1,2] 6 2 == .stateLimit
end EconomyExamples.BoundCashOverAnyNumberOfTrades
```

The audit applies each action’s cash flows in order and stops at the first negative balance. With 1 in hand, paying 2 before receiving 3 fails even though the net gain is positive. Receiving 3 first succeeds.

Starting with 5, the player cannot afford the first item after unlocking the shop. The empty path attains the maximum balance of 5. Starting with 6, the player can pay the fee once and repeat the buy and sell cycle for a gain of 1 each time.

:::table +header
*
  * Result
  * Guarantee
*
  * `.bounded ceiling path`
  * Every solvent sequence ends at or below the ceiling. The supplied path reaches it. See `auditCash_bounded` and `auditCash_peak`.
*
  * `.gain setup cycle`
  * Run the setup once, then repeat the cycle. `auditCash_unbounded` proves that a solvent sequence can exceed any proposed ceiling.
*
  * `.stateLimit`
  * The search exhausted its allowance of distinct states, including the initial state. The result is inconclusive.
*
  * `.negativeCash`
  * The opening balance violates the solvency rule.
*
  * `.invalidCertificate`
  * Replay or the upper balance check failed. The result is inconclusive.
:::

The search keeps the highest funded balance found at each state. Include every condition that changes prices, availability or rewards in the state. Cash outside the state can affect only the ability to pay. Solvency applies after each signed signal in order. The maximum balance applies between actions. For example, receiving 50 and paying 50 in the same action requires no opening cash and leaves the balance unchanged.

Use `gainLoop` to check a proposed setup and cycle. `gainLoop_sound` proves the final balance formula and solvency for every repetition count. `opportunity_sound` connects a successful bounded `opportunity` search to the same check.

## Fund repeated attempts with several resources
%%%
tag := "economy-fund-repeated-attempts-with-several-resources"
%%%

A player starts with two keys and one energy. A miss on the first chest returns one key and two energy, enough for the second chest. A second miss returns one key. The player needs one more energy to open the third chest and guarantee a map.

Import `Gamelib.Simulation.AttemptPlan.Stock`.

```lean
namespace EconomyExamples.FundRepeatedAttemptsWithSeveralResources
open Gamelib

inductive Item where
  | key | energy
  deriving DecidableEq
open Item

def initial : Stock Item
  | key => 2
  | energy => 1

def chest : Distribution String := ⟨[("map",1),("coin",1)],by decide⟩
def found (item : String) := item == "map"
def route : List (FirstHit.StockAttempt Item String) := [
  {costs := [(key,2),(energy,1)], onMiss := [(key,1),(energy,2)], table := chest},
  {costs := [(key,1),(energy,2)], onMiss := [(key,1)], table := chest},
  {costs := [(key,1),(energy,1)], table := .certain "map"}]

#guard FirstHit.affordableWithStock route initial == 2
#guard FirstHit.probabilityWithStock found route initial == 3/4
#guard (FirstHit.stockDraw found route initial).probability Option.isNone == 1/4
#guard (FirstHit.minimumStock found route 1).map (fun s => (s key,s energy)) == some (2,2)
#guard (FirstHit.minimumGrant found route initial 1).map (fun g => (g key,g energy)) ==
  some (0,1)
end EconomyExamples.FundRepeatedAttemptsWithSeveralResources
```

`StockAttempt` pairs a weighted table with costs and a fixed bundle granted on a miss. Repeated entries for a resource add up. The player pays in full before each draw, so a refund cannot fund its own attempt. The first success ends the run. If the next attempt costs too much, the player stops there. Use a {ref "finite-separate-successful-runs-from-abandoned-attempts"}[Markov chain] if different misses change the next table.

`affordableWithStock` counts how many attempts the player can fund along the all-miss path. It can count attempts after a guaranteed hit. Those outcomes have zero weight in `stockDraw`. For a fixed list of exchanges without random outcomes, use `Exchange.affordablePrefix`.

`minimumStock_iff` proves that an inventory reaches the target probability exactly when it meets every required amount. `minimumGrant_iff` gives the same guarantee for extra resources added to the current inventory before play. A result of `none` means the schedule cannot meet the target even if the player can pay for every attempt. A target already met requires a grant of zero for each resource.

## Track balances when payouts vary by outcome
%%%
tag := "economy-track-balances-when-payouts-vary-by-outcome"
%%%

A chest costs one key. It can contain a map, a replacement key or nothing. Only the replacement key lets a player who starts with one key open the second chest. That chest always contains a map.

Import `Gamelib.Simulation.AttemptPlan.Stock`.

```lean
namespace EconomyExamples.TrackBalancesWhenPayoutsVaryByOutcome
open Gamelib

def chest : FirstHit.PayoutAttempt String String :=
  { costs := [("key",1)]
    table := ⟨[(("map",[("coin",4)]),1), (("retry",[("key",1)]),2),
                (("empty",[]),1)],by decide⟩ }

def bonus : FirstHit.PayoutAttempt String String :=
  { costs := [("key",1)], table := .certain ("map",[("coin",1)]) }

def results := FirstHit.stockOutcomes (· == "map") [chest,bonus]
  (fun k => if k == "key" then 1 else 0)

#guard results.probability (fun r => r.status == .hit "map") == 3/4
#guard results.probability (fun r => r.status == .shortfall) == 1/4
#guard results.expectation (fun r => r.remaining "coin") == 3/2
#guard results.expectation (fun r => r.attempts) == 3/2
end EconomyExamples.TrackBalancesWhenPayoutsVaryByOutcome
```

Each entry pairs an outcome with its payout. A hit credits the payout and ends the run. A shortfall leaves the inventory and paid attempt count unchanged. The status is `.missed` if the schedule ends without a hit or a shortfall, including an empty schedule. Use `step.withPayouts hit` to convert a fixed-refund `StockAttempt` with no payout on a hit.

`stockOutcomes` merges paths with the same status, paid attempt count and balances after each draw. The number of distinct inventories can still grow exponentially. Use `probabilityWithStock` for long fixed-refund schedules when only the chance of success matters.

## Replay recorded payouts
%%%
tag := "economy-replay-recorded-payouts"
%%%

Use the original weighted tables and record one zero-based ticket per paid attempt. In this example tickets 0 and 1 return the key. Ticket 2 awards a map and stops the run.

Import `Gamelib.Simulation.AttemptPlan.Stock`.

```lean
namespace EconomyExamples.ReplayRecordedPayouts
open Gamelib

def chest : FirstHit.PayoutAttempt String String :=
  { costs := [("key",1)]
    table := ⟨[(("retry",[("key",1)]),2),(("map",[]),1)],by decide⟩ }

def replay := FirstHit.replayStock (· == "map") [chest,chest]
  (fun k => if k == "key" then 1 else 0)

private def checkResult1 : Bool :=
  match replay [1,2] with
    | .ok r => r.drawn.map Prod.fst == ["retry","map"] &&
        r.remaining "key" == 0 && r.status == .hit "map"
    | .error _ => false
#guard checkResult1

private def checkResult2 : Bool :=
  match replay [1,3] with
    | .error (.invalid 1 3 3) => true
    | _ => false
#guard checkResult2
end EconomyExamples.ReplayRecordedPayouts
```

Errors identify the first bad entry by its zero-based index. `.missing i` means the player can pay for attempt `i` but the recording ended. `.invalid i t bound` means ticket `t` must be less than `bound`. A shortfall consumes no ticket. A ticket after a hit, a shortfall or the end of the schedule gives `.extra i t`.

`replayStock_spec` proves that each accepted ticket accounts for one paid attempt and one recorded draw. Applying the corresponding costs and payouts as exchanges gives exactly the reported balances. Replaying one recording checks one path. Use `stockOutcomes` for the distribution across paths.

# Check crafting and exchanges across several resources
%%%
tag := "economy-check-crafting-and-exchanges-across-several-resources"
%%%

An exchange pays all costs before crediting any output. In this example, smelting takes three ore and a tool. It returns the tool along with one bar. Salvaging the bar yields four ore.

Import `Gamelib.Verification.Production`.

```lean
namespace EconomyExamples.CheckCraftingAndExchangesAcrossSeveralResources
open Gamelib

inductive Material where
  | ore | tool | bar
  deriving DecidableEq, Hashable

open Material

def smelt : Exchange Material := ⟨[(ore,3),(tool,1)],[(tool,1),(bar,1)]⟩
def salvage : Exchange Material := ⟨[(bar,1)],[(ore,4)]⟩
def stock : Stock Material := fun k => match k with
  | ore => 3
  | tool => 1
  | bar => 0

#guard Exchange.canPay smelt.costs stock
#guard !Exchange.canPay [(ore,2),(tool,1),(ore,2)] stock
#guard [ore,tool,bar].map (Exchange.required [smelt,salvage]) == [3,1,0]
#guard Exchange.openingShortfalls stock [smelt,smelt] == [(ore,3)]
#guard Exchange.openingShortfalls stock [smelt,salvage,smelt] == []
def firstUnpaid (steps : List (Exchange Material)) : Option Nat :=
  match Exchange.runChecked stock steps with
  | .ok _ => none
  | .error index => some index

#guard firstUnpaid [smelt,smelt] == some 1
#guard (Exchange.runChecked stock [smelt,salvage]).toOption.any fun final =>
  [ore,tool,bar].map final == [4,1,0]

def goal := [(ore,1),(tool,1),(bar,1)]
#guard Exchange.plan [smelt,salvage] stock goal 2 == .cutoff
#guard Exchange.plan [smelt,salvage] stock goal 3 == .found [smelt,salvage,smelt]

private def checkResult1 : Bool :=
  match Exchange.audit [smelt,salvage] stock 2 with
    | .growth .ore setup cycle => setup.isEmpty && cycle == [smelt,salvage]
    | _ => false
#guard checkResult1

def consumeTool := {salvage with costs := [(bar,1),(tool,1)]}
private def checkResult2 : Bool :=
  match Exchange.audit [smelt,consumeTool] stock 3 with
    | .bounded cap => [ore,tool,bar].map cap == [4,1,1]
    | _ => false
#guard checkResult2
end EconomyExamples.CheckCraftingAndExchangesAcrossSeveralResources
```

Returning the tool lets the player gain one ore per cycle forever. Consuming it instead leaves at most four ore. The three bounds apply separately. A player cannot hold four ore, a tool and a bar together in this example.

{name Gamelib.Exchange.canPay}`Exchange.canPay` checks the cost list against the opening stock. The two ore charges of 2 require 4 ore together. The tool between them does not split the bill.

{name Gamelib.Exchange.runChecked}`Exchange.runChecked` returns the final inventory on success. Smelting twice without salvaging fails at index 1 because the first smelt spends all three ore. `runChecked_error` proves that every exchange before the reported index succeeds and the next one fails. `runChecked_toOption` recovers the result of `Exchange.run` when the index is unnecessary.

Use `Exchange.required` to calculate the minimum opening inventory for a fixed sequence. `run_iff` proves that the sequence succeeds exactly when the player has enough of each kind. Duplicate costs add together. A returned tool still counts toward the opening requirement.

Use {name}`Gamelib.Exchange.openingShortfalls` to list the missing units in order of first cost. Two smelts need three more ore. Salvage between the smelts supplies enough ore for the second one. {name}`Gamelib.Exchange.openingShortfalls_nil_iff` proves that the list is empty exactly when the sequence can run. This check has no inventory capacity limit.

Use `Exchange.requiredFor goal steps` when the player must keep specific items after the last step. To find the steps, call `Exchange.plan rules stock goal limit`. The first smelt uses all three ore. Salvaging the bar gives four ore, so the second smelt leaves one ore alongside the tool and bar.

`Exchange.plan_spec` proves that a returned plan uses the fewest recipes. The search works backwards from the combined goal, adding duplicate quantities. At each depth it can discard a sequence if another needs no more opening stock of any kind. If no new requirements survive and no plan fits the stock, `.unreachable` rules out every length. A `.cutoff` rules out plans up to and including the recipe limit. The limit counts recipe applications, so a single depth can still contain many competing inventories.

## Settle many resource kinds in one batch
%%%
tag := "economy-indexed-settlement"
%%%

A workshop starts with three boards and a saw. Building a crate spends the boards in two debits and returns the saw. A second build fails unless the workshop dismantles the crate first.

Import `Gamelib.Simulation.Exchange.Sequence`.

```lean
namespace EconomyExamples.IndexedSettlement
open Gamelib

def opening : Stock String
  | "board" => 3
  | "saw" => 1
  | _ => 0

def build : Exchange String :=
  ⟨[("board",2),("saw",1),("board",1)], [("crate",1),("saw",1)]⟩
def dismantle : Exchange String := ⟨[("crate",1)], [("board",3)]⟩

#guard (build.settle opening).any fun s =>
  s "board" == 0 && s "saw" == 1 && s "crate" == 1

def failure (steps : List (Exchange String)) : Option Nat :=
  match Exchange.runChecked opening steps with
  | .error i => some i
  | .ok _ => none

#guard failure [build,build] == some 1
#guard failure [build,dismantle,build] == none
#guard failure [build,dismantle,build,build] == some 3

end EconomyExamples.IndexedSettlement
```

Use `settle` for one exchange or `runChecked` for a sequence. Compiled `runChecked` shares one hash map across the steps. Each debit reads the current balance, including any earlier debits for the same kind. Outputs arrive only after all costs have been paid. A stored zero overrides the opening quantity.

`runChecked` needs `DecidableEq` and `Hashable`. For a custom loop, `settleInto` updates the map of one exchange and `readStock` reads it. `settleInto_eq` proves agreement with `settle` even when keys collide.

The failure index starts at zero. When splitting a run into two batches, add the first batch's length to a failure index from the second. `runChecked_append` proves this rule.

## Check a fixed recipe sequence
%%%
tag := "economy-check-production"
%%%

A dye shop needs two berries to make one vial. The order requires a full vial and one berry left in storage. Two berries pay for the recipe. Three cover the order.

Import `Gamelib.Verification.Production.Requirements`.

```lean
namespace EconomyExamples.DyeOrder
open Gamelib

def mix : Exchange String := ⟨[("berry",2)],[("vial",1)]⟩
def order := [("vial",1),("berry",1)]
def pantry (n : Nat) := Exchange.amount [("berry",n)]

#guard Exchange.requiredFor order [mix] "berry" == 3
#guard Exchange.checkProduction [mix] (pantry 3) order [mix]
#guard !Exchange.checkProduction [mix] (pantry 2) order [mix]
#guard !Exchange.checkProduction [] (pantry 3) order [mix]
end EconomyExamples.DyeOrder
```

`checkProduction_iff` describes the accepted sequences. They use listed recipes, pay each cost before receiving outputs and finish with enough stock for the entire order. The check accepts no other sequence. The last check fails because the recipe list is empty. Use `Exchange.plan` from `Gamelib.Verification.Production.Planning` to search for a shortest sequence.

## Find the smallest grants that unlock crafting
%%%
tag := "economy-find-the-smallest-grants-that-unlock-crafting"
%%%

A player has two ore. Smelting a bar costs three ore and requires a reusable tool. The designer can grant one ore and one tool, or give the player a bar directly.

Import `Gamelib.Verification.Production.Planning`.

```lean
namespace EconomyExamples.FindTheSmallestGrantsThatUnlockCrafting
open Gamelib

def smelt : Exchange String :=
  ⟨[("ore",3),("tool",1)],[("bar",1),("tool",1)]⟩

def grants := Exchange.supplies [smelt] (Exchange.amount [("ore",2)]) [("bar",1)] 1
#guard grants.length == 2
#guard grants.any fun x => x.extra == [("bar",1)] && x.steps.isEmpty

def budget := Exchange.amount [("ore",1),("tool",1)]
#guard (grants.filter (·.fits budget)).map (·.steps) == [[smelt]]
#guard !(grants.any (·.fits (Exchange.amount [("ore",10)])))
end EconomyExamples.FindTheSmallestGrantsThatUnlockCrafting
```

`Exchange.supplies` returns one recipe sequence per minimal grant. A grant is minimal if reducing any quantity makes the goal impossible within the step limit unless another quantity increases. The sequence can be longer than the shortest one. When the player already has a feasible route, the only grant is empty.

`supplies_sound` proves that each sequence works. `supplies_cover` proves that every feasible grant covers a returned grant, and `supplies_pairwise` rules out duplicates and dominated grants. `supplies_minimal` proves that a feasible grant bounded by a returned grant must equal it in every kind. `supplies_fit_iff` lets you test many budgets against the same list. Set a kind's budget to zero to exclude it.

For other design tradeoffs, pass a reflexive, transitive comparison to `Pareto.frontier`. It keeps incomparable choices in input order and retains the last of several equivalent choices.

## Minimize two costs
%%%
tag := "economy-minimize-two-costs"
%%%

Compare recipes by coin cost and crafting time. A recipe drops out if another costs no more and takes no longer. When both measures tie, the last recipe wins.

Import `Gamelib.Core.Pareto.Pairs`.

```lean
namespace EconomyExamples.MinimizeTwoCosts
open Gamelib

structure Recipe where
  name : String
  coins : Nat
  ticks : Nat

def recipes : List Recipe :=
  [⟨"kiln",2,8⟩,⟨"press",5,3⟩,⟨"oven",5,8⟩,⟨"mold",2,8⟩]

#guard (Pareto.frontier₂ Recipe.coins Recipe.ticks recipes).map Recipe.name ==
  ["press","mold"]
end EconomyExamples.MinimizeTwoCosts
```

`Pareto.frontier₂_eq` proves that this returns the same list as `Pareto.frontier (Pareto.noMore price usage)`, including order and ties. It builds a {ref "planning-query-many-budgets"}[budget index] and queries it once per row. With constant-time measures and arithmetic, selection takes O(n log n) time. This bound covers filtering an existing list. It excludes generating or verifying the recipes.

Use `Pareto.frontierRat` for signed costs or fractions. It sorts each measure separately and assigns equal values the same rank. This preserves exact comparisons without rounding. Negate a measure to maximize it. The theorem `Pareto.frontierRat_eq` proves that the result matches the direct comparison, including the order and the last witness for each tied pair.

## Trade off grants against crafting steps
%%%
tag := "economy-trade-off-grants-against-crafting-steps"
%%%

Use `Exchange.supplyFrontier` when a faster route can justify a larger grant. A player can gather one token per action and spend two tokens on a pass. With no starting inventory, granting one token saves one action.

Import `Gamelib.Verification.Production.Planning`.

```lean
namespace EconomyExamples.TradeOffGrantsAgainstCraftingSteps
open Gamelib

def gather : Exchange String := ⟨[],[("token",1)]⟩
def redeem : Exchange String := ⟨[("token",2)],[("pass",1)]⟩
def routes := Exchange.supplyFrontier [gather,redeem] (fun _ => 0) [("pass",1)] 3

def fits (tokens actions : Nat) :=
  routes.any fun x =>
    x.fits (Exchange.amount [("token",tokens)]) && x.steps.length ≤ actions

#guard !fits 0 2
#guard fits 0 3
#guard fits 1 2
#guard fits 2 1
#guard routes.any fun x => x.extra == [("token",1)] && x.steps == [gather,redeem]
end EconomyExamples.TradeOffGrantsAgainstCraftingSteps
```

The list also includes the zero-action grant of a pass. The token-only budget in `fits` excludes it. Each retained sequence is shortest for its grant. Reducing any quantity or the step count requires increasing another quantity or the step count (`supplyFrontier_minimal`).

`supplyFrontier_fit_iff` proves the budget check for any action limit up to the original search limit. Each recipe counts as one action, even when recipes have different durations. Use `supplies` if only the grant matters. It can discard earlier routes as soon as a later route needs fewer resources.

## Compare crafting time with recipe count
%%%
tag := "economy-compare-crafting-time-with-recipe-count"
%%%

A workshop can turn a log into a chair in nine ticks. Cutting the log into boards and assembling them takes two ticks per step. With a nine-tick deadline the direct recipe takes the fewest actions. The two-step route finishes first.

Import `Gamelib.Verification.Production.Cost`.

```lean
namespace EconomyExamples.CompareCraftingTimeWithRecipeCount
open Gamelib

def direct : Exchange String := ⟨[("log",1)],[("chair",1)]⟩
def cut : Exchange String := ⟨[("log",1)],[("boards",1)]⟩
def assemble : Exchange String := ⟨[("boards",1)],[("chair",1)]⟩
def recipes := [direct,cut,assemble]
def stock := Exchange.amount [("log",1)]
def goal := [("chair",1)]
def ticks (e : Exchange String) := if e == direct then 9 else 2

#guard Exchange.planWithin recipes stock goal ticks 9 2 == .found [direct]
#guard Exchange.planWithin recipes stock goal ticks 4 2 == .found [cut,assemble]
#guard Exchange.planWithin recipes stock goal ticks 4 1 == .cutoff
#guard Exchange.leastCost recipes stock goal ticks 2 == some [cut,assemble]
#guard Exchange.totalCost ticks [cut,assemble] == 4
end EconomyExamples.CompareCraftingTimeWithRecipeCount
```

Use a fixed natural number per recipe for time, stamina or fees. Zero is allowed. Costs add across sequential actions. Identical exchanges share a price. Model a resource that recipes can replenish as an inventory kind.

- `planWithin` minimizes actions under an inclusive cost budget. The last argument limits the number of actions searched. Under the given budget, `.unreachable` rules out every length and `.cutoff` rules out lengths through the limit (`planWithin_spec`).
- `leastCost` minimizes cost through the action limit. Equal costs can yield different lengths. `none` excludes all routes within the limit (`leastCost_spec`).
- `leastCost_global` extends the cost guarantee to every length when the returned cost is at most `(limit + 1) * minimum` and each recipe costs at least `minimum`. Here, every route with three or more actions costs at least six ticks, so four is the global minimum.

## Check for unlimited production
%%%
tag := "economy-check-for-unlimited-production"
%%%

`Exchange.audit` assumes every recipe remains available whenever its costs are affordable. Model one-use rights and limited stock as additional resources. Include the initial inventory in the search budget. The search skips inventories covered by an earlier one with at least as much of every relevant kind.

- `.growth kind setup cycle` gives a funded sequence. `grows_sound` gives the quantities after any number of repetitions. `audit_unbounded` proves that the chosen kind can exceed any proposed cap.
- `.bounded upper` gives per-kind bounds for all sequences. `audit_bounded` also covers kinds absent from every recipe.
- `.stateLimit` means the search needed another inventory. `.invalidCertificate` means the independent check failed. Both leave the result undecided.

See the example in {ref "economy-check-crafting-and-exchanges-across-several-resources"}[Check crafting and exchanges across several resources].

# Sum production and consumption over many cycles
%%%
tag := "economy-sum-production-and-consumption-over-many-cycles"
%%%

A workshop spends two units on setup. Each cycle spends another two units and produces seven. After one million cycles its net change is 4,999,998 units.

Import `Gamelib.Verification.Orbit.Totals`.

```lean
namespace EconomyExamples.SumProductionAndConsumptionOverManyCycles
open Gamelib

def workshop (phase : Nat) : Except Unit Nat :=
  .ok (if phase == 2 then 1 else phase+1)

def run := Orbit.prepare workshop 0 3
def balance := run.totals (fun phase => if phase == 2 then 7 else -2)

#guard balance.get? 0 == some 0
#guard balance.get? 2 == some (-4)
#guard balance.get? (1 + 2*1000000) == some 4999998
end EconomyExamples.SumProductionAndConsumptionOverManyCycles
```

`Table.totals` evaluates a signed integer change on the source state of each successful step. Reuse the same table for other measures, such as energy consumption or the number of production ticks. Each measure stores one array of cumulative sums. Later queries combine the change across whole cycles with the sum through the remaining partial cycle.

A stopped run retains its final total. A cutoff yields `none` beyond the limit. `Orbit.totals_spec` proves agreement with stepwise addition. The measure observes the run. If a shortage changes what the workshop can do, include inventory in the transition state.

## Size a reserve for repeated production
%%%
tag := "economy-size-a-reserve-for-repeated-production"
%%%

A workshop spends two units on setup and another two before the first delivery. Even if each later cycle earns a profit, the opening stock must cover both expenses.

Import `Gamelib.Verification.Orbit.Reserve`.

```lean
namespace EconomyExamples.SizeAReserveForRepeatedProduction
open Gamelib

def workshop (phase : Nat) : Except Unit Nat :=
  .ok (if phase == 2 then 1 else phase+1)

def stock (delivery : Int) (limit : Nat) :=
  let run := Orbit.prepare workshop 0 limit
  (run.totals (fun phase => if phase == 2 then delivery else -2)).reserve

#guard stock 7 3 == .sufficient 4
#guard stock 2 3 == .sufficient 4
#guard stock 1 3 == .draining 1 2
#guard stock 7 1 == .cutoff 2

def reserve := stock 7 3
#guard [3,4,5].map reserve.canFund? == [some false,some true,some true]
#guard (stock 7 1).canFund? 1 == some false
#guard (stock 7 1).canFund? 2 == none
#guard (stock 1 3).canFund? (10^30) == some false
end EconomyExamples.SizeAReserveForRepeatedProduction
```

`Orbit.reserve_spec` proves what each result guarantees for nonnegative integer opening stock.

- `.sufficient amount` gives the minimum that keeps every balance nonnegative. This covers stopped runs and cycles with zero or positive net change.
- `.draining loss period` reports the units lost per period and the number of transitions in that period. Every finite stock eventually falls short, even after a profitable setup.
- `.cutoff amount` gives the minimum through the observed transitions only. Later costs can increase it.

Reuse the reserve to check several opening stocks without scanning the balances again. `canFund?` returns `some true` when the stock covers every tick and `some false` when a deficit is certain. After one tick the workshop has spent two units. Starting with one unit already fails. Starting with two leaves zero, so the scan ends before it can decide whether the stock lasts. That case returns `none`.

Each transition applies one signed change. If a recipe spends inputs before crediting outputs and both balances matter, model the debit and credit as separate transitions.

## Find the first inventory shortage
%%%
tag := "economy-find-the-first-inventory-shortage"
%%%

The workshop spends two units and recovers one each cycle. With four units on hand, the third debit leaves zero. The fourth debit at tick 7 is the first one that cannot be covered.

Import `Gamelib.Verification.Orbit.Shortage`.

```lean
namespace EconomyExamples.FindTheFirstInventoryShortage
open Gamelib

def workshop (phase : Bool) : Except Unit Bool := .ok (!phase)
def ledger (limit : Nat) :=
  (Orbit.prepare workshop false limit).totals (fun credit => if credit then 1 else -2)

#guard (ledger 2).firstShortage 4 == .atTick 7
#guard (ledger 2).firstShortage (10^30) == .atTick (2*10^30-1)
#guard (ledger 1).firstShortage 4 == .cutoff
#guard (ledger 1).firstShortage 1 == .atTick 1
end EconomyExamples.FindTheFirstInventoryShortage
```

Tick zero holds the opening stock. A balance of zero is valid. `firstShortage` checks the recorded balances and, for a losing cycle, calculates when each phase first falls below zero. Its work scales with the recorded states and integer sizes. It skips complete cycles even when the shortage is far in the future.

`Orbit.firstShortage_spec` proves that `.atTick n` identifies the first negative balance. `.safe` covers all ticks. `.cutoff` guarantees enough stock through the scan limit only. These results assume the planned sequence of changes continues until the first shortage. Import `Gamelib.Verification.Orbit` for `Orbit.canFund_eq_firstShortage`, which proves that checking the reserve gives the same decision as finding the first shortage.
