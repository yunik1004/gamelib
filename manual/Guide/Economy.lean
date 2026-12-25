import VersoManual
import Gamelib.Time.Wave
import Gamelib.Core.Frontier
import Gamelib.Core.Budget
import Gamelib.Core.Rounding
import Gamelib.Simulation.DeckRun
import Gamelib.Simulation.Exchange.Batch
import Gamelib.Simulation.Perk
import Gamelib.Simulation.SlotBag
import Gamelib.Simulation.SlotCraft.Preview
import Gamelib.Simulation.StackBag
import Gamelib.Simulation.StockAttempt
import Gamelib.Verification.Balance
import Gamelib.Verification.Balance.Audit
import Gamelib.Verification.Balance.Career
import Gamelib.Verification.Balance.Lab
import Gamelib.Verification.Balance.Stages
import Gamelib.Verification.Economy
import Gamelib.Verification.Ledger
import Gamelib.Verification.Orbit
import Gamelib.Verification.Production
import Gamelib.Verification.RecipeCost
import Gamelib.Simulation.StackBag.Batch

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Economy and production" =>
%%%
tag := "economy"
%%%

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
#guard (book.auditIndexed []).diagnose rewards [(),()] == some (.count "token" 1 2)
#guard Exchange.firstMissingItem? ["gem","coin","gem"] ["gem"] == some ("gem",1)
#guard Exchange.firstMissingItem? ["gem","gem"] ["coin","gem","gem"] == none
#guard Exchange.discrepancyIndexed? ["gem","gem","coin"] ["coin","coin"] [] ==
  some (.count "gem" 2 0)
#guard Exchange.discrepancyIndexed? ["coin","gem","gem"] ["coin","coin"] [] ==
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

For many distinct items, use `book.auditIndexed opening` or `Exchange.discrepancyIndexed?`. Both require `Hashable` on item kinds. The last two checks have the same counts. Moving the coin to the front changes which error appears first. `Exchange.discrepancyIndexed_eq` and `Ledger.auditIndexed_eq` prove that both implementations agree for every input.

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

## Test the balance of a whole game
%%%
tag := "economy-balance-lab"
%%%

Write the rules once as a function. Put all numbers in a structure. Then the design, the checks and the search use the same rules.

Import `Gamelib.Verification.Balance.Lab`.

```lean
namespace EconomyExamples.BalanceLab
open Gamelib Lab

structure Table where
  foe : Nat
  sword : Nat
  bow : Nat

/-- The player hits in 70 of 100 cases and has five turns. -/
def play (t : Table) (damage : Nat) (dice : Dice) : Bool := Id.run do
  let mut d := dice
  let mut left := t.foe
  for _ in [0:5] do
    let (hit,next) := d.chance 70
    d := next
    if hit then left := left - damage
  return left = 0

def table : Table := ⟨12,4,3⟩
def rate (t : Table) (damage : Nat) : Rat := (trial 500 (play t damage)).rate
def target : Band := ⟨75/100,90/100⟩

#guard target.judge (trial 500 (play table table.sword)).won 500 == .inside
#guard target.judge (trial 500 (play table table.bow)).won 500 == .below
-- Nobody needs the bow.
#guard dead [table.sword,table.bow] [()] (fun damage _ => rate table damage) == [(3,4)]

def foe : Knob Table := ⟨"foe",fun t => t.foe,fun t v => {t with foe := v.toNat},6,20⟩
#guard stress [foe] table (fun t => 0 < rate t t.sword) == []
#guard brittle [foe] table (fun t => rate t t.sword) (1/10) == ["foe"]
-- The player should feel changes of the foe, and of nothing else.
#guard misplaced [foe] table (fun t => rate t t.sword) (1/10) ["foe"] == ([],[])

/-- A stone sharpens the sword for all turns that are left. -/
def worth (stone turnsLeft : Nat) : Rat := stone*turnsLeft
#guard mistimed [1,2] [5,1] worth ⟨2,10⟩ == [(1,1)]
def good := rivals [[1,2],[2,3],[1,4]] (fun set => (set.sum : Rat)) 2
#guard good.length == 3 && shared good == []

/-- The saved result of the last review. -/
def marks : List Mark := [⟨"sword",rate table table.sword,1/50⟩]
#guard moved marks [("sword",rate table 4)] == []
#guard (moved marks [("sword",rate {table with foe := 13} 4)]).length == 1
end EconomyExamples.BalanceLab
```

1. State a target such as “a new player wins between 10 and 30 percent”. Use {name Gamelib.Lab.Band.judge}`Band.judge` to compare it with a sample. The answer `unsure` asks for more runs or a wider target.
2. Write several plans for the player. Include a plan that chooses by chance.
3. Use `dead` and `dominant` to find choices without a purpose. Use {name Gamelib.Lab.combos}`combos` to find sets that are worth much more than their parts.
   Use {name Gamelib.Lab.mistimed}`mistimed` to find items that help at one offer and not at another.
   Use {name Gamelib.Lab.rivals}`rivals` to list the sets that are nearly as good as the best one, and
   {name Gamelib.Lab.shared}`shared` to find an item that all of them need.
4. Use `stress` to try the ends of all ranges and `brittle` to find numbers that need care. Name the numbers that the player should feel, and
   use {name Gamelib.Lab.misplaced}`misplaced` to compare them with the result.
5. Use {name Gamelib.Lab.tune}`tune` to search for values. If each search stops at the same miss, change a rule instead of a number. Test the result with seeds that the search did not use.
6. Save the results as `Mark`s. After each change of a character, an item or a number, `moved` lists the results that changed. `Trial.flips` lists the runs that a change turned into a loss or a win.

Use {name Gamelib.Lab.trap}`trap` to find a plan that is worse than chance for a single hero. Use {name Gamelib.Lab.agree}`agree` and `drift` to compare predictions with records of real players. [A comparison with eight real fights](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Balance/OpeningFights.lean) found most of the order and missed the exact values.

The simulation shows what your plans do. It does not show what people do or whether they enjoy it. [Lantern Descent](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Balance/LanternDescent.lean) applies all steps to a run through eight floors.

## Review matchups, picks, growth and luck
%%%
tag := "economy-balance-audit"
%%%

A win rate hides many problems. Ask for each of them. All limits below are choices for this example.

Import `Gamelib.Verification.Balance.Audit`.

```lean
namespace EconomyExamples.Audit
open Gamelib Lab

/-- Percent of won games for the row against the column. -/
def table : List (List Nat) := [[50,55,40],[45,50,58],[60,42,50]]
def rate (a b : Nat) : Rat := ((table.getD a []).getD b 0 : Nat)/100
#guard inconsistent [0,1,2] rate == []
#guard lopsided [0,1,2] rate ⟨45/100,55/100⟩ == [(0,2),(1,2),(2,0),(2,1)]
-- Each character has somebody who beats it.
#guard uncountered [0,1,2] rate (1/2) == []

/-- Won and played games of each build. -/
def builds : List Build := [⟨"axe",600,1200⟩,⟨"bow",50,200⟩,⟨"bell",70,100⟩]
def taste : Taste := { most := 7/10, rare := 1/10, rate := ⟨3/10,6/10⟩ }
#guard taste.check builds == [("axe",.crowded),("bow",.loved),("bell",.hidden)]

/-- The damage after each hour. The player gets nothing useful between the hours one and four. -/
def power : List Rat := [100,110,111,112,113,130]
#guard flats power (110/100) 3 == [(1,4)] && leaps power 2 == []

/-- Hours until the best armor. -/
def armor : List (String × Option Nat) := [("short sessions",some 30),("long sessions",some 5)]
#guard pace armor 4 40 5 == [.grind 30 5]

def streams : List Cashflow := [⟨"quests",.source,500⟩,⟨"shop",.sink,300⟩,⟨"market",.trade,900⟩]
#guard net streams == 200
end EconomyExamples.Audit
```

Use {name Gamelib.Lab.luck}`luck` on the results of many runs. It gives an unlucky, a usual and a lucky result. {name Gamelib.Lab.Taste.check}`Taste.check` needs the
picks of real players. {name Gamelib.Lab.net_trade}`net_trade` proves that trade between players does not remove money.

## Test a run with a deck of cards
%%%
tag := "economy-deck-run"
%%%

A run with a deck of cards joins a map, fights, rewards and shops. Write the cards, the enemies and the rules for the map as tables. The library plays them.

Import `Gamelib.Simulation.DeckRun`, `Gamelib.Verification.Balance.Stages`.

```lean
namespace EconomyExamples.DeckRun
open Gamelib Lab CardFight
open Gamelib.DeckRun (Room)

/-- Enemies announce the next move, so the player can choose between damage and block. -/
def rules : Rules := {
  cards := #[
    {name := "Cut",cost := 1,effects := [.hit 6]},
    {name := "Wall",cost := 1,effects := [.block 5]},
    {name := "Axe",cost := 2,effects := [.hit 15]},
    {name := "Lens",cost := 0,effects := [.draw 1]}]
  kinds := #[
    {name := "Rat",low := 14,high := 18,moves := #[
      {damage := 6,next := [1]},{block := 5,mine := {power := 1},next := [0]}]},
    {name := "King",low := 70,high := 70,moves := #[
      {damage := 13,next := [1]},{damage := 5,hits := 3,next := [0]}]}]}
#guard rules.issues == []

/-- Rules for a map. No route has two rests in a row. -/
def tower : Climb.Spec Room := {
  floors := 7,width := 3,paths := 3,top := .boss,base := .fight
  rooms := [(.fight,4),(.elite,2),(.rest,2)],fixed := [(0,.fight),(5,.rest)],apart := [.rest]}
def maps : List (Climb Room) := (List.range 30).map fun k => (tower.draw (.ofSeed k)).1
#guard maps.all fun m => m.issues == []
-- `often` bounds all routes of a map, not a sample of routes.
#guard maps.all fun m => (m.often (· == .rest)).any (1 ≤ ·.1)

def run : DeckRun := {
  rules,map := tower,health := 40
  deck := List.replicate 5 0 ++ List.replicate 4 1
  fights := [(0,[[0]]),(3,[[0,0]])],elites := [(0,[[0,0]])],bosses := [[1]]}
def player : DeckRun.Player := {cards := [(2,60),(1,30)],taste := [(.rest,10),(.elite,-10)]}
def results : List DeckRun.Result := many 200 (run.run player fun _ => true)
#guard results.all fun r => !r.stalled
-- The boss is a wall in this draft. It ends more than half of the runs that reach it.
#guard spikes (hazard 7 (results.map (·.fell))) (1/2) == [6]

-- The lens pays for itself, so enough copies make a turn without an end.
#guard rules.loops == [[(3,1)]]
#guard (TurnPlay.bound? ⟨3,5⟩ (rules.turnPlays [] run.deck)).map (·.2) == some 3
end EconomyExamples.DeckRun
```

1. Check the tables with {name Gamelib.DeckRun.issues}`DeckRun.issues` first.
2. Bound the rooms of all routes with {name Gamelib.Climb.often}`Climb.often`. Use {name Gamelib.Climb.Spec.drawWith}`Spec.drawWith` to take only maps with fair routes.
   Compare players with different tastes on the same maps. Use `dominant` to find a way that is always best.
3. Give one more copy of a card to several decks and measure the change. Use {name Gamelib.Lab.idle}`idle` to find a card that no deck wants and
   {name Gamelib.Lab.staples}`staples` to find a card that all decks want.
4. Use {name Gamelib.CardFight.Rules.loops}`Rules.loops` to find cards that feed themselves. If the list is empty, {name Gamelib.TurnPlay.bound?}`TurnPlay.bound?` searches for a limit.
   {name Gamelib.TurnPlay.most_sound}`TurnPlay.most_sound` proves the limit for every order and every shuffle.
5. Use {name Gamelib.Lab.spikes}`spikes` for a floor that ends too many runs and {name Gamelib.Lab.within}`within` for the length of the fights.

The computer player searches one turn and rates cards with your list. It guesses the worth of a draw and of a lasting effect, so a card can be better than its result. [Hollow Bell](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Balance/HollowBell.lean) applies all steps to a run through fifteen floors.

## Test growth over many runs
%%%
tag := "economy-careers"
%%%

In some games a lost run buys permanent upgrades for the next one. Test the upgrades of a run and the growth between the runs.

Import `Gamelib.Simulation.Perk`, `Gamelib.Verification.Balance.Career`.

```lean
namespace EconomyExamples.Careers
open Gamelib Lab

/-- Upgrades of one run. They change the damage. A build has one hook. -/
def pool : List (Perk String String String Nat) := [
  { key := "salt hook", family := "salt", slot := some "hook", apply := fun tier n => n + 2 + tier },
  { key := "fire hook", family := "fire", slot := some "hook", apply := fun tier n => n + 3 + tier },
  { key := "ember", family := "fire", needs := [["fire hook"]], apply := fun _ n => 2*n }]
#guard Perk.issues pool == []
#guard Perk.legal pool [] ["fire hook","ember"] && !Perk.legal pool [] ["salt hook","ember"]
#guard Perk.build pool [("fire hook",1),("ember",0)] 4 == 16
-- The hooks share a slot, so nobody can meet both needs.
def steam : Perk String String String Nat :=
  { key := "steam", family := "both", needs := [["salt hook"],["fire hook"]], apply := fun _ n => n + 9 }
#guard Perk.issues (steam :: pool) == [.unreachable "steam"]

/-- Permanent upgrades. The second item needs the first one. -/
def shop : Career.Shop := { items := [⟨"health",[10,20,30],[]⟩,⟨"lamp",[25],[(0,1)]⟩] }
#guard shop.stuck == []

/-- Six rooms. Each level helps in each room. A room gives four coins. -/
def run (levels : List Nat) (_past : List Nat) (dice : Dice) : Nat × Nat := Id.run do
  let mut d := dice
  for room in [0:6] do
    let (hit,next) := d.chance (50 + 10*levels.sum)
    d := next
    if !hit then return (room,4*room)
  return (6,24)
def careers (runs : Nat) (shop : Career.Shop) : List (List (Career.Entry Nat)) :=
  sweep 200 fun seed => Career.play shop shop.cheapest run runs (.ofSeed seed)
def players := careers 30 shop

-- Few players win in the first run, and most of them win within 30 runs.
#guard Career.wonBy players (· == 6) 1 < 1/10 && 9/10 < Career.wonBy players (· == 6) 30
def progress (l : List (List (Career.Entry Nat))) : List Rat :=
  Career.blocks 5 (Career.curve l fun rooms => rooms)
#guard Career.walls (progress players) 3 (1/10) == []
-- With prices ten times as high, the players get no better.
def dear : Career.Shop := { items := [⟨"health",[100,200,300],[]⟩] }
#guard Career.walls (progress (careers 30 dear)) 3 (1/10) != []
end EconomyExamples.Careers
```

1. Clear the list of {name Gamelib.Perk.issues}`Perk.issues`. Each upgrade then has a legal order that leads to it.
2. Write a run as a function of the owned levels, the earlier results and the dice. Return the result and the income.
3. Use {name Gamelib.Career.wonBy}`Career.wonBy` to compare the wins by run number with your target.
4. Use {name Gamelib.Career.walls}`Career.walls` to find stretches without progress. Use
   {name Gamelib.Career.drought}`Career.drought` to find long times without a purchase.
5. Test a player who never learns as well as one who does. The earlier results let your function change the skill or the difficulty.

{name Gamelib.Lab.sweep}`Lab.sweep` shares the seeds between tasks. The rates hold for your rules and your plans, not for real players. [Bell Diver](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Maps/BellDiver.lean) applies the steps to an action game with eight rooms and 28 upgrades.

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

Import `Gamelib.Simulation.StockAttempt`.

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

Import `Gamelib.Simulation.StockAttempt`.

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

Import `Gamelib.Simulation.StockAttempt`.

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
  deriving DecidableEq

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

Import `Gamelib.Simulation.Exchange.Batch`.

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

#guard (build.settleIndexed opening).any fun s =>
  s "board" == 0 && s "saw" == 1 && s "crate" == 1

def failure (steps : List (Exchange String)) : Option Nat :=
  match Exchange.runIndexed opening steps with
  | .error i => some i
  | .ok _ => none

#guard failure [build,build] == some 1
#guard failure [build,dismantle,build] == none
#guard failure [build,dismantle,build,build] == some 3

example (steps : List (Exchange String)) :
    Exchange.runIndexed opening steps = Exchange.runChecked opening steps :=
  Exchange.runIndexed_eq opening steps
end EconomyExamples.IndexedSettlement
```

Use `settleIndexed` for one exchange or `runIndexed` to share a hash map across steps. Each debit reads the current balance, including any earlier debits for the same kind. Outputs arrive only after all costs have been paid. A stored zero overrides the opening quantity.

The indexed functions require `DecidableEq` and `Hashable`. They work well for many distinct kinds with well-distributed hashes. For a single kind repeated many times in one exchange, `settleCached` can be faster. Hash collisions can slow lookups. `settleIndexed_eq` and `runIndexed_eq` prove agreement with ordinary settlement even when keys collide.

The failure index starts at zero. When splitting a run into two batches, add the first batch's length to a failure index from the second. `runIndexed_append` and `runChecked_append` prove this rule for both methods.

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

Import `Gamelib.Core.Frontier`.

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

Import `Gamelib.Verification.RecipeCost`.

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

# Take part of a pickup
%%%
tag := "economy-partial-pickup"
%%%

The player has one jar and three berries in two slots. Each berry stack holds five. The two berry rows share a slot, so the player can take two more berries and leave five on the ground.

Import `Gamelib.Simulation.StackBag.Batch`.

```lean
namespace EconomyExamples.Pickup
open Gamelib

inductive Item where
  | berry | jar | stone
  deriving DecidableEq, Hashable

open Item

def bag : StackBag Item := ⟨2, fun
  | berry => 5
  | jar => 1
  | stone => 0⟩

def items := [(berry,2),(jar,1),(berry,1)]

def collect (kind : Item) (offer : Nat) := do
  let part ← (bag.pickup items kind offer).toOption
  return (part.accepted,part.leftover)

#guard (bag.roomFor items berry).toOption == some 2
#guard collect berry 7 == some (2,5)
#guard collect berry 2 == some (2,0)
#guard collect stone 1 == some (0,1)
#guard (bag.roomFor ((stone,1)::items) berry).toOption == none

#guard (bag.applyPickup items berry 7).toOption == some ([(berry,5),(jar,1)],⟨2,5⟩)
#guard (bag.applyPickup items stone 1).toOption == some ([(berry,3),(jar,1)],⟨0,1⟩)
#guard (bag.applyPickup ((stone,1)::items) berry 0).toOption.isNone
#guard (bag.applyPickup [(jar,1)] berry 2).toOption == some ([(jar,1),(berry,2)],⟨2,0⟩)
#guard (bag.applyPickup [(berry,0),(jar,1)] berry 2).toOption == some ([(berry,2),(jar,1)],⟨2,0⟩)

#guard (bag.roomForIndexed items berry).toOption == some 2
#guard (bag.pickupIndexed items berry 7).toOption == some ⟨2,5⟩
example (offer : Nat) : bag.applyPickupIndexed items berry offer = bag.applyPickup items berry offer :=
  bag.applyPickupIndexed_eq items berry offer

def offers := [(berry,7),(jar,1),(berry,2)]
#guard (bag.applyPickupsIndexed items offers).toOption ==
  some ([(berry,5),(jar,1)],[⟨2,5⟩,⟨0,1⟩,⟨0,2⟩])

example (xs : List (Item × Nat)) : bag.applyPickupsIndexed items xs = bag.applyPickups items xs :=
  bag.applyPickupsIndexed_eq items xs
end EconomyExamples.Pickup
```

Use `pickup` to preview the accepted and leftover counts. Use {name Gamelib.StackBag.applyPickup}`applyPickup` to get the packed inventory and the same report together. Even when the bag accepts zero units, the result merges repeated kinds and drops zero totals.

For hashable kinds, use {name Gamelib.StackBag.roomForIndexed}`roomForIndexed`,
{name Gamelib.StackBag.pickupIndexed}`pickupIndexed` or
{name Gamelib.StackBag.applyPickupIndexed}`applyPickupIndexed` to group rows by key.
{name Gamelib.StackBag.applyPickupIndexed_eq}`applyPickupIndexed_eq` covers every offer,
including an empty offer on an invalid bag.

The first occurrence of each kind determines its position. A new kind goes last. In the final check the empty berry row puts berries before the jar once the player picks up two berries.

Offering a stone leaves it on the ground because the bag excludes stones. A stone already in the bag makes the opening inventory invalid. Both operations then return the original inventory fault, even for a zero offer. Keep the `Except` result to display the cause. The example uses `toOption` to convert errors to `none`.

For several offers, {name Gamelib.StackBag.applyPickups}`applyPickups` feeds each
result into the next pickup. The first offer fills the berry stack. Neither
the jar nor the last two berries fit, so their reports show zero accepted.
{name Gamelib.StackBag.applyPickups_conserves}`applyPickups_conserves` proves
that accepted and leftover counts sum to the corresponding offer.
{name Gamelib.StackBag.applyPickups_append}`applyPickups_append` lets you
split the list and concatenate the reports.

{name Gamelib.StackBag.applyPickupsIndexed}`applyPickupsIndexed` keeps a running
slot count and a balance map. {name Gamelib.StackBag.applyPickupsIndexed_eq}`applyPickupsIndexed_eq`
proves that the final rows, reports and errors agree. An empty batch returns
the opening rows unchanged without validating them.

# Check stack limits after crafting
%%%
tag := "economy-check-stack-limits-after-crafting"
%%%

A bag has two slots. Each slot holds four fruits or one jar of jam. Cooking costs three fruits and produces one jar. With three fruits and a jar, cooking frees the fruit slot for the new jar. With four fruits and a jar, the remaining fruit needs a third slot.

Import `Gamelib.Simulation.StackBag`.

```lean
namespace EconomyExamples.CheckStackLimitsAfterCrafting
open Gamelib

inductive Item where
  | fruit | jam | key
  deriving DecidableEq, Hashable

open Item

def bag : StackBag Item := ⟨2, fun
  | fruit => 4
  | jam => 1
  | key => 0⟩

def cook : Exchange Item := ⟨[(fruit,3)],[(jam,1)]⟩

private def checkResult1 : Bool :=
  bag.occupancy [(fruit,2),(jam,1),(fruit,2)] matches .ok 2
#guard checkResult1
private def checkResult2 : Bool :=
  bag.settle [(fruit,3),(jam,1)] cook matches .ok [(jam,2)]
#guard checkResult2
private def checkResult3 : Bool :=
  bag.settle [(fruit,4),(jam,1)] cook matches .error (.full 3 2)
#guard checkResult3
private def checkResult4 : Bool :=
  bag.settle [(fruit,2)] cook matches .error .unfunded
#guard checkResult4
private def checkResult5 : Bool :=
  bag.settle [] ⟨[],[(key,1)]⟩ matches .error (.excluded .key)
#guard checkResult5

def craft (items : List (Item × Nat)) :=
  (bag.settle items cook).toOption.getD items

#guard craft [(fruit,4),(jam,1)] == [(fruit,4),(jam,1)]

def saved := [(jam,0),(fruit,3),(jam,1),(fruit,1)]
#guard StackBag.packIndexed saved == [(jam,1),(fruit,4)]
#guard (bag.occupancyIndexed saved).toOption == some 2
example (xs : List (Item × Nat)) : bag.settleIndexed xs cook = bag.settle xs cook :=
  bag.settleIndexed_eq xs cook
end EconomyExamples.CheckStackLimitsAfterCrafting
```

In `saved`, the empty jam row puts jam first when another row adds a jar.
{name Gamelib.StackBag.packIndexed}`packIndexed` groups the quantities by kind
and preserves that order. Use {name Gamelib.StackBag.occupancyIndexed}`occupancyIndexed`
for the slot count and {name Gamelib.StackBag.settleIndexed}`settleIndexed` for the recipe.
{name Gamelib.StackBag.settleIndexed_eq}`settleIndexed_eq` guarantees identical rows and errors.

Use `occupancy` to check a saved bag. It merges duplicate rows and ignores zero counts. A zero stack limit excludes that kind. The check reports the first excluded kind before checking the total slot count. `.full required available` gives both counts.

Use `settle` to check a recipe. It checks affordability before crediting outputs, then checks the resulting bag. This lets players spend down an overfull bag. On success you get one total per remaining kind in first appearance order across the input and outputs. Two jars take two slots even though they share one row. On failure, `craft` keeps the original rows.

`StackBag.occupancy_iff` proves that the check succeeds exactly when you can allocate enough slots to every kind after merging. `StackBag.settle_counts` and `StackBag.settle_fits` prove that a successful recipe preserves the counts from `Exchange.settle` and fits the bag. This model allows free rearrangement. It does not track fixed slot positions.

# Move items between fixed slots
%%%
tag := "economy-move-items-between-fixed-slots"
%%%

A quick slot holds one snack. Each pocket holds up to four items of one kind. Moving two snacks to the quick slot fails even with an empty pocket. A swap fails if either item would land in a forbidden slot.

Import `Gamelib.Simulation.SlotBag`.

```lean
namespace EconomyExamples.MoveItemsBetweenFixedSlots
open Gamelib

inductive Slot where
  | quick | left | right
  deriving DecidableEq

inductive Item where
  | snack | gem
  deriving DecidableEq

open Slot Item

def bag : SlotBag Slot Item where
  slots := [quick,left,right]
  limit
    | quick, snack => 1
    | quick, gem => 0
    | _, _ => 4

def start : SlotBag.State Slot Item
  | left => some (snack,3)
  | _ => none

#guard bag.valid start
private def checkResult1 : Bool :=
  bag.applyEdit start ⟨left,quick,.move 2⟩ matches .error (.invalid .quick)
#guard checkResult1

def actions : List (SlotBag.Action Slot) :=
  [⟨left,quick,.move 1⟩, ⟨left,right,.swap⟩, ⟨quick,right,.move 1⟩]

#guard ((bag.system start).runFrom start actions).any fun out =>
  out.state quick == none && out.state left == none &&
  out.state right == some (snack,3) && out.signals == actions

def loaded : SlotBag.State Slot Item
  | quick => some (snack,1)
  | right => some (gem,2)
  | _ => none

private def checkResult2 : Bool :=
  bag.applyEdit loaded ⟨quick,right,.swap⟩ matches .error (.invalid .quick)
#guard checkResult2
end EconomyExamples.MoveItemsBetweenFixedSlots
```

Use `valid` when loading a save. It checks the listed slots and rejects occupied cells with zero units. A move transfers the exact positive quantity into an empty slot or a matching stack. A swap exchanges entire cells, including empty ones. Both operations require two distinct listed slots and check the resulting source before the destination. They leave every other slot alone. A rejected edit returns a fault without a replacement state.

`bag.items` lists occupied cells in slot order and counts repeated slot IDs once. Use `Exchange.amount` on those rows to compare totals. `SlotBag.replay` proves that every successful replay from a valid state preserves validity and the total of each kind, and emits the accepted actions in order. Replay stops at the first rejection. Use `applyEdit` to inspect the fault.

# Fit a recipe into restricted slots
%%%
tag := "economy-fit-a-recipe-into-restricted-slots"
%%%

A satchel holds two berries or two jars. A cooler holds only berries. A recipe uses two of four berries to make a jar. Keeping the remaining berries in the satchel would leave no place for the jar.

Import `Gamelib.Simulation.SlotCraft.Basic`.

```lean
namespace EconomyExamples.FitARecipeIntoRestrictedSlots
open Gamelib

inductive Pocket where
  | satchel | cooler
  deriving DecidableEq

inductive Food where
  | berry | jar
  deriving DecidableEq

open Pocket Food

def bag : SlotBag Pocket Food where
  slots := [satchel,cooler]
  limit
    | cooler, jar => 0
    | _, _ => 2

def start : SlotBag.State Pocket Food := fun _ => some (berry,2)
def cook : Exchange Food := ⟨[(berry,2)],[(jar,1)]⟩

#guard (bag.craft start cook).any fun t =>
  t satchel == some (jar,1) && t cooler == some (berry,2)

-- Spending one berry leaves three berries, which still need both pockets.
def smallBatch : Exchange Food := ⟨[(berry,1)],[(jar,1)]⟩
#guard (bag.craft start smallBatch).isNone
#guard ((bag.craft start smallBatch).getD start) cooler == some (berry,2)
end EconomyExamples.FitARecipeIntoRestrictedSlots
```

Use `SlotBag.craft` when a recipe can rearrange the whole inventory. It charges costs before adding outputs. It returns `none` if the player cannot pay or no legal layout fits. Use `getD start` to keep the original layout on failure. Check `bag.valid start` separately if the opening layout must also satisfy the limits. Only listed slots participate. The returned state clears unlisted slots.

The search visits slots in declaration order, counting each ID once. It tries surviving kinds in their first opening positions, then new kinds in output order, then an empty slot. Each occupied slot takes as many remaining units of its kind as it can hold. The search backtracks if later slots cannot hold the rest. Even a recipe with no costs or outputs can move items. Use {ref "economy-move-items-between-fixed-slots"}[explicit moves] when positions must stay under player control.

After the first choice fails, the search checks whether several kinds compete for too little space. For example, if five kinds can use only ten slots of four units each, they cannot share those slots when they need 45 units in total. The search checks all remaining kinds together and the group of kinds each remaining slot excludes. For each group, it counts only the largest applicable limit per slot. Passing this check alone does not guarantee a layout.

`SlotBag.craft_sound` proves that the returned layout meets the limits and matches `Exchange.settle` for every kind. `SlotBag.craft_iff` proves that a successful layout exists exactly when the search succeeds. Search time can grow exponentially with slot count. The search branches over kinds and empty slots, so large stack limits do not require trying each quantity.

## Protect equipment and reserved space
%%%
tag := "economy-protect-equipment-and-reserved-space"
%%%

Use `craftWithin` to choose the slots a recipe can spend from and refill. The player has three berries, but the quick slot reserves one. The pocket can pay for a two-berry recipe. The three-berry recipe fails even if it would return a berry to the quick slot.

Import `Gamelib.Simulation.SlotCraft.Restricted`.

```lean
namespace EconomyExamples.ProtectEquipmentAndReservedSpace
open Gamelib

inductive Slot where
  | quick | pocket | reserved
  deriving DecidableEq

open Slot

def bag : SlotBag Slot String := ⟨[quick,pocket,reserved], fun _ _ => 2⟩
def start : SlotBag.State Slot String
  | quick => some ("berry",1)
  | pocket => some ("berry",2)
  | reserved => none

def usable (i : Slot) := i == pocket
def jam : Exchange String := ⟨[("berry",2)],[("jar",1)]⟩

#guard (bag.craftWithin usable start jam).any fun t =>
  t quick == start quick && t pocket == some ("jar",1) && t reserved == none

#guard (bag.craftWithin usable start
  ⟨[("berry",3)],[("berry",1),("jar",1)]⟩).isNone

-- One berry would remain in the pocket. The empty reserved slot stays empty.
#guard (bag.craftWithin usable start ⟨[("berry",1)],[("jar",1)]⟩).isNone
end EconomyExamples.ProtectEquipmentAndReservedSpace
```

A slot participates only if it appears in `bag.slots` and the predicate returns `true`. The operation preserves every other cell, including unlisted cells. It rejects a locked slot that violates its limit. Use `(bag.restrict usable).items start` to show the player which ingredients are available.

`SlotBag.craftWithin_iff` proves that the search succeeds exactly when a valid layout preserves protected cells and settles the exchange using only participating slots. `SlotBag.craftWithin_settle` proves that the same exchange accounts for the change in the entire listed inventory.

## Explain a failed recipe
%%%
tag := "economy-explain-a-failed-recipe"
%%%

Use `SlotBag.preview` to show the missing ingredients or tell the player that the result needs a different layout. On success, use the returned state to display the proposed arrangement. Keep the original state until the player confirms.

Import `Gamelib.Simulation.SlotCraft.Preview`.

```lean
namespace EconomyExamples.ExplainAFailedRecipe
open Gamelib

def bag : SlotBag Nat String := ⟨[0,1], fun _ _ => 4⟩
def usable (i : Nat) := i == 1
def stock : SlotBag.State Nat String := fun _ => some ("berry",2)

def pie : Exchange String :=
  ⟨[("berry",2),("flour",1),("berry",2)],[("pie",1)]⟩

-- Slot zero is locked. Only two of the four berries are available.
private def checkResult1 : Bool :=
  bag.preview usable stock pie matches
    .error (.missing [("berry",2),("flour",1)])
#guard checkResult1

-- The remaining berry and the jar need separate slots.
private def checkResult2 : Bool :=
  bag.preview usable stock ⟨[("berry",1)],[("jar",1)]⟩ matches
    .error .noLayout
#guard checkResult2

private def checkResult3 : Bool :=
  bag.preview usable (fun _ => some ("berry",5)) pie matches
    .error (.invalidLocked 0)
#guard checkResult3

#guard (bag.preview usable stock ⟨[("berry",2)],[("jar",1)]⟩).toOption.any
  fun t => t 1 == some ("jar",1) && t 0 == stock 0
end EconomyExamples.ExplainAFailedRecipe
```

The first applicable result wins.

:::table +header
*
  * Result
  * Meaning
*
  * `.invalidLocked slot`
  * The first invalid locked slot in declaration order contains zero units or exceeds its limit.
*
  * `.missing rows`
  * The selected slots cannot pay the costs. Each row gives one kind and its missing quantity, in first cost order.
*
  * `.noLayout`
  * The player can pay, but no valid arrangement preserves protected cells.
*
  * `.ok state`
  * The preview returns the same layout as `craftWithin`.
:::

For a recipe menu that only checks ingredients, use `Exchange.shortfalls` with a stock function. It combines repeated costs before subtracting available units. Outputs cannot cover a shortage in the same recipe. An empty list says nothing about slot capacity.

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

# Schedule groups in a wave
%%%
tag := "economy-wave-groups"
%%%

Two scouts leave one tick apart. After the second scout leaves, the convoy waits five ticks.
Both trucks then leave together.

Import `Gamelib.Time.Wave`.

```lean
namespace EconomyExamples.Convoy
open Gamelib

def groups : List (Wave.Group String) :=
  [⟨2,2,1,fun _ => "scout"⟩,⟨5,2,0,fun i => s!"truck {i}"⟩]
#guard Wave.count groups == 4
#guard Wave.schedule 100 groups ==
  [⟨102,"scout"⟩,⟨103,"scout"⟩,⟨108,"truck 0"⟩,⟨108,"truck 1"⟩]
#guard Wave.event? 100 groups 3 == some ⟨108,"truck 1"⟩
#guard Wave.event? 100 groups 4 == none
end EconomyExamples.Convoy
```

Supply a delay, count, spacing and event function for each group.
An empty group adds no delay. The local index starts at zero in each group.
Use {name Gamelib.Wave.event?}`Wave.event?` to read one event by its index in the full wave.
The theorem {name Gamelib.Wave.event?_eq}`Wave.event?_eq` shows that the result agrees with {name Gamelib.Wave.schedule}`Wave.schedule`.
