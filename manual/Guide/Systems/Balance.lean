import VersoManual
import Gamelib.Core.Budget
import Gamelib.AI.Belief
import Gamelib.AI.TeamLearning
import Gamelib.Simulation.CurrencyNetwork
import Gamelib.Simulation.LagCompensation
import Gamelib.Simulation.MarketConvergence
import Gamelib.Simulation.MarketDynamics
import Gamelib.Simulation.Matchmaking
import Gamelib.Simulation.MetaDynamics
import Gamelib.Simulation.Population
import Gamelib.Simulation.Prediction.Recovery
import Gamelib.Simulation.Prediction.Snapshot
import Gamelib.Simulation.StrategyConvergence
import Gamelib.Simulation.StrategyPopulation
import Gamelib.Simulation.StreamRecovery

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Multiplayer and balance" =>
%%%
tag := "systems-multiplayer-balance"
%%%

# Choose an opponent as the queue widens
%%%
tag := "systems-choose-opponent"
%%%

Start with a rating gap of 10 points. Each player accepts 5 more points per tick up to a gap of 30. Both players must have a ping of at most 80 milliseconds. At tick 3, Bo has waited one tick and accepts a gap of 15. At tick 4, Bo accepts the full 20-point difference from Ari.

Import `Gamelib.Simulation.Matchmaking`.

```lean
namespace SystemsExamples.ChooseOpponent
open Gamelib Gamelib.Matchmaking

def rules : Matchmaking := ⟨10,5,30,80⟩
def ari : Ticket String := ⟨"Ari",100,0,80⟩
def bo : Ticket String := ⟨"Bo",120,2,74⟩
def cy : Ticket String := ⟨"Cy",80,2,76⟩

#guard !rules.eligible 3 ari bo
#guard rules.eligible 4 ari bo
#guard rules.choose 4 ari [ari,bo,cy] == some bo
#guard rules.choose 4 ari [cy,bo] == some cy
#guard rules.choose 4 ari [{cy with ping := 81},bo] == some bo

end SystemsExamples.ChooseOpponent
```

Use {name}`Gamelib.Matchmaking.choose` for one player in one queue. By {name}`Gamelib.Matchmaking.choose_first`, the earlier queue entry wins a tie at the closest eligible rating. Remove both players before choosing another pair. For a party with role quotas, see {ref "systems-check-match-result"}[role assignments].

# Check a delayed shot against the server history
%%%
tag := "systems-rewind-shot"
%%%

The server receives a shot at tick 10. The player aimed at position 14 when the target was there at tick 7. Allow a rewind of up to three ticks. Use the exact position at the shot tick, even if the target has moved since.

Import `Gamelib.Simulation.LagCompensation`.

```lean
namespace SystemsExamples.RewindShot
open Gamelib

def policy : LagCompensation := ⟨3,.ordered⟩
def history (tick : Nat) := if tick == 8 then none else some (2 * tick)
def shoot (position aim : Nat) := some (position == aim)
def receive := policy.receive history shoot 10 3

#guard receive ⟨3,7,14⟩ matches .ok (4,true)
#guard receive ⟨3,10,14⟩ matches .ok (4,false)
#guard receive ⟨3,6,14⟩ matches .error .expired
#guard receive ⟨3,8,14⟩ matches .error .missing
#guard receive ⟨4,7,14⟩ matches .error .gap
#guard policy.receive history shoot 10 4 ⟨3,7,14⟩ matches .error .stale

end SystemsExamples.RewindShot
```

Keep one expected serial per authenticated stream. Pass the shot time in server ticks. After either a hit or a miss, save the next serial from {name}`Gamelib.LagCompensation.receive`. Keep the old serial on error. Apply the verdict to the live game yourself.

Use `.ordered` for commands that require the missing packet first. Use `.latest` for updates that can replace earlier ones. By {name}`Gamelib.LagCompensation.receive_stale`, neither policy accepts the same packet again after you advance the serial.

# Resume an ordered stream after a lost shot
%%%
tag := "systems-stream-recovery"
%%%

In the {ref "systems-rewind-shot"}[delayed shot example], serial 4 arrived before serial 3. Save the cursor from {name}`Gamelib.StreamRecovery.receive` even on error. If the gap lasts two ticks, retire serial 3 and ask the client to resend pending commands. The server keeps the cursor and the game effects together across reconnects.

Import `Gamelib.Simulation.StreamRecovery`.

```lean
namespace SystemsExamples.RecoverShots
open Gamelib Gamelib.LagCompensation

def fourth : Packet Nat := ⟨4,9,18⟩
def third : Packet Nat := ⟨3,6,12⟩
def fire (c : StreamRecovery) (now : Nat) :=
  c.receive 3 (fun t => some (2*t)) (fun position aim => some (position == aim)) now

#guard fire ⟨3,none⟩ 8 fourth matches (⟨3,none⟩,.error .future)
def waiting := (fire ⟨3,none⟩ 10 fourth).1
#guard waiting.timeout? 11 2 == none
#guard waiting.timeout? 12 2 == some ⟨4,none⟩
#guard fire waiting 10 third matches (⟨4,none⟩,.error .expired)

def resume : Bool := Id.run do
  let some cursor := waiting.timeout? 12 2 | return false
  let [retry] := cursor.reconnect [third,fourth] | return false
  return fire cursor 12 retry matches (⟨5,none⟩,.ok true)

#guard resume
end SystemsExamples.RecoverShots
```

At tick 8, the shot dated tick 9 cannot start a gap timer. At tick 10, the same packet starts the timer. By {name}`Gamelib.StreamRecovery.receive_future`, a future timestamp also leaves an existing timer unchanged.

Use {name}`Gamelib.StreamRecovery.timeout?` once per observed gap. If the missing command arrives expired, retire it without applying a shot. With {name}`Gamelib.StreamRecovery.reconnect`, the client can drop older serials while keeping pending commands in their original order.

# Recover missing inputs after rollback
%%%
tag := "systems-recover-prediction"
%%%

Two clients agree on tick zero but predict different moves for ticks one through three. The server sends a correction for each tick. Use {name}`Gamelib.System.Prediction.missingTicks` to request the lost packet before replaying the batch.

Import `Gamelib.Simulation.Prediction.Recovery`.

```lean
namespace SystemsExamples.RestoreInputs
open Gamelib

def race : Gamelib.System Nat Nat Nat where
  initial := 0
  step x speed := some ⟨x+speed,[x+speed]⟩

def gaps := (race.predict [5] [0,0,0]).toOption.map fun p =>
  p.missingTicks [(3,3),(1,1),(3,3)]
#guard gaps == some [2]

def recover (guess : List Nat) (packets : List (Nat × Nat)) := do
  let p ← (race.predict [5] guess).toOption
  let corrected ← (p.correctMany packets).toOption
  return (corrected.output.state,corrected.output.signals)

#guard recover [0,0,0] [(3,3),(1,1),(3,3),(2,2)] == some (11,[5,6,8,11])
#guard recover [9,9,9] [(1,1),(2,2),(3,3)] == some (11,[5,6,8,11])
def sync := do
  let p ← (race.predict [5] [9,9,3]).toOption
  let (q,signals) ← (p.reconcile ⟨3,none⟩ 1 [0,2]).toOption
  return (q.inputs,signals,q.forecast.signals)

#guard sync == some ([5,0,2,3],[5,7],[10])
end SystemsExamples.RestoreInputs
```

{name}`Gamelib.System.Prediction.converge` proves agreement on the log, final state and ordered signals for clients with the same confirmed inputs and horizon. Both corrections must succeed, cover every provisional tick and carry the same server input for each tick. Check authenticity separately. Conflicting copies can change the result because the last edit wins.

After a reconnect, supply one trusted input for each retired serial. Use zero speed for the missed tick in this race. {name}`Gamelib.System.Prediction.reconcile` replaces the first two predictions. The client can deliver positions 5 and 7. Position 10 stays provisional. The proof {name}`Gamelib.System.Prediction.reconcile_ok` relates these signals to a replay from the last checkpoint.

# Restore a race after permanent input loss
%%%
tag := "systems-restore-snapshot"
%%%

When the server cannot {ref "systems-recover-prediction"}[resend missing inputs] for ticks two and three, use the position at the start of tick four. Here the server reports position eight. Keep the prediction for tick four and discard the earlier guesses.

Import `Gamelib.Simulation.Prediction.Snapshot`.

```lean
namespace SystemsExamples.RestoreRace
open Gamelib.System.Prediction

def race : Gamelib.System Nat Nat Nat where
  initial := 0
  step x speed := some ⟨x+speed,[x+speed]⟩

def recover (guess : List Nat) (tick : Nat) := do
  let p ← (Live.start race 2 6 guess).toOption
  let r ← (p.restore ⟨tick,8⟩).toOption
  return (r.provisional,r.forecast.state,r.forecast.signals)

#guard recover [0,0,3] 4 == some ([3],11,[11])
#guard recover [9,9,3] 4 == some ([3],11,[11])
#guard recover [9,9] 4 == some ([],8,[])
#guard recover [9,9] 1 == none
end SystemsExamples.RestoreRace
```

{name}`Gamelib.System.Prediction.Live.restore` rejects snapshots before the current checkpoint and reports any rejected input during replay. Authenticate the snapshot before applying it. By {name}`Gamelib.System.Prediction.Live.restore_covers`, clients whose forecasts end at or before the snapshot agree on receipt. Recovering skipped signals requires a separate event log.

# Plan a defense with two partial reports
%%%
tag := "systems-team-belief"
%%%

Two guards must cover the two doors beside an enemy camp. One guard knows the camp starts at an odd door. The other knows it starts below door 3. Each rival can attack either door, so the team must cover both before seeing the attack.

Import `Gamelib.AI.Belief`.

```lean
namespace SystemsExamples.Guards
open Gamelib

def fog : Belief Nat := ⟨[1,2,3,4]⟩
def odd := fog.observe (· % 2) 1
def near := fog.observe (fun n => decide (n < 3)) true
def team := odd.share near
#guard odd.share near == team
def attacks (_ : Nat) (_ : Nat × Nat) := [0,1]
def safe (base : Nat) (guards : Nat × Nat) (offset : Nat) :=
  base + offset == guards.1 || base + offset == guards.2
def plans := [(1,3),(1,2),(2,1)]

#guard odd.secure? attacks safe plans == none
#guard team.secure? attacks safe plans == some (1,2)
#guard (team.predict (fun base => [base,base+1])).worlds == [1,2]
end SystemsExamples.Guards
```

Use {name}`Gamelib.Belief.share` for reports from the same instant. After a hidden move, give {name}`Gamelib.Belief.predict` the possible destinations. Both functions require a hash function for each world and keep the order of the worlds.

By {name}`Gamelib.Belief.secure?_sound`, the plan covers each listed reply in each remaining world. The team cannot choose a plan if the reports exclude all worlds. Reject a plan if it permits no replies in a remaining world.

# Assign two guards after noisy reports
%%%
tag := "systems-team-learning"
%%%

The intruder can enter through either gate with equal probability. A sensor identifies the gate correctly three times in four. After two independent reports favor the left gate, send the stronger guard there. The two guards must cover different gates.

Import `Gamelib.AI.TeamLearning`.

```lean
namespace SystemsExamples.GuardPosts
open Gamelib Gamelib.TeamLearning

def prior : Distribution Bool := ⟨[(true,1),(false,1)],by decide⟩
def sensor (left : Bool) : Distribution Bool := ⟨[(left,3),(!left,1)],by simp⟩
def belief := (posterior prior sensor true).bind fun d => posterior d sensor true
#guard belief.any fun d => d.probability id == 9/10

def plans := [(true,true),(false,true),(true,false)]
def legal (_ : Bool) (a : Bool × Bool) := a.1 != a.2
def reward (left : Bool) (a : Bool × Bool) : Rat := if a.1 == left then 2 else 0
#guard bestPlan? prior plans legal reward == some (false,true)
#guard (belief.bind fun d => bestPlan? d plans legal reward) == some (true,false)
end SystemsExamples.GuardPosts
```

{name}`Gamelib.TeamLearning.posterior` returns none for a reading with zero probability. {name}`Gamelib.TeamLearning.bestPlan?` skips any plan forbidden in a world with positive weight and breaks ties by list order. Its {name}`Gamelib.TeamLearning.bestPlan?_spec` proves optimal expected reward among the remaining plans.

When you only see the reward after each patrol, give {name}`Gamelib.TeamLearning.Bandit.choose?` the legal assignments. It tries each assignment once. After the first patrol earns two points, the guards still try the second assignment. A later penalty lowers the first assignment’s average to zero.

Continue in the same file.

```lean
namespace SystemsExamples.GuardPosts
open Gamelib Gamelib.TeamLearning

def fresh : Bandit (Bool × Bool) := {}
def menu := plans.filter (safe prior legal)
def first := fresh.record (false,true) 2
#guard first.choose? menu == some (true,false)

def learned := first.train [((true,false),1/2),((false,true),-2)]
#guard learned.mean? (false,true) == some 0
#guard learned.choose? menu == some (true,false)
end SystemsExamples.GuardPosts
```

{name}`Gamelib.TeamLearning.Bandit.stats_train` relates each count and total to the matching observations. After exploration, {name}`Gamelib.TeamLearning.Bandit.choose?_optimal` guarantees the highest observed mean. An unlucky first trial can leave a better assignment unexplored on later patrols.

# Measure strategy shifts after a balance patch
%%%
tag := "systems-meta-patches"
%%%

Two in five players rush. A rush scores one point against defense and loses one against another rush. Defense scores zero. Each player samples one peer and copies a strategy with higher expected payoff. Use {name}`Gamelib.MetaDynamics.copyBetter` with a certain adoption decision to model this rule.

Import `Gamelib.Simulation.MetaDynamics`.

```lean
namespace SystemsExamples.MetaPatches
open Gamelib Gamelib.MetaDynamics

def payoff (rush opponentRush : Bool) : Rat :=
  if rush then (if opponentRush then -1 else 1) else 0

def players : Distribution Bool := ⟨[(true,2),(false,3)],by decide⟩
def rules := copyBetter payoff (.certain true)
def updated := rules.step players

#guard updated.probability id == 16/25
#guard (rules.advance players 2).probability id == 256/625
#guard players.expectation (score payoff players) == 2/25
#guard updated.expectation (score payoff players) == 16/125
#guard updated.expectation (score payoff updated) == -112/625

def slower := copyBetter payoff (⟨[(true,1),(false,1)],by decide⟩)
#guard (schedule players [(rules,1),(slower,1)]).probability id == 328/625

end SystemsExamples.MetaPatches
```

By {name}`Gamelib.MetaDynamics.copyBetter_improves`, players earn at least as much on average against the previous population. Against the updated population, the average falls below zero because rushes now face more rushes.

Use {name}`Gamelib.MetaDynamics.schedule` to change the rules between rounds. In the second round here, only half the players who see a better strategy adopt it. The fractions describe the model's population shares. Exact denominators can grow rapidly across rounds.

# Forecast a population with a round budget
%%%
tag := "systems-population"
%%%

Use {name}`Gamelib.Population.forecast` when you need whole player counts and can afford only a fixed number of updates. Suppose all ten players switch strategies after each round. Starting with three rushers, you see seven after one round and three again after two.

Import `Gamelib.Simulation.Population`.

```lean
namespace SystemsExamples.SwitchSides
open Gamelib

def players : Population := ⟨10,by decide⟩
def swap : MetaDynamics Bool := ⟨fun _ rush => .certain (!rush)⟩
def third : MetaDynamics Bool := ⟨fun _ _ => ⟨[(true,1),(false,2)],by decide⟩⟩

#guard players.expected third 7 == 10/3
#guard (players.step third 7).val == 3
#guard ((players.forecast swap 3 1).get? 2).isNone
#guard (players.forecast swap 3 2).get? (10^30+1) matches some (.ok ⟨7,_⟩)
end SystemsExamples.SwitchSides
```

At a budget of one round, you cannot yet confirm a cycle. At two rounds you can reuse it for later lookups. By {name}`Gamelib.Population.forecast_correct`, each available answer agrees with repeated whole-player updates. {name}`Gamelib.Population.step_error` bounds the rounding loss for the true strategy to less than one player per update. Later rounds use the rounded counts, so this bound applies to a single step.

# Distinguish a rotating strategy mix from a fixed point
%%%
tag := "systems-strategy-population"
%%%

Ten players choose between three strategies. Assigning equal shares rounds cumulative totals to three, six and ten players. The last strategy gets four. Compare a policy that restores these shares every round with one that rotates every player to the next strategy.

Import `Gamelib.Simulation.StrategyPopulation`.

```lean
namespace SystemsExamples.ThreeStrategies
open Gamelib

def players : Population := ⟨10,by decide⟩
def thirds : Distribution Nat := ⟨[(0,1),(1,1),(2,1)],by decide⟩
def start := players.counts thirds
def equalize : MetaDynamics Nat := ⟨fun _ _ => thirds⟩
def rotate : MetaDynamics Nat := ⟨fun _ i => .certain ((i+1)%3)⟩

#guard start == [(0,3),(1,3),(2,4)]
#guard players.equilibrium equalize start
#guard !players.equilibrium rotate start
#guard ((players.forecastCounts rotate start 3).get? (10^30)).any fun result =>
  result.toOption == some [(1,3),(2,3),(0,4)]
end SystemsExamples.ThreeStrategies
```

{name}`Gamelib.Population.counts_total` guarantees the whole allocation sums to the population size. {name}`Gamelib.Population.forecastCounts` caches ordered tables up to the round budget and skips cycles. A lookup beyond the budget can return none if no repeat or failure has occurred. By {name}`Gamelib.Population.forecast_equilibrium`, a rounded fixed point found in a forecast persists. The result depends on rounding order and says nothing about incentives to deviate.

# Check every opening strategy allocation
%%%
tag := "systems-all-allocations"
%%%

Split ten players among three strategies. Test all 66 allocations in roster order, including those with zero players on one or two strategies.

Import `Gamelib.Simulation.StrategyConvergence`.

```lean
namespace SystemsExamples.Openings
open Gamelib

def players : Population := ⟨10,by decide⟩
def equalize : MetaDynamics Nat := ⟨fun _ _ => ⟨[(0,1),(1,1),(2,1)],by decide⟩⟩
def rotate : MetaDynamics Nat := ⟨fun _ i => .certain ((i+1)%3)⟩

#guard (Population.allocations [0,1,2] 10).length == 66
#guard !players.allSettleBy equalize [0,1,2] 0
#guard players.allSettleBy equalize [0,1,2] 1
#guard !players.allSettleBy rotate [0,1,2] 20
#guard players.auditSettlement equalize [0,1,2] 1 65 == .cutoff
#guard players.auditSettlement equalize [0,1,2] 1 66 == .passed
#guard players.auditSettlement rotate [0,1,2] 20 1 == .failed [(0,0),(1,0),(2,10)]
#guard (players.forecastCounts rotate [(0,0),(1,0),(2,10)] 20).result matches .cycle 1 4 _
end SystemsExamples.Openings
```

Use {name}`Gamelib.Population.allSettleBy` to check each opening. The check stops at the first failure. By {name}`Gamelib.Population.allSettleBy_spec`, each final table stays fixed after a successful check. Different openings can give different final tables.

Use {name}`Gamelib.Population.auditSettlement` to limit the work. Set the round budget for each opening. Then set the maximum number of openings. An empty roster gives `.invalidRoster`. A limit of 65 gives `.cutoff` here because one opening remains. Only `.passed` confirms convergence for all openings.

A `.failed` result gives the first opening that missed the deadline. Use {name}`Gamelib.Population.forecastCounts` to inspect that opening. In this example, the table from round 1 returns at round 4. A {ref "systems-strategy-population"}[cycle] of length three prevents convergence.

# Keep two currencies under a shared cap
%%%
tag := "systems-coupled-economy"
%%%

Measure coins and tokens in the same value unit. Each round players keep half their coins and convert a quarter to tokens. They keep a quarter of their tokens and convert half to coins. The town then issues two units of coins and one of tokens.

Import `Gamelib.Simulation.CurrencyNetwork`.

```lean
namespace SystemsExamples.Town
open Gamelib

-- `true` stands for coins and `false` for tokens.
def town : CurrencyNetwork Bool where
  keys := [true,false]
  mint k := if k then 2 else 1
  rate _ k := if k then 1/2 else 1/4

def full (k : Bool) : Rat := if k then 12 else 0
#guard [true,false].map (town.step full) == [8,4]
#guard town.stable 12
#guard !town.stable 11

def start (k : Bool) : Rat := if k then 1 else 4
example (rounds : Nat) : town.Within 12 (town.advance start rounds) :=
  town.advance_within (by decide +kernel) (by unfold CurrencyNetwork.Within; decide +kernel) rounds
end SystemsExamples.Town
```

With nonnegative issues and rates, {name}`Gamelib.CurrencyNetwork.stable_iff` proves that the check accepts a cap exactly when no portfolio within it can leave it in one round. The test needs only the extreme portfolios. Place all 12 units in coins, then all 12 in tokens. Use {name}`Gamelib.CurrencyNetwork.advance_within` to carry that guarantee through any number of rounds under the same policy.

# Bound value across a currency cycle
%%%
tag := "systems-currency-network"
%%%

Coins, badges and vouchers form a cycle. Half of each opening balance stays in that currency and a quarter converts to the next one. The town issues one coin after conversion. With four units in circulation, the conversion removes one unit and the issue replaces it.

Import `Gamelib.Simulation.CurrencyNetwork`.

```lean
namespace SystemsExamples.CurrencyCycle
open Gamelib

def town : CurrencyNetwork Nat where
  keys := [0,1,2]
  mint i := if i == 0 then 1 else 0
  rate i j := if i == j then 1/2 else if j == (i+1)%3 then 1/4 else 0

#guard town.maxOutput == 3/4
#guard town.stable 4
#guard !town.stable 3
#guard town.keys.map (town.advance (fun i => if i == 2 then 4 else 0) 1) == [2,0,2]
end SystemsExamples.CurrencyCycle
```

{name}`Gamelib.CurrencyNetwork.stable` checks nonnegative rates and issues, then tests the cap at the largest total output per unit. {name}`Gamelib.CurrencyNetwork.advance_within` carries the shared cap through every round from any nonnegative starting portfolio within it. The guarantee covers the listed currencies in common value units under fixed rates. By {name}`Gamelib.CurrencyNetwork.advance_eq`, the cached balances match direct iteration even for a query outside that list.

# Bound the time for prices and balances to settle
%%%
tag := "systems-market-convergence"
%%%

A higher opening balance lowers the next price. Both values start at zero. Check that the price approaches eight and the balance approaches sixteen.

Import `Gamelib.Simulation.MarketConvergence`.

```lean
namespace SystemsExamples.Market
open Gamelib

inductive Key | price | balance deriving DecidableEq
open Key

def market : LinearMarket Key where
  keys := [price,balance]
  intercept _ := 10
  weight
    | price, balance => -1/4
    | _, _ => 1/4

def target : Key → Rat
  | price => 8
  | balance => 16

def initial : Key → Rat := fun _ => 0

#guard market.contracts target (1/2)
#guard !market.contracts target (1/3)
#guard !market.contracts target 1
#guard !market.contracts initial (1/2)
#guard market.close initial target 16
#guard !market.close initial target 15
#guard market.step initial price == 10
#guard market.advance initial 2 balance == 15
#guard market.close (market.advance initial 10) target (1/64)
#guard LinearMarket.horizon 16 (1/2) (1/8) == 256

example (n : Nat) (h : 256 ≤ n) :
    market.close (market.advance initial n) target (1/8) :=
  market.converge (r := 16) (q := 1/2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.le_trans (by decide +kernel) h)

end SystemsExamples.Market
```

{name}`Gamelib.LinearMarket.contracts` checks the proposed steady state and bounds each absolute row sum. By {name}`Gamelib.LinearMarket.decay`, the maximum error drops by at least half each round here. The tenth round already meets the tolerance. {name}`Gamelib.LinearMarket.horizon` gives a conservative deadline of 256 rounds. {name}`Gamelib.LinearMarket.converge` guarantees the requested tolerance at and after that deadline under the same signed affine update. Check nonnegative balances separately.

Both {name}`Gamelib.LinearMarket.advance` and {name}`Gamelib.CurrencyNetwork.advance` use {name}`Gamelib.RoundTable.advance` to evaluate each output from the previous round’s rows. With n keys, each round evaluates n squared input and output pairs. Only the last two tables are needed to answer queries. See {name}`Gamelib.LinearMarket.advance_eq` for agreement with direct iteration.

# Distinguish nonlinear decay, cycles and rising prices
%%%
tag := "systems-nonlinear-market"
%%%

Track how far a price and a balance sit above their targets. Each round, swap these amounts and replace each positive amount x with x divided by one plus x. Reset negative amounts to zero. With {name}`Gamelib.MarketDynamics.cross`, the pair approaches zero even though no fixed multiplier below one bounds the damping at all scales. See {name}`Gamelib.MarketDynamics.damp_no_factor` for the counterexample to such a bound.

Import `Gamelib.Simulation.MarketDynamics`.

```lean
namespace SystemsExamples.NonlinearMarket
open Gamelib.MarketDynamics

#guard cross (1,0) == (0,1/2)
#guard after cross (1,0) 1000 == (1/1001,0)

example (n : Nat) (h : 3 ≤ n) : excess (after cross (1,0) n) ≤ 1/2 :=
  converge cross (1,0) cross_progress (by decide +kernel)
    (Nat.le_trans (by decide +kernel) h)

def swap (s : Nat × Nat) := (s.2,s.1)
#guard classify swap (5,5) 1 matches .cycle 0 1 (5,5)
#guard classify swap (2,5) 1 matches .cutoff (5,2)
#guard classify swap (2,5) 2 matches .cycle 0 2 (2,5)

def growth (s : Rat × Rat) := (s.1 + 1 + max 0 s.2, s.2+1)

example (s : Rat × Rat) (threshold : Rat) (n : Nat)
    (h : horizon (threshold - s.1) 1 ≤ n) :
    threshold ≤ (after growth s n).1 :=
  diverge growth s Prod.fst (drift := 1) (by decide +kernel)
    (by intro x; simp only [growth]; grind) threshold h
end SystemsExamples.NonlinearMarket
```

For the first rule, {name}`Gamelib.MarketDynamics.cross_progress` supplies a minimum decrease outside each tolerance band. Apply {name}`Gamelib.MarketDynamics.converge` to bound the larger absolute deviation from round three onward. The bound depends on the requested tolerance.

Remove damping and the swap can repeat. Use {name}`Gamelib.MarketDynamics.classify` to find the first repeated state. Consecutive equal states persist by {name}`Gamelib.MarketDynamics.stationary`. A longer cycle rules out eventual constancy by {name}`Gamelib.MarketDynamics.oscillates`. A cutoff leaves the outcome open.

In the last rule the price rises by at least one per round. Apply {name}`Gamelib.MarketDynamics.diverge` with {name}`Gamelib.MarketDynamics.horizon` to find a deadline after which the price stays at or above any chosen threshold.

# Pay a bill from several balances
%%%
tag := "systems-cover-a-bill"
%%%

A workshop charges 90 coins. A grant can pay up to one third of the bill.
The player must pay the rest from savings.

Import `Gamelib.Core.Budget`.

```lean
namespace SystemsExamples.Cover
open Gamelib.Budget

def quote (due savings : Nat) :=
  cover due [⟨"grant",100,due/3⟩,⟨"player",savings,savings⟩]

#guard quote 90 61 == ⟨[⟨"grant",30,70⟩,⟨"player",60,1⟩],0⟩
#guard (quote 91 60).shortfall == 1
def playerDebit (due savings : Nat) :=
  (quote due savings).debits[1]'(by simp [quote])
#guard (playerDebit 90 61).remaining == 1
end SystemsExamples.Cover
```

Give {name Gamelib.Budget.cover}`Budget.cover` one row per balance in payment order.
The theorem {name Gamelib.Budget.cover_length}`Budget.cover_length` lets `simp` check the index of the second debit.
Each row has its own limit. Repeated labels identify separate balances.
For an order that requires full payment, apply the debits only if the shortfall is zero.

{name Gamelib.Budget.cover_shortfall}`Budget.cover_shortfall` gives the unpaid amount.
{name Gamelib.Budget.cover_conservation}`Budget.cover_conservation` proves that the debits and the unpaid amount sum to the bill.
