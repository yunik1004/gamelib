import VersoManual
import Gamelib.Core.FirstHit.Budget
import Gamelib.Core.FirstHit.Comparison
import Gamelib.Core.FirstHit.Completion
import Gamelib.Core.FirstHit.Reach
import Gamelib.Core.FirstHit.Rewards
import Gamelib.Core.FirstHit.Schedule
import Gamelib.Core.FirstHit.Streak
import Gamelib.Core.Probability.Expectation
import Gamelib.Simulation.AttemptMenu.Actions
import Gamelib.Simulation.AttemptMenu.Budget
import Gamelib.Simulation.AttemptMenu.Efficiency
import Gamelib.Simulation.AttemptMenu.Frontier
import Gamelib.Simulation.AttemptPlan.Basic
import Gamelib.Simulation.AttemptReplay
import Gamelib.Verification.AttemptPatch.Replay
import Gamelib.Verification.AttemptPatch.Search
import Gamelib.Verification.Markov.Deadline
import Gamelib.Verification.Save.Chain

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Repeated attempts and guarantees" =>
%%%
tag := "attempts"
%%%

A player repeats a draw until a hit. The chance can change after a miss, and a guarantee can end a series.

* Chances: {ref "finite-find-the-first-success-after-repeated-misses"}[the first success], {ref "finite-forced-draw-cost"}[a guaranteed draw] and {ref "finite-reset-after-each-hit"}[several rewards].
* Collections: {ref "finite-project-ownership"}[ownership], {ref "finite-inventory-odds"}[odds that depend on the inventory] and {ref "finite-stop-collection"}[a complete collection].
* Budgets: {ref "finite-budget-for-a-sequence-of-attempts"}[a series of attempts] and {ref "finite-find-budgets-that-improve-success"}[budgets that help].
* Decisions: {ref "finite-choose-the-best-draw-after-each-result"}[the best next draw] and {ref "finite-minimize-spending-at-maximum-success"}[the least spending].
* Changes: {ref "finite-find-a-policy-change-on-an-unrecorded-branch"}[a changed rule] and {ref "finite-resume-a-save-across-a-policy-patch"}[a save from before a patch].

# Find the first success after repeated misses
%%%
tag := "finite-find-the-first-success-after-repeated-misses"
%%%

A chest drops a key with probability 1/4 on the first attempt. After a miss the next chest has a 1/2 chance. A second miss guarantees a key on the third attempt.

Import `Gamelib.Core.FirstHit.Schedule`, `Gamelib.Core.Probability.Expectation`.

```lean
namespace FiniteExamples.FindTheFirstSuccessAfterRepeatedMisses
open Gamelib

def key (item : String) := item == "key"
def chests : List (Distribution String) :=
  [⟨[("key",1),("map",3)],by decide⟩,
   ⟨[("key",1),("coin",1)],by decide⟩,
   .certain "key"]

#guard FirstHit.probabilityBy key chests 2 == 5/8
#guard FirstHit.guarantee key chests == some 3
#guard FirstHit.expectedAttempts key chests == 17/8
#guard (FirstHit.draw key chests).entries == [(some 1,2),(some 2,3),(some 3,3),(none,0)]

-- Resume after one miss. Attempt numbers now start at the next chest.
#guard FirstHit.guarantee key (chests.drop 1) == some 2
#guard FirstHit.probabilityBy key (chests.drop 1) 1 == 1/2

-- Stop after two attempts even if neither chest dropped a key.
#guard (FirstHit.draw key (chests.take 2)).probability Option.isNone == 3/8
#guard FirstHit.expectedAttempts key (chests.take 2) == 7/4
end FiniteExamples.FindTheFirstSuccessAfterRepeatedMisses
```

Each table gives the odds conditional on missing every earlier attempt. The first hit stops the run. Use a {ref "finite-separate-successful-runs-from-abandoned-attempts"}[Markov chain] when different kinds of misses change the next table. For a schedule that restarts on success, {ref "finite-reset-after-each-hit"}[count repeated rewards].

`FirstHit.draw` returns a distribution of one-based attempt numbers. The final `none` entry counts runs that exhausted the schedule. The empty schedule has only this outcome. Zero-weight entries keep their positions, including attempts after a guaranteed hit. `expectedAttempts` counts the attempts spent on all runs, including those that never succeed.

The three tables above have 4, 2 and 1 tickets. Of the eight possible ticket sequences, two hit on the first attempt, three hit on the second and three hit on the third. `draw_total` proves that the weights sum to the product of the table totals. The calculation uses one entry per attempt plus the final miss. Large schedules can produce large integer weights.

`probabilityBy` uses only the tables up to the inclusive deadline. A deadline of zero gives zero and a deadline beyond the last table uses the full schedule. `probabilityBy_eq` proves agreement with summing the qualifying outcomes of `draw`. By `guarantee_iff`, the guarantee falls on or before a deadline exactly when the probability by then equals one. A missing guarantee means some positive-weight runs can exhaust all attempts.

# Compare a fixed limit with a guaranteed next draw
%%%
tag := "finite-forced-draw-cost"
%%%

A player has two chances to find a key. The first chest gives a key with probability 1/4 and the second with probability 1/2 after a miss. Compare ending the event after two chests with offering a guaranteed third chest to players who missed twice.

Import `Gamelib.Core.FirstHit.Comparison`.

```lean
namespace FiniteExamples.ForcedDraw
open Gamelib FirstHit.Streak

def tables : List (Distribution Bool) :=
  [.percent [(true,25),(false,75)],.percent [(true,50),(false,50)]]
def found (s : FirstHit.Streak) := decide (0 < s.hits)

#guard FirstHit.probabilityBy id tables 3 == 5/8
#guard FirstHit.reached (step id tables) found ⟨0,0⟩ 2 == 5/8
#guard FirstHit.reached (step id tables) found ⟨0,0⟩ 3 == 1
#guard chance id tables 0 2 1 == 5/8
#guard chance id tables 0 3 1 == 1
#guard FirstHit.expectedAttempts id tables == 7/4
#guard FirstHit.expectedSteps (step id tables) found ⟨0,0⟩ 3 == 17/8

-- One previous miss leaves one ordinary draw before the guarantee.
#guard FirstHit.expectedSteps (step id tables) found ⟨0,1⟩ 2 == 3/2

example (carry n : Nat) (h : n ≤ (tables.drop carry).length) :
    FirstHit.expectedSteps (step id tables) found ⟨0,carry⟩ n =
      FirstHit.expectedAttempts id ((tables.drop carry).take n) :=
  expectedSteps_eq_expectedAttempts id tables carry n h
end FiniteExamples.ForcedDraw
```

The third chest costs 3/8 of an attempt on average because only 3/8 of players need it. The finite schedule ends after its last table. The streak forces a reward on the next draw. Further draws cannot change the first reward time.

The reward count can only increase or stay the same. Checking for at least one reward at the end gives the same probability as stopping at the first reward. {name Gamelib.FirstHit.Streak.chance_eq_reached}`Streak.chance_eq_reached` proves this for any target count. For other processes, {name Gamelib.FirstHit.reached_eq_evolve}`FirstHit.reached_eq_evolve` requires every positive-weight transition from a goal state to stay inside the goal set. A player who spends a key can have found one earlier and hold none at the deadline.

For a returning player, drop one table per carried miss and count new attempts from zero. When no tables remain, the finite schedule costs zero attempts and the streak needs one draw for its first reward. To keep counting after success, see {ref "finite-reset-after-each-hit"}[repeated rewards].

# Count rewards when each hit resets the schedule
%%%
tag := "finite-reset-after-each-hit"
%%%

A chest drops a key with probability 1/4. After one miss the chance rises to 1/2. After two consecutive misses the next chest always gives a key. Opening continues after each reward. The player wants two keys and carries one miss from the previous session.

Import `Gamelib.Core.FirstHit.Streak`.

```lean
namespace FiniteExamples.ResetRewards
open Gamelib FirstHit.Streak

def key (item : String) := item == "key"
def tables : List (Distribution String) :=
  [⟨[("key",1),("map",3)],by decide⟩,
   ⟨[("key",1),("coin",1)],by decide⟩]

-- Update a known result without drawing from a table.
#guard (FirstHit.Streak.mk 2 1).next true == ⟨3,0⟩
#guard (FirstHit.Streak.mk 2 1).next false == ⟨2,2⟩

-- One carried miss starts the player on the second table.
#guard chance key tables 1 1 1 == 1/2
#guard chance key tables 1 2 2 == 1/8
#guard minimumDraws key tables 1 2 1 == some 5
#guard minimumDraws key tables 0 2 1 == some 6

-- Two more misses are impossible. A first hit followed by a miss
-- leaves the player with one key and one miss.
def result := outcomes key tables 1 2
#guard result.probability (fun s => s == ⟨1,1⟩) == 3/8
#guard result.probability (fun s => s == ⟨1,0⟩) == 1/2
#guard result.probability (fun s => s == ⟨2,0⟩) == 1/8

-- Continue from an observed result, keeping the key already earned.
#guard (advance key tables ⟨1,1⟩ 1).probability (fun s => s.hits == 2) == 1/2
end FiniteExamples.ResetRewards
```

{name Gamelib.FirstHit.Streak.outcomes}`FirstHit.Streak.outcomes` takes the hit test, tables, carried misses and draw count. It starts with zero new rewards and caps carried misses at the number of tables. Each miss advances one table. Exhausting the list forces a reward on the next draw. An empty list guarantees every draw. To retain individual items, {ref "finite-record-guaranteed-drops"}[supply a guaranteed reward table and an inventory recorder].

Use {name Gamelib.FirstHit.Streak.advance}`FirstHit.Streak.advance` to retain prior rewards. {name Gamelib.FirstHit.Streak.advance_add}`advance_add` proves that evolving a session's distribution for more draws agrees with running both sessions together. For multiple draws, compiled `advance` and `advanceRewards` cache the reachable prefix of the schedule once per session. With three prior misses and two draws, they need at most the first five tables. Distinct states and integer ticket weights can still grow with the horizon.

{name Gamelib.FirstHit.Streak.chance}`FirstHit.Streak.chance` appends a target reward count to the arguments of `outcomes`. {name Gamelib.FirstHit.Streak.minimumDraws}`minimumDraws` takes carried misses, target count and required probability after the tables. It returns zero draws for a nonpositive rate and `none` for a rate above one. {name Gamelib.FirstHit.Streak.chance_one}`chance_one` gives a sufficient bound from forced rewards. A table with certain success can bring the minimum forward.

Compiled `chance` returns zero when the target exceeds the draw count and one when the target is zero. For one reward, {name Gamelib.FirstHit.Streak.chance_first}`chance_first` reduces the calculation to the remaining schedule. Once the cumulative hit probability reaches one, the calculation skips the remaining table weights. If every table allows a miss, the player can still miss on the last one. The next draw guarantees a reward. For larger targets, `chance` skips the state distribution when forced rewards suffice.

# Track individual drops across guaranteed draws
%%%
tag := "finite-record-guaranteed-drops"
%%%

A chest gives either a ruby or dust with equal probability. Dust counts as a miss. After one miss the next chest gives a ruby or a sapphire, each with probability 1/2. Both gems reset the miss counter. The inventory tracks sapphires and dust.

Import `Gamelib.Core.FirstHit.Rewards`.

```lean
namespace FiniteExamples.GemDrops
open Gamelib FirstHit.Streak

def gem (item : String) := item == "ruby" || item == "sapphire"
def ordinary : Distribution String := ⟨[("ruby",1),("dust",1)],by decide⟩
def guaranteed : Guaranteed gem :=
  ⟨⟨[("ruby",1),("sapphire",1)],by decide⟩,by decide⟩

#guard (Guaranteed.check gem ordinary).isNone
#guard (Guaranteed.check gem ⟨[("ruby",1),("dust",0)],by decide⟩).isSome

example (d : Distribution String) : (Guaranteed.check gem d).isSome ↔ d.probability gem = 1 :=
  Guaranteed.check_iff_probability gem d

structure Bag where
  sapphires : Nat
  dust : Nat
  deriving DecidableEq, Hashable

def add (bag : Bag) (item : String) : Bag :=
  ⟨bag.sapphires + (item == "sapphire").toNat, bag.dust + (item == "dust").toNat⟩

def drops := rewards gem [ordinary] guaranteed add ⟨0,0⟩ 0 2
#guard drops.probability (fun x => x.1.hits ≥ 1) == 1
#guard drops.probability (fun x => x.2.sapphires ≥ 1) == 1/4
#guard drops.probability (fun x => x.2.dust == 1 && x.1.misses == 0) == 1/2

-- The last chest gave dust. Resume with the guaranteed draw due.
def resumed := advanceRewards gem [ordinary] guaranteed add (⟨0,1⟩,⟨0,1⟩) 1
#guard resumed.probability (fun x => x.2 == ⟨1,1⟩) == 1/2
end FiniteExamples.GemDrops
```

A guaranteed gem does not guarantee a sapphire. {name Gamelib.FirstHit.Streak.Guaranteed.check}`Guaranteed.check` accepts a table exactly when every positive-weight item passes the hit test. A zero-weight miss is harmless. The check leaves weights and ticket order intact.

{name Gamelib.FirstHit.Streak.rewards}`FirstHit.Streak.rewards` passes every item to the recorder, including ordinary misses. Use a set for unique collectibles, counts for inventory or a list for an ordered history. Equal counter and inventory pairs merge after each draw. Keeping complete histories can make the number of states grow exponentially.

Derive `DecidableEq` and `Hashable` for the bag. A hash table merges equal pairs, but the result still stores every distinct pair. If only the counters matter, use `Streak.outcomes` to avoid building inventories.

{name Gamelib.FirstHit.Streak.advanceRewards}`advanceRewards` continues from observed counters and inventory. The recorder cannot change the draw odds. {name Gamelib.FirstHit.Streak.rewards_probability}`rewards_probability` proves agreement with the {ref "finite-reset-after-each-hit"}[counter model] for every event on the counters. Use {name Gamelib.FirstHit.Streak.rewards_preserves}`rewards_preserves` to prove an inventory rule by checking the initial bag and one update.

# Track ownership without storing every drop
%%%
tag := "finite-project-ownership"
%%%

In the {ref "finite-record-guaranteed-drops"}[gem chest example], the player wants to know whether any chest gave a sapphire. Keep the hit and miss counters and a single ownership flag. After twelve draws the full history has 4,096 possible values. The counters and flag together have 24.

Import `Gamelib.Core.FirstHit.Rewards`.

```lean
namespace FiniteExamples.Ownership
open Gamelib FirstHit.Streak

def gem (item : String) := item == "ruby" || item == "sapphire"
def ordinary : Distribution String := ⟨[("ruby",1),("dust",1)],by decide⟩
def guaranteed : Guaranteed gem :=
  ⟨⟨[("ruby",1),("sapphire",1)],by decide⟩,by decide⟩

def history (items : List String) (item : String) := item :: items
def owned (items : List String) := items.any (· == "sapphire")
def update (seen : Bool) (item : String) := seen || item == "sapphire"
def flag (n : Nat) := rewards gem [ordinary] guaranteed update false 0 n

#guard (rewards gem [ordinary] guaranteed history [] 0 12).entries.length == 4096
#guard (flag 12).entries.length == 24
#guard (flag 12).probability Prod.snd == 3719/4096

example (n : Nat) :
    (rewards gem [ordinary] guaranteed history [] 0 n).probability (fun x => owned x.2) =
      (flag n).probability Prod.snd := by
  unfold flag
  exact rewards_probability_project gem [ordinary] guaranteed history owned update
    (by intro xs a; unfold owned history update; rw [List.any_cons, Bool.or_comm]) [] 0 n Prod.snd
end FiniteExamples.Ownership
```

{name Gamelib.FirstHit.Streak.rewards_probability_project}`rewards_probability_project` asks for a one-item proof. Reading the flag after adding the item must agree with updating the previous flag directly. This proves equal probabilities for every draw count. The flag cannot tell you how many sapphires the player found. For a score that depends only on the flag and counters, use {name Gamelib.FirstHit.Streak.rewards_expectation_project}`rewards_expectation_project`.

If inventory changes the odds, {name Gamelib.FirstHit.Streak.RewardPolicy.outcomes_probability_project}`RewardPolicy.outcomes_probability_project` also requires both policies to select the same table for every corresponding inventory and counter state. The initial miss counts must agree after each policy applies its limit. Use {name Gamelib.FirstHit.Streak.RewardPolicy.outcomes_expectation_project}`RewardPolicy.outcomes_expectation_project` for scores. The {ref "finite-inventory-odds"}[next example] changes the ordinary odds after a ruby, so tracking only sapphire ownership would lose information needed for the next draw.

# Change drop rates after collecting an item
%%%
tag := "finite-inventory-odds"
%%%

A player collects a ruby first and a sapphire second. An ordinary chest gives the next gem with probability 1/2 before the ruby and 1/4 afterward. A miss gives dust. The next chest after dust always gives the next gem. Once the player owns both gems, further gem drops give sapphires.

Import `Gamelib.Core.FirstHit.Rewards`.

```lean
namespace FiniteExamples.Collection
open Gamelib FirstHit.Streak

def gem (item : String) := item == "ruby" || item == "sapphire"

def chests : RewardPolicy gem (List String) where
  limit := 1
  ordinary bag _ :=
    if "ruby" ∈ bag then ⟨[("sapphire",1),("dust",3)],by decide⟩
    else ⟨[("ruby",1),("dust",1)],by decide⟩
  forced bag :=
    if "ruby" ∈ bag then ⟨.certain "sapphire",by decide⟩
    else ⟨.certain "ruby",by decide⟩
  record bag item := if gem item then bag.insert item else bag

#guard (chests.outcomes [] 0 2).probability (fun x => x.2.length == 2) == 1/8
#guard (chests.outcomes ["ruby"] 1 1).probability (fun x => "sapphire" ∈ x.2) == 1
#guard (chests.outcomes [] 0 4).probability (fun x => x.2.length == 2) == 1

example (n : Nat) :
    (chests.outcomes [] 0 (2*n)).probability (fun x => n ≤ x.1.hits) = 1 := by
  apply chests.chance_one
  change n * (1+1) ≤ min 0 1 + 2*n
  omega
end FiniteExamples.Collection
```

{name Gamelib.FirstHit.Streak.RewardPolicy.outcomes}`RewardPolicy.outcomes` selects both tables from the inventory before the draw. The ordinary table also receives the current miss count. A zero limit skips ordinary draws. Equal pairs merge after each draw.

{name Gamelib.FirstHit.Streak.RewardPolicy.chance_one}`RewardPolicy.chance_one` counts hits, including duplicates. To prove a rule about the collection itself, use {name Gamelib.FirstHit.Streak.RewardPolicy.preserves}`RewardPolicy.preserves` to check the starting inventory and every positive-weight item in each selected table.

# Stop when a collection is complete
%%%
tag := "finite-stop-collection"
%%%

Each chest has a 1/2 chance to give the next missing gem. After a miss the next chest always gives it. The player stops after collecting two gems or opening four chests. How many chests does the player open on average?

Import `Gamelib.Core.FirstHit.Rewards`, `Gamelib.Core.FirstHit.Reach`.

```lean
namespace FiniteExamples.StopChests
open Gamelib FirstHit.Streak

def chests : RewardPolicy id Nat where
  limit := 1
  ordinary _ _ := ⟨[(true,1),(false,1)],by decide⟩
  forced _ := ⟨.certain true,by decide⟩
  record count found := count + found.toNat

def start : FirstHit.Streak × Nat := (⟨0,0⟩,0)
def completeBag (x : FirstHit.Streak × Nat) := decide (x.2 ≥ 2)
def result := FirstHit.runUntil chests.step completeBag start 4

#guard result.expectation (fun x => x.1) == 3
#guard FirstHit.expectedSteps chests.step completeBag start 4 == 3
#guard FirstHit.expectedSteps chests.step completeBag start 3 == 11/4
#guard FirstHit.expectedSteps chests.step completeBag start 0 == 0
#guard (List.range 5).map (FirstHit.atStep chests.step completeBag start) ==
  [0,0,1/4,1/2,1/4]
#guard FirstHit.reached chests.step completeBag start 3 == 3/4
#guard result.probability (fun x => x.1 == 4 && completeBag x.2) == 1/4
#guard FirstHit.minimumDeadline chests.step completeBag start (3/4) 4 == some 3
#guard FirstHit.minimumDeadline chests.step completeBag start 1 3 == none
-- With no guaranteed draw, a 1/100 chance per attempt first reaches
-- a cumulative probability of at least 1/2 on attempt 69.
def rare (_ : Bool) : Distribution Bool := ⟨[(true,1),(false,99)],by decide⟩
#guard FirstHit.minimumDeadline rare id false (1/2) 1000 == some 69
#guard FirstHit.reached rare id false 69 == 1 - (99/100 : Rat)^69
end FiniteExamples.StopChests
```

{name Gamelib.FirstHit.runUntil}`FirstHit.runUntil` takes a weighted transition and a goal test. It returns elapsed steps and the state where each run stopped. The starting state counts as step zero. At the deadline, test the returned state to distinguish success from timeout. The mean includes time spent on unsuccessful runs.

{name Gamelib.FirstHit.reached}`FirstHit.reached` counts a visit even if a later transition would consume the gems. {name Gamelib.FirstHit.minimumDeadline}`FirstHit.minimumDeadline` finds the first step where this probability reaches the requested rate. A result of `none` rules out every step through the supplied cap. {name Gamelib.Chain.within_eq_reached}`Chain.within_eq_reached` proves agreement with the Markov chain deadline calculation.

Use {name Gamelib.FirstHit.expectedSteps}`FirstHit.expectedSteps` to estimate how many chests players open. With a limit of three, the mean is 11/4. A quarter of players still need the fourth chest, so raising the limit to four adds 1/4 to the mean. The compiled calculation stops once every run has succeeded. See {name Gamelib.FirstHit.expectedSteps_succ}`expectedSteps_succ` for the cost of one more attempt.

Half the players finish on chest three. Three quarters finish by then. Use {name Gamelib.FirstHit.atStep}`FirstHit.atStep` for the first figure and `reached` for the second. A timeout contributes zero to both. If the starting state already meets the goal, all the first hits occur at step zero. {name Gamelib.FirstHit.sum_atStep}`FirstHit.sum_atStep` proves that summing the individual probabilities through a deadline gives the cumulative probability.

For long deadlines, use `reached` when you only need the probability. Compiled code merges all successful runs into one outcome. For a positive step, `atStep` takes the difference between consecutive cumulative probabilities and reuses the distribution from the earlier step. `minimumDeadline` advances the remaining states once per step and stops at the first qualifying probability. The cost still depends on how many distinct unfinished states remain and the size of the exact weights.

Compiled `minimumDeadline` and `expectedSteps` compare the ordered states and weights of unfinished runs, with all successful runs grouped together. If the same distribution recurs, no additional runs can succeed. The search returns `none` for an unmet threshold. The mean adds the remaining step count times the probability of still waiting. Equal success probabilities alone do not establish a cycle. A delayed reward can follow several steps with no wins.

# Stop at the first key pickup
%%%
tag := "finite-first-key"
%%%

Each search has a 1/2 chance to find a key. On the next turn the player spends it. To measure the wait for the first key, drop the turn counter and keep a flag that stays true after pickup.

Import `Gamelib.Core.FirstHit.Reach`.

```lean
namespace FiniteExamples.FirstKey
open Gamelib FirstHit

def searchKey : Distribution Bool := ⟨[(true,1),(false,1)],by decide⟩

def play (s : Nat × Bool) : Distribution (Nat × Bool) :=
  if s.2 then .certain (s.1+1,false)
  else searchKey.map fun found => (s.1+1,found)

def seen (found : Bool) : Distribution Bool :=
  if found then .certain true else searchKey

def holds (s : Nat × Bool) := s.2

theorem waiting (s : Nat × Bool) (h : holds s = false) (score : Bool → Rat) :
    (play s).expectation (fun x => score (holds x)) = (seen (holds s)).expectation score := by
  change s.2 = false at h
  simp [play, seen, holds, h, Distribution.expectation_map]

example (n : Nat) :
    reached play holds (0,false) n = reached seen id false n :=
  reached_project play holds holds seen id (fun _ => rfl) waiting (0,false) n

#guard reached seen id false 2 == 3/4
#guard atStep seen id false 2 == 1/4
#guard expectedSteps seen id false 2 == 3/2
#guard minimumDeadline seen id false (3/4) 2 == some 2
#guard ((Distribution.certain (0,false)).evolve play 2).probability holds == 1/4
end FiniteExamples.FirstKey
```

By turn two, 3/4 of players have found a key. Only 1/4 still hold one. {name Gamelib.FirstHit.reached_project}`reached_project` requires both models to recognize the same goal. The proof of `waiting` compares transitions only while the key is missing. After pickup both stopped runs have already finished.

Use {name Gamelib.FirstHit.atStep_project}`atStep_project` for a particular first pickup time, {name Gamelib.FirstHit.expectedSteps_project}`expectedSteps_project` for the capped mean and {name Gamelib.FirstHit.minimumDeadline_project}`minimumDeadline_project` for the earliest qualifying deadline. {name Gamelib.FirstHit.runUntil_probability_project}`runUntil_probability_project` and {name Gamelib.FirstHit.runUntil_expectation_project}`runUntil_expectation_project` cover events and scores that use both elapsed time and the summarized state at the stop.

# Find the earliest attempt for a target probability
%%%
tag := "finite-find-the-earliest-attempt-for-a-target-probability"
%%%

A key has a 1/4 chance on the first attempt. The second attempt can only drop a map. The third gives another 1/2 chance at the key. The cumulative probability stays at 1/4 through attempt two, then rises to 5/8.

Import `Gamelib.Core.FirstHit.Schedule`, `Gamelib.Core.Probability.Expectation`.

```lean
namespace FiniteExamples.FindTheEarliestAttemptForATargetProbability
open Gamelib

def key (item : String) := item == "key"
def chests : List (Distribution String) :=
  [⟨[("key",1),("map",3)],by decide⟩,
   .certain "map",
   ⟨[("key",1),("coin",1)],by decide⟩]

#guard FirstHit.firstAtLeast key chests (1/4) == some 1
#guard FirstHit.firstAbove key chests (1/4) == some 3
#guard FirstHit.firstAtLeast key chests (5/8) == some 3
#guard FirstHit.firstAbove key chests (5/8) == none
#guard FirstHit.firstAtLeast key chests (9/10) == none
#guard FirstHit.firstAtLeast key chests 0 == some 0
end FiniteExamples.FindTheEarliestAttemptForATargetProbability
```

Use `firstAtLeast` for an inclusive target and `firstAbove` for a strict one. Both compare exact rational thresholds, starting at attempt zero with probability zero. Targets outside the unit interval follow the same comparisons. Negative targets pass immediately and targets above one never pass. The scan updates the total weight and the weight of all misses once per visited table. It stops at the first passing attempt.

`firstAtLeast_spec` and `firstAbove_spec` prove minimality on success. A result of `none` rules out every deadline, including deadlines beyond the schedule. `probabilityBy_mono` proves that allowing more attempts cannot reduce the probability. By `firstAtLeast_one`, a target of one gives exactly the same deadline as `guarantee`.

# Budget for a sequence of attempts
%%%
tag := "finite-budget-for-a-sequence-of-attempts"
%%%

The first chest costs two keys. The second is free after a miss. The third costs five keys and guarantees a map. With two keys the player can try twice. Six keys give the same chance of success because the third chest requires five more keys.

Import `Gamelib.Core.FirstHit.Budget`.

```lean
namespace FiniteExamples.BudgetForASequenceOfAttempts
open Gamelib

def found (item : String) := item == "map"
def route : List (FirstHit.Attempt String) :=
  [⟨2,⟨[("map",1),("coin",3)],by decide⟩⟩,
   ⟨0,⟨[("map",1),("coin",1)],by decide⟩⟩,
   ⟨5,.certain "map"⟩]

#guard FirstHit.affordable route 2 == 2
#guard FirstHit.probabilityWithin found route 6 == 5/8
#guard FirstHit.minimumBudget found route (5/8) == some 2
#guard FirstHit.minimumBudget found route (3/4) == some 7
#guard FirstHit.expectedSpend found route 7 == 31/8
#guard (FirstHit.spending found route 2).entries ==
  [((some 1,2),2),((some 2,2),3),((none,2),3)]
end FiniteExamples.BudgetForASequenceOfAttempts
```

For {ref "economy-fund-repeated-attempts-with-several-resources"}[multiple resources and refunds], use `FirstHit.StockAttempt`. Here each attempt charges a nonnegative integer cost in one resource before the draw. The player stops at the first success, the first unaffordable attempt or the end of the list. A missed draw adds no resources. A free attempt can follow a zero balance. The player cannot skip an unaffordable step to reach a later free one.

`minimumBudget` returns the smallest starting balance that reaches the target probability. A result of `none` rules out every budget. `minimumBudget_iff` proves that a balance covers this minimum exactly when `probabilityWithin` reaches the target.

`spending` gives the joint distribution of the first successful attempt and actual cost. An outcome of `(none,2)` means that the player spent two keys without finding a map. With seven keys available, only the 3/8 of runs that miss twice pay for the third chest. The expected cost is 2 + 5 × 3/8 = 31/8 keys. `spending_bound` proves that no entry exceeds the budget. `spending_probability` proves that the success probability agrees with `probabilityWithin`.

# Budget for several rewards after odds reset
%%%
tag := "finite-budget-for-several-rewards-after-odds-reset"
%%%

A player needs two map fragments. Each chest costs two keys and has a one-half chance of giving a fragment. After a miss, three more keys guarantee the fragment. Each success resets the schedule.

Import `Gamelib.Core.FirstHit.Completion`.

```lean
namespace FiniteExamples.BudgetForSeveralRewardsAfterOddsReset
open Gamelib

def chest : Distribution Bool := ⟨[(true,1),(false,1)],by decide⟩
def fragment : List (FirstHit.Attempt Bool) := [⟨2,chest⟩,⟨3,.certain true⟩]
def both := FirstHit.completionCosts id [fragment,fragment]

#guard both.chanceWithin 4 == 1/4
#guard both.chanceWithin 7 == 3/4
#guard both.minimumCost (1/2) == some 7
#guard both.minimumCost 1 == some 10

def oneChance := FirstHit.completionCosts id [fragment,[⟨2,chest⟩]]
#guard oneChance.chanceWithin 100 == 1/2
#guard oneChance.minimumCost (3/4) == none
end FiniteExamples.BudgetForSeveralRewardsAfterOddsReset
```

Two immediate hits cost four keys. One miss costs seven keys in total, regardless of which chest misses. Missing once on each fragment costs ten keys. In `oneChance`, the second fragment has no retry, so extra keys cannot raise the completion probability above one half.

Pass one schedule per required success. Use `List.replicate n fragment` for identical resets. Each stage starts independently of the previous outcomes. Within a stage, each attempt's table applies after all previous attempts missed. For different hit rules, combine individual `FirstHit.hitCost` distributions with `Distribution.plusCost`.

A `some n` outcome records the total cost to finish. A `none` outcome retains the probability that a stage runs out of attempts. Use {ref "finite-budget-for-a-sequence-of-attempts"}[spending] to measure what a player pays on failed attempts within one stage. An empty list of stages finishes for free. An empty required stage makes completion impossible.

`chanceWithin_plusCost` proves that a first stage costing `n` leaves the remaining stages a budget of `budget - n`. Failed and unaffordable outcomes contribute zero. The calculation merges equal total costs after each stage. The number of distinct costs can still grow rapidly if stages have different prices.

`minimumCost_spec` proves that the returned budget is the least one meeting the target. A nonpositive target needs zero keys. A result of `none` rules out every budget. `completionCosts_single` proves agreement with `FirstHit.probabilityWithin` for a single stage.

# Change the next attempt after a draw
%%%
tag := "finite-change-the-next-attempt-after-a-draw"
%%%

An expedition needs a map. The first search costs two keys and finds either a clue or a locked box. A clue leads to the map for one more key. Opening the box costs three keys. Half the boxes contain the map. The others contain a voucher for a free final search.

Import `Gamelib.Simulation.AttemptPlan.Basic`.

```lean
namespace FiniteExamples.ChangeTheNextAttemptAfterADraw
open Gamelib

inductive Search where
  | start | clue | box | voucher | map
  deriving DecidableEq, Repr, Hashable

def expedition : AttemptPlan Search where
  goal := (· == .map)
  next
    | .start => some ⟨2,⟨[(.clue,1),(.box,1)],by decide⟩⟩
    | .clue => some ⟨1,.certain .map⟩
    | .box => some ⟨3,⟨[(.map,1),(.voucher,1)],by decide⟩⟩
    | .voucher => some ⟨0,.certain .map⟩
    | .map => none

def costs := expedition.completionCosts .start 3
#guard costs.minimumCost (1/2) == some 3
#guard costs.minimumCost 1 == some 5
#guard (expedition.completionCosts .start 2).chanceWithin 5 == 3/4

def runs := expedition.outcomes .start 4 3
#guard runs.expectation (fun r => r.spent) == 5/2
#guard runs.probability (fun r =>
  expedition.stopReason 4 3 r == some (.insufficient 3)) == 1/2
end FiniteExamples.ChangeTheNextAttemptAfterADraw
```

With four keys, half the players follow the clue and spend three. The rest spend two and cannot afford the box. The mean spend is 5/2 keys. Five keys guarantee the map in three attempts. The voucher still consumes an attempt, so two attempts leave a one-quarter chance of failure even with unlimited keys.

Use `AttemptPlan` when the next price or distribution depends on the current state. Include any relevant history in that state, such as the number of consecutive misses. Each transition charges a nonnegative price before the draw. Use {ref "finite-choose-a-draw-using-the-remaining-budget"}[a policy] when the next choice depends on available funds. For {ref "finite-budget-for-several-rewards-after-odds-reset"}[independent resets], a list of schedules suffices.

`outcomes` records the final state, actual spending and number of attempts. Call `stopReason` with the same budget and limit. It checks success first, then the attempt limit, then whether another attempt exists and whether it is affordable. `.insufficient` reports the next price. `none` means play can continue. `outcomes_spec` proves every final record has a stop reason and stays within both bounds.

`completionCosts` computes one table for a fixed attempt limit. `completionCosts_probability` proves that `chanceWithin` gives the same success probability as running `outcomes` with that budget. Equal records merge after each transition. The state space can still grow quickly when recorded histories differ.

# Choose a draw using the remaining budget
%%%
tag := "finite-choose-a-draw-using-the-remaining-budget"
%%%

A player searches for a map twice. A search costs one key and succeeds half the time. On the last attempt, the player buys a guaranteed map if exactly two keys remain. With more keys, the player saves them for the next expedition and tries the cheaper search again.

Import `Gamelib.Simulation.AttemptPlan.Basic`.

```lean
namespace FiniteExamples.ChooseADrawUsingTheRemainingBudget
open Gamelib

def search : AttemptPolicy Bool where
  goal := id
  choose _ funds remaining :=
    if remaining == 1 && funds == 2 then some ⟨2,.certain true⟩
    else some ⟨1,⟨[(false,1),(true,1)],by decide⟩⟩

#guard search.successChance false 3 2 == 1
#guard search.successChance false 4 2 == 3/4
#guard search.minimumBudget false 2 4 1 == some 3
#guard search.minimumBudget false 2 2 1 == none
#guard (search.outcomes false 3 2).expectation (fun r => r.spent) == 2
end FiniteExamples.ChooseADrawUsingTheRemainingBudget
```

After a miss with three starting keys, two remain and the player buys the map. With four starting keys, three remain and the player risks another miss. A larger budget can lower this policy’s success probability.

`choose` receives the current state, unspent funds and attempts remaining, including the current one. Return `none` to stop with `.exhausted`. An unaffordable choice stops immediately with `.insufficient`. A free draw uses one attempt. `outcomes_spec` proves that every returned record respects both limits and has a stop reason. `successChance_step` relates the success probability to the weighted chances after paying for the selected draw.

`minimumBudget start limit cap target` checks budgets from zero through the inclusive cap. `minimumBudget_spec` proves that a returned budget is the smallest passing one. A result of `none` excludes budgets only through the cap. To compare all available choices, {ref "finite-choose-the-best-draw-after-each-result"}[optimize a menu of draws].

Use `AttemptPlan.toPolicy` for a {ref "finite-change-the-next-attempt-after-a-draw"}[state-only plan]. It preserves the full outcome distribution. For repeated budget queries on such a plan, compute its completion table once and use `Distribution.minimumCost`.

# Replay a policy from a seed
%%%
tag := "finite-replay-a-policy-from-a-seed"
%%%

A chest costs two coins. After a miss, a second chest costs three coins and raises the chance of a prize from 1/4 to 2/3. The generator produces four possible values per word. The first draw uses one word, and each attempt to generate a ticket for the second chest uses two.

Import `Gamelib.Simulation.AttemptReplay`.

```lean
namespace FiniteExamples.ReplayAPolicyFromASeed
open Gamelib

inductive Stage where
  | opening | retry | prize | closed
  deriving DecidableEq, Repr, Hashable
open Stage

def chest : AttemptPlan Stage where
  goal := (· == prize)
  next
    | opening => some ⟨2,⟨[(prize,1),(retry,3)],by decide⟩⟩
    | retry => some ⟨3,⟨[(prize,4),(closed,2)],by decide⟩⟩
    | _ => none

def stream : TicketSource Nat 4 where
  next i := (([3,3,3,1,2] : List (Fin 4))[i]?.getD 0,i+1)

def play (fuel budget : Nat) :=
  chest.toPolicy.replay stream fuel budget 3 0 opening

#guard (play 2 5).last == ⟨prize,5,2⟩
#guard (play 2 5).reason == some .success
#guard (play 2 5).trace.consumed == 5
#guard (chest.outcomes opening 5 3).probability (· == (play 2 5).last) == 1/2

#guard (play 2 4).reason == some (.insufficient 3)
#guard (play 2 4).trace.state == 1
#guard (play 1 5).reason == none
#guard (play 1 5).last == ⟨retry,2,1⟩
#guard (play 1 5).trace.status == .exhausted 2
#guard (play 1 5).trace.state == 3

def resumed := chest.toPolicy.resume stream 1 5 3 (play 1 5)
#guard resumed == play 2 5
#guard resumed.trace.rows.map TicketSource.Row.used == [1,4]

#guard (chest.toPolicy.checkedResume stream 1 1 5 3 0 opening (play 1 5)).toOption == some resumed

-- The same first draw can stop for a different reason under a new draw limit.
private def checkResult1 : Bool :=
  match chest.toPolicy.checkedResume stream 2 1 4 1 0 opening (play 2 4) with
    | .error (.reason (some .limit) (some (.insufficient 3))) => true
    | _ => false
#guard checkResult1
end FiniteExamples.ReplayAPolicyFromASeed
```

Pass the source, attempts to generate each ticket, spending budget, draw limit, initial generator state and starting game state to `AttemptPolicy.replay`. Use `toPolicy` for a state-only plan. The policy sees the new state, remaining balance and remaining draws after each accepted ticket. Each trace row includes the cumulative spending and draw count.

The first word selects a miss. With four coins, the policy stops before generating a second ticket. With five coins, the generator tries the pair `[3,3]`. Its value 15 falls outside the complete blocks of six. With one attempt per ticket the source stops there. With two attempts the next pair `[1,2]` selects ticket zero and awards the prize. Only the accepted draw costs three coins.

Check `reason` for success, a draw limit, no available offer or insufficient funds. A source failure leaves `reason` empty and sets `trace.status` to `.exhausted` or `.tooLarge`. A completed trace can still end without a prize.

To resume, pass the source, additional attempts per ticket, original spending budget, original draw limit and saved replay. The example resumes at generator state 3 with two coins already spent. It pays three more coins once the retry succeeds. The second row counts all four words, including the rejected pair. A completed run or a `.tooLarge` failure stays unchanged.

`resume_replay` proves equality with a fresh run using the larger attempt budget. Use `resume` for a replay already known to match the current rules.

For a saved game, `checkedResume` runs the policy from the initial seed and starting state before continuing. Supply the original attempt budget followed by the increment. It compares the full draw trace, the final record and the stop reason, in that order. With four coins and a limit of three draws, the player cannot pay for the second chest. Changing the limit to one leaves the draw and spending unchanged but triggers the limit first.

`checkedResume_ok_iff` and `checkedResume_ok_iff` prove that an accepted save matches the reconstructed run and the returned result matches a fresh run with the larger budget. A match covers this recording only. Changes to branches the recording never visits can go undetected.

`replay_possible` proves that every completed record has positive probability under `outcomes`. Here the chance of winning on the second draw is `3/4 * 2/3 = 1/2`. The theorem concerns reachability. Frequencies over seeds depend on the generator. `replay_spec` also checks the paid prefix and final generator state when sampling stops early.

# Find a policy change on an unrecorded branch
%%%
tag := "finite-find-a-policy-change-on-an-unrecorded-branch"
%%%

A patch raises the retry price from two coins to three. A saved run that won on the first draw never sees this change. To check all possible branches, supply the spending budget, draw limit and starting state to `firstChange`.

Import `Gamelib.Verification.AttemptPatch.Search`.

```lean
namespace FiniteExamples.FindAPolicyChangeOnAnUnrecordedBranch
open Gamelib

inductive Stage where
  | opening | retry | prize
  deriving DecidableEq, Hashable, Repr
open Stage

def chest (price : Nat) : AttemptPolicy Stage where
  goal := (· == prize)
  choose s _ _ := match s with
    | opening => some ⟨1,⟨[(prize,2),(retry,1)],by decide⟩⟩
    | retry => some ⟨price,.certain prize⟩
    | prize => none

def live := chest 2
def patch := chest 3

#guard live.firstChange patch 4 2 opening ==
  some ⟨[2],⟨retry,1,1⟩,.cost 2 3⟩
#guard live.firstChange patch 3 2 opening ==
  some ⟨[2],⟨retry,1,1⟩,.stop none (some (.insufficient 3))⟩
#guard live.firstChange patch 4 1 opening == none
#guard live.exposureChance patch 4 2 opening == 1/3
#guard live.exposureChance patch 4 1 opening == 0
#guard (live.exposure patch 4 2 opening).rates ==
  [(none,2/3),(some (⟨retry,1,1⟩,.cost 2 3),1/3)]
#guard live.followTickets 4 2 opening [2] == some ⟨retry,1,1⟩
#guard patch.followTickets 4 2 opening [2] == some ⟨retry,1,1⟩
#guard live.followTickets 4 2 opening [2,0] == some ⟨prize,3,2⟩
#guard live.followTickets 4 2 opening [0,2] == none
end FiniteExamples.FindAPolicyChangeOnAnUnrecordedBranch
```

`followTickets` reads the log from left to right. The log `[2,0]` wins on the second draw. The log `[0,2]` fails because the first draw already won. Use `followTickets_snoc` to reason about one more draw after a known prefix.

Tickets zero and one win immediately. Ticket two leads to a retry after spending one coin. With four coins the two prices are both affordable. With three coins the patch stops the run. With only one draw allowed, the limit takes effect before either retry price matters.

With two draws and four coins, `exposure` assigns `2/3` to runs that see no change and `1/3` to the retry price change. Each run counts once, at its first changed offer. If a single ticket changes in the opening table, `exposureChance` is `1` because every run reaches that table before drawing a ticket.

`exposureChance_eq_zero_iff` proves that the chance is zero exactly when `firstChange` returns `none`. The proof uses `Distribution.expectation_eq_zero_iff_draw`. A nonnegative score has mean zero exactly when every drawable outcome scores zero. Rows with zero weight cannot expose a change.

The witness lists the tickets *before* the changed offer. An empty list means the opening offer differs. `changeAt` compares stop reasons first, then prices, then the first ticket whose result differs. In a stop difference, `none` means that side still offers a draw. In a ticket difference, `none` means the ticket falls outside that table. Row reordering can change ticket mappings even when probabilities stay equal.

`firstChange_some` proves that the ticket list reaches the same record on both versions and no shorter list exposes a difference. `firstChange_eq_none_iff` covers all ticket logs from this start, budget and limit. It does not constrain other starting conditions or the game's random generator.

The search visits records in order of draw count. `Distribution.ticketStarts` supplies one ticket per positive-weight row. `distinctFirstBy` keeps the first path to each combination of state, spending and attempt count. The number of reachable records can still grow with the draw limit.

# Resume a save across a policy patch
%%%
tag := "finite-resume-a-save-across-a-policy-patch"
%%%

Splitting the two coin tickets across two rows preserves their order. The patch also removes a zero-weight row. A source that emits one bit at a time needs two bits per attempt to select from three tickets.

Import `Gamelib.Verification.AttemptPatch.Replay`.

```lean
namespace FiniteExamples.ResumeASaveAcrossAPolicyPatch
open Gamelib

def chest (table : Distribution String) : AttemptPolicy String where
  goal := (· == "gem")
  choose _ _ _ := some ⟨1,table⟩

def live := chest ⟨[("coin",2),("map",0),("gem",1)],by decide⟩
def patch := chest ⟨[("coin",1),("coin",1),("gem",1)],by decide⟩

def bits : TicketSource Nat 2 where
  next n := (⟨n%2,by omega⟩,n/2)

#guard live.firstChange patch 2 2 "start" == none

def saved := live.replay bits 1 2 2 7 "start"
#guard saved.trace.status == .exhausted 2
#guard saved.trace.state == 1
#guard patch.resume bits 1 2 2 saved == live.replay bits 2 2 2 7 "start"

example (clean : live.firstChange patch 2 2 "start" = none) (seed fuel : Nat) :
    live.replay bits fuel 2 2 seed "start" = patch.replay bits fuel 2 2 seed "start" :=
  live.replay_eq_of_no_change patch 2 2 clean bits fuel seed
end FiniteExamples.ResumeASaveAcrossAPolicyPatch
```

The first pair of bits from seed 7 gives 3, outside the accepted range. The source stops at seed 1. The patch resumes the interrupted draw with one extra attempt. The replay includes the two rejected bits in the first row's consumption.

`replay_eq_of_no_change` covers every seed and attempt budget for the same generator. It preserves rewards, spending, ticket numbers, word counts, stop reasons and the final generator state. It also covers failures to generate a ticket. The proof uses `TicketSource.run_single_congr` to show that equal ticket mappings preserve each draw.

`resume_of_no_change` applies to a save produced by the original policy. If the save may have changed, use `checkedResume`. The theorem `checkedResume_eq_of_no_change` guarantees the same diagnostic or resumed result under both policies, even for an inconsistent save. These guarantees require the same starting state, spending budget and draw limit used in the comparison.

# Compare save upgrade paths
%%%
tag := "finite-compare-save-upgrade-paths"
%%%

A player has missed six draws in a row. Version 2 keeps the miss count. Version 3 grants a guaranteed reward after five misses. Compare upgrading directly from version 1 to version 3 with saving in version 2 first.

Import `Gamelib.Verification.Save.Chain`.

```lean
namespace FiniteExamples.CompareSaveUpgradePaths
open Gamelib

def counts : SaveCodec Nat Nat := ⟨id,some⟩
def bonus : SaveCodec Bool Bool := ⟨id,some⟩
def keep : Migration Nat Unit Unit Nat Unit Unit :=
  ⟨some,List.singleton,List.singleton,(· == ·)⟩
def grant : Migration Nat Unit Unit Bool Unit Unit :=
  ⟨fun n => some (5 ≤ n),List.singleton,List.singleton,fun n flag => flag == decide (5 ≤ n)⟩

def direct := (keep.thenUpgrade grant).convertSave counts bonus
def staged (middle : SaveCodec Nat Nat) (n : Nat) :=
  (keep.convertSave counts middle n).bind (grant.convertSave middle bonus)

#guard direct 6 == some true
#guard staged counts 6 == some true
#guard staged ⟨fun n => min n 4,some⟩ 6 == some false
#guard staged ⟨id,fun n => if n ≤ 4 then some n else none⟩ 6 == none

example (n : Nat) : direct n = staged counts n := by
  apply keep.convertSave_chain grant counts counts bonus
  simp [counts]
end FiniteExamples.CompareSaveUpgradePaths
```

Both routes run the same loaders. Only the staged route writes and reads a version 2 record. Capping the stored count at four loses the reward. Rejecting counts above four stops conversion.

`Migration.convertSave_chain` requires the intermediate codec to restore the state reached from the supplied record. The proof above covers every miss count for `counts`. Use `Migration.resume_converted_chain` to check later play when both upgrades are compatible and the initial states align.

# Choose the best draw after each result
%%%
tag := "finite-choose-the-best-draw-after-each-result"
%%%

A map costs four keys. Searching costs one key and finds the map half the time. A miss gives the player a clue that reduces the purchase price to one key. With two attempts, the player can guarantee a map for at most two keys.

Import `Gamelib.Simulation.AttemptMenu.Budget`, `Gamelib.Simulation.AttemptMenu.Frontier`.

```lean
namespace FiniteExamples.ChooseTheBestDrawAfterEachResult
open Gamelib

inductive State where
  | start | clue | map
  deriving DecidableEq, Hashable

inductive Action where
  | search | buy
  deriving DecidableEq

def expedition : AttemptMenu State Action where
  goal := (· == .map)
  actions _ := [.search,.buy]
  draw s a := match a with
    | .search => ⟨1,⟨[(.map,1),(.clue,1)],by decide⟩⟩
    | .buy => ⟨if s == .clue then 1 else 4,.certain .map⟩

def buyFirst : AttemptMenu State Action := { expedition with actions := fun _ => [.buy,.search] }

#guard expedition.best .start 4 2 == ⟨some .search,1⟩
#guard buyFirst.best .start 4 2 == ⟨some .buy,1⟩
#guard expedition.policy.expectedSpend .start 4 2 == 3/2
#guard buyFirst.policy.expectedSpend .start 4 2 == 4
#guard expedition.best .start 2 2 == ⟨some .search,1⟩
#guard expedition.best .clue 1 1 == ⟨some .buy,1⟩
#guard expedition.minimumBudget .start 2 4 1 == some 2
#guard expedition.minimumBudget .start 1 4 1 == some 4
#guard expedition.policy.expectedSpend .start 2 2 == 3/2
#guard expedition.budgetCurve .start 1 4 == [(0,0),(1,1/2),(4,1)]
#guard expedition.budgetCurve .start 2 4 == [(0,0),(1,1/2),(2,1)]
#guard expedition.resourceFrontier .start 4 4 1 == [(1,4),(2,2)]
#guard expedition.resourceFrontier .start 4 1 1 == []
end FiniteExamples.ChooseTheBestDrawAfterEachResult
```

`best state budget attempts` returns the next action and the maximum success probability. `policy` makes a fresh decision after each draw. It stops at the goal, when the attempt limit runs out or when every affordable option has zero success probability. On a positive tie, the first listed action wins.

With four coins and two attempts, either opening guarantees the map. Searching first costs one coin plus another coin half the time. Buying first costs four coins every time. `best_choice_eq_find` proves that the menu takes the first action with the highest positive success probability.

`best_choice` proves that each selected action is available and affordable. `policy_successChance` proves that running the policy achieves the reported probability. `best_optimal` bounds every {ref "finite-choose-a-draw-using-the-remaining-budget"}[policy] with the same goal that stops or uses a listed draw at each decision.

`minimumBudget start limit cap target` searches budgets from zero through the inclusive cap. Extra funds preserve every affordable choice, so `best_mono` allows binary search. `minimumBudget_spec` proves that no allowed policy can achieve the target with less money. If the search returns `none`, no allowed policy meets the target within the cap.

`best` evaluates each affordable action and its successor branches recursively. It needs no list of states. `minimumBudget` keeps the decisions of each tested budget in a table. For your own searches, use {ref "finite-reuse-decisions-across-repeated-draws"}[cached decisions] when different paths reach the same situation.

# Find budgets that improve success
%%%
tag := "finite-find-budgets-that-improve-success"
%%%

Read each pair from `budgetCurve start limit cap` as a budget and its maximum success probability. In the map example above, with one attempt the second and third keys buy no improvement. The fourth key guarantees success. With two attempts the guarantee starts at two keys. The last probability holds through the inclusive cap.

`budgetCurve_spec` proves the list starts at zero and contains every strict increase in budget order. `budgetCurve_minimum` proves each budget is the least that attains its probability. Changes in the chosen action or expected spending alone do not add rows.

The search compares endpoint probabilities and skips intervals where they agree. Each tested budget uses a fresh decision cache. If every key improves success, the search visits every budget. For one target, use `minimumBudget`.

For other functions on natural numbers, `Threshold.changePoints` uses the same search. Its guarantee requires equal endpoints to imply a constant value throughout the interval. A reward that rises and later returns to its initial value can hide changes from this search.

See the example in {ref "finite-choose-the-best-draw-after-each-result"}[Choose the best draw after each result].

# Find the fewest attempts at a fixed budget
%%%
tag := "finite-find-the-fewest-attempts-at-a-fixed-budget"
%%%

Each free draw succeeds half the time. The chance of missing all four draws is 1/16. Four attempts therefore suffice for a 15/16 target. Three attempts give only 7/8.

Import `Gamelib.Simulation.AttemptMenu.Budget`, `Gamelib.Simulation.AttemptMenu.Frontier`.

```lean
namespace FiniteExamples.FindTheFewestAttemptsAtAFixedBudget
open Gamelib

def freeDraw : AttemptMenu Bool Unit where
  goal := id
  actions _ := [()]
  draw _ _ := ⟨0,⟨[(true,1),(false,1)],by decide⟩⟩

#guard freeDraw.reaches false 0 4 (15/16)
#guard !freeDraw.reaches false 0 (10^12) (3/2)
#guard freeDraw.minimumAttempts false 0 (10^12) (3/2) == none
#guard freeDraw.minimumAttempts false 0 3 (15/16) == none
#guard freeDraw.minimumAttempts false 0 (10^12) (15/16) == some 4
#guard freeDraw.resourceFrontier false (10^12) 10 (15/16) == [(4,0)]
end FiniteExamples.FindTheFewestAttemptsAtAFixedBudget
```

Use `reaches` to check a fixed budget and attempt limit. A nonpositive target always passes. A target above one always fails. The function skips the decision tree in these cases. The theorem `best_bounds` proves that optimal success lies in the closed interval from zero to one. A target of exactly one can still require examining the full horizon.

`minimumAttempts start budget cap target` uses `Threshold.findGrowing?` to try zero, one, two, four and so on up to the inclusive cap. Once a probe succeeds, binary search finds the first passing limit. Each probe uses cached decisions. `minimumAttempts_spec` proves the policy reaches the target at the returned limit and no allowed policy reaches it sooner. A result of `none` rules out every limit through the cap.

# Trade attempts for budget
%%%
tag := "finite-trade-attempts-for-budget"
%%%

Use `resourceFrontier start maxAttempts maxBudget target` to find every minimal pair of *(attempt limit, budget)* that reaches a probability target. Both caps are inclusive. The map example gives two ways to guarantee success.

:::table +header
*
  * Attempts
  * Keys
  * Plan
*
  * 1
  * 4
  * Buy the map immediately.
*
  * 2
  * 2
  * Search once and buy the map after a miss.
:::

With one key, the list is empty. With a target of zero, the only row is `(0,0)`. A free draw can reduce the budget to zero while still consuming an attempt. To inspect the policy for a row `(n,b)`, run `solve start b n` or `solveEfficient start b n`. The budget caps spending on any path. Mean spending can be lower.

`resourceFrontier_spec` proves that the list is ordered by increasing attempts. It contains exactly the feasible pairs where reducing either resource without increasing the other makes the target unreachable. `resourceFrontier_covers` proves every feasible allocation within the caps has a listed alternative that uses no more of either resource.

When a positive target requires a draw, the cheapest opening sets a lower bound on the budget. The search probes increasing attempt limits at that price. Once the target is reachable, extra attempts cannot lower the budget further. If the cheapest opening exceeds the cap, the result is empty.

For example, a player can pay nine keys to finish immediately or three keys for a draw with free retries. Each draw succeeds half the time. Four draws suffice for a 15/16 chance, so even a trillion-attempt cap only yields two choices.

Import `Gamelib.Simulation.AttemptMenu.Frontier`.

```lean
namespace FiniteExamples.TradeAttemptsForBudget
open Gamelib

def entry : AttemptMenu Nat Bool where
  goal := (· == 2)
  actions s := if s == 0 then [true,false] else [false]
  draw s fast := if fast then ⟨9,.certain 2⟩
    else ⟨if s == 0 then 3 else 0,⟨[(2,1),(1,1)],by decide⟩⟩

#guard entry.resourceFrontier 0 (10^12) 10 (15/16) == [(1,9),(4,3)]
#guard entry.resourceFrontier 0 3 10 (15/16) == [(1,9)]
#guard entry.resourceFrontier 0 4 2 (15/16) == []
end FiniteExamples.TradeAttemptsForBudget
```

If the cheapest opening budget never reaches the target, the search can still reach the full attempt cap. Each probability query builds its own decision cache.

For other tests that stay true when either coordinate increases, use `Threshold.minimalPairs test maxX maxY`. It searches the second coordinate by binary search and skips stretches where the minimum stays constant. `Threshold.minimalPairsFrom test minY maxX maxY` restricts the second coordinate to the inclusive interval from `minY` to `maxY`. Its results are minimal within that interval.

# Compare first draws and their costs
%%%
tag := "finite-compare-first-draws-and-their-costs"
%%%

Buying a map guarantees success for four keys. Searching costs one key. On a miss, a clue reduces the purchase price to one key. Compare the choices with one attempt left and again with two.

Import `Gamelib.Simulation.AttemptMenu.Actions`.

```lean
namespace FiniteExamples.CompareFirstDrawsAndTheirCosts
open Gamelib

def maps : AttemptMenu Nat String where
  goal := (· == 2)
  actions _ := ["search","buy"]
  draw state action :=
    if action == "search" then ⟨1,⟨[(1,1),(2,1)],by decide⟩⟩
    else ⟨if state == 1 then 1 else 4,.certain 2⟩

#guard maps.actionValues 0 4 1 ==
  [.available "search" 1 (1/2) (1/2),.available "buy" 4 1 0]
#guard maps.actionValues 0 4 2 ==
  [.available "search" 1 1 0,.available "buy" 4 1 0]
#guard maps.actionValues 0 2 2 ==
  [.available "search" 1 1 0,.unavailable "buy" 4]

def meanCost (action : String) :=
  (maps.startWith? 0 4 2 action).map fun p =>
    p.expectedSpend 0 4 2

#guard meanCost "search" == some (3/2)
#guard meanCost "buy" == some 4
end FiniteExamples.CompareFirstDrawsAndTheirCosts
```

Each `.available` row lists the action, upfront price, probability of success and probability lost relative to the best first draw. The chance assumes optimal choices after the first draw. With one attempt, searching costs 50 percentage points of success probability. With two attempts, both choices guarantee success, but searching first saves 5/2 keys on average.

`actionValues` keeps menu order and uses one cache across the choices. An unaffordable draw gets an `.unavailable` row with its price. An affordable draw can have zero chance of success. If every chance is zero, every loss is zero and `best` recommends stopping. The list is empty at the goal or with no attempts left.

`startWith?` returns a policy for the requested opening draw. Use the same initial state, budget and attempt limit when running it. It returns `none` for an unlisted or unaffordable action or when the run has ended. `available_spec` proves that the policy attains the reported chance and that the loss is nonnegative. No allowed policy starting with that draw can do better.

# Minimize spending at maximum success
%%%
tag := "finite-minimize-spending-at-maximum-success"
%%%

Use `efficient` when the order of equally successful actions should depend on their expected total cost. In this menu, buying comes first. With one attempt, buying is the only guaranteed win. With two attempts, searching guarantees success too. Half the runs finish after spending one key. The other half need one more key to buy the map.

Import `Gamelib.Simulation.AttemptMenu.Efficiency`.

```lean
namespace FiniteExamples.MinimizeSpendingAtMaximumSuccess
open Gamelib

def shop : AttemptMenu Nat String where
  goal := (· == 2)
  actions _ := ["buy","search"]
  draw state action :=
    if action == "search" then ⟨1,⟨[(1,1),(2,1)],by decide⟩⟩
    else ⟨if state == 1 then 1 else 4,.certain 2⟩

#guard shop.best 0 4 2 == ⟨some "buy",1⟩
#guard shop.efficient 0 4 1 == ⟨some "buy",⟨1,4⟩⟩
#guard shop.efficient 0 4 2 == ⟨some "search",⟨1,3/2⟩⟩
#guard shop.efficientPolicy.expectedSpend 0 4 2 == 3/2
#guard shop.efficientPolicy.expectedSpend 0 1 1 == 1
end FiniteExamples.MinimizeSpendingAtMaximumSuccess
```

The score pairs success probability with mean spending across *all* runs. With one key and one attempt, even a failed search costs one key. If both scores tie, stopping takes priority, then menu order.

`efficient_spec` proves that running `efficientPolicy` yields both reported means. `efficient_chance` proves that its success probability matches `best`. By `efficient_optimal`, no allowed policy with that probability spends less on average. For repeated states, use `solveEfficient` to cache both means.

# Reuse decisions across repeated draws
%%%
tag := "finite-reuse-decisions-across-repeated-draws"
%%%

Two actions cost one key each. One has a one-half chance of success and the other a one-quarter chance. Both return the player to the same state on a miss. After any miss, both branches need the same decision for the remaining keys and attempts.

Import `Gamelib.Simulation.AttemptMenu.Efficiency`, `Gamelib.Simulation.AttemptMenu.Budget`.

```lean
namespace FiniteExamples.ReuseDecisionsAcrossRepeatedDraws
open Gamelib

def draws : AttemptMenu Bool Bool where
  goal := id
  actions _ := [false,true]
  draw _ rare := if rare then ⟨1,⟨[(true,1),(false,3)],by decide⟩⟩
    else ⟨1,⟨[(true,1),(false,1)],by decide⟩⟩

def result := draws.solve false 256 256
#guard result.first == ⟨some false,((2^256-1 : Nat) : Rat) / 2^256⟩
#guard result.count == 513

def efficientResult := draws.solveEfficient false 256 256
#guard efficientResult.count == 513
#guard efficientResult.first.score.chance == result.first.value
#guard efficientResult.first.score.spend == 2 * result.first.value
#guard draws.minimumBudget false 64 64 (15/16) == some 4

def requests := [(false,3,3),(false,2,2),(true,1,1),(false,3,3)]
#guard draws.solveMany requests ==
  ([⟨some false,7/8⟩,⟨some false,3/4⟩,⟨none,1⟩,⟨some false,7/8⟩],7)
#guard (draws.solveEfficientMany requests).1.map (fun d => d.score.spend) ==
  [7/4,3/2,0,7/4]
#guard (draws.successRule.prepareMany requests).1 false 1 5 == ⟨some false,1/2⟩

def threeDraws := draws.successRule.prepareOnDemand false 3 3
#guard threeDraws.1 false 4 4 == ⟨some false,15/16⟩
#guard threeDraws.1 false 3 3 == ⟨some false,7/8⟩
#guard threeDraws.2 == 7

def countdown : AttemptMenu Nat Unit where
  goal s := s == 0
  actions _ := [()]
  draw s _ := ⟨0,.certain (s-1)⟩

#guard countdown.solveMany [(20000,0,20000),(10000,0,10000)] ==
  ([⟨some (),1⟩,⟨some (),1⟩],20001)

def prepared := countdown.successRule.prepareOnDemand 10000 0 10000
#guard prepared.2 == 10001
#guard prepared.1 20000 0 20000 == ⟨some (),1⟩
#guard prepared.1 20000 0 19999 == ⟨none,0⟩
#guard prepared.1 0 0 0 == ⟨none,1⟩

example : prepared = countdown.successRule.prepare 10000 0 10000 :=
  countdown.successRule.prepareOnDemand_eq 10000 0 10000
end FiniteExamples.ReuseDecisionsAcrossRepeatedDraws
```

`solve` stores one decision per state, remaining balance and remaining attempt count. The example stores the initial decision and two entries for each draw, one for success and one for a miss. The cache includes terminal states and zero attempts. It skips unaffordable actions and zero-weight outcomes.

Use `result.first` for the initial action and probability. Use `result.policy` to compute the spending distribution or to make subsequent choices. Queries outside the prepared branches leave the stored decisions and their count unchanged. `solve_spec` proves equality with both `best` and `policy`, including ties.

`solveEfficient` uses the same cache algorithm and breaks success ties by mean spending. In this example each draw costs one key. The chance of paying for the next draw halves after each attempt, so the expected cost is the sum of 1, 1/2, …, 1/2²⁵⁵. This equals twice the chance of winning within 256 draws. `solveEfficient_spec` proves that the initial decision and the entire policy match `efficient` and `efficientPolicy`.

The cache requires `Hashable` and `DecidableEq` for the state. It saves work when branches meet again. If every path leads to a distinct state or balance, the table can grow as fast as the decision tree. `minimumBudget` starts a new table at each budget it tests.

To compare several starts, pass `solveMany` a list of triples in the order (state, balance, attempts remaining). The first result contains the decisions in request order, including duplicates. The second gives the number of distinct cache entries. The first request for `draws` stores seven entries. Its branches already cover the next two requests, and the last repeats the first. All four answers together still need only seven entries. Use `solveEfficientMany` for the same comparison with spending as a tiebreaker.

In `countdown`, each free draw reduces the state and the remaining attempts by one. The first request prepares 20,001 entries including the goal. The second starts halfway down the same path and adds no entries. Compiled cache preparation keeps pending decisions on a work list and evaluates each parent after its children. A long chain can grow the work list without adding a call frame per draw.

Choose how to handle queries outside the prepared branches.

* `prepareOnDemand` and `prepareManyOnDemand` follow a single successor until they reach a prepared key, a stop or a fork. Several positive outcomes count as one successor when they lead to the same state and balance. At a fork, the lookup still checks the prepared table at each descendant. Only missing decisions go into a temporary table shared by the branches. Both `solve` and `solveEfficient` use this approach. Include frequent queries in the initial batch to share work.
* `prepare` and `prepareMany` call the direct rule on a miss. This suits a custom rule with a cheap formula. For `draws`, the query with one key and five attempts gives a success probability of `1/2`. A recursive direct rule can still consume a call frame per draw.

The `threeDraws` example prepares three attempts with three keys. A query for four attempts with four keys has two possible successors. A win ends the run. A miss returns to the prepared state with three keys and three attempts. The optimal chance is `1/2 + (1/2) * (7/8) = 15/16`. The original table still holds seven entries.

The `prepared` example stores the last 10,000 draws and the goal. Starting from 20,000 with 20,000 attempts reaches the prepared key `(10000,0,10000)` halfway through. With one fewer attempt, the state and balance match but the remaining attempt count differs. The lookup continues and finds that the player cannot reach the goal in time.

`prepareOnDemand_eq` and `prepareManyOnDemand_eq` prove that the lookup results and retained counts agree with the direct fallback. `Recurrence.prepareMany_repeat` proves that repeating an earlier request during preparation preserves both the lookup and the entry count.

To cache a custom decision rule, define an `AttemptMenu.Recurrence`. Supply a direct function and a step that reads values with one fewer attempt. Also prove that the step agrees with the direct function away from the goal. `Recurrence.prepare` returns a lookup function and the entry count. It prepares all affordable positive-weight branches. If a custom step asks for another state or budget during preparation, it uses the direct rule even with an on-demand lookup. `Recurrence.prepare_eq` proves that the lookup agrees with the direct function on every query.
