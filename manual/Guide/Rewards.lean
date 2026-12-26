import VersoManual
import Gamelib.Core.Distribution
import Gamelib.Core.Probability.Bind
import Gamelib.Core.Probability.Conditional
import Gamelib.Core.Probability.Evolution
import Gamelib.Core.Probability.Rates
import Gamelib.Core.TicketSource
import Gamelib.Core.TicketSource.Wide
import Gamelib.Core.Tickets.Rank
import Gamelib.Core.Tickets.Replay
import Gamelib.Core.Variation
import Gamelib.Presentation.ProbabilityText

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Random rewards and drop rates" =>
%%%
tag := "rewards"
%%%

Describe a reward table with weights. Lean calculates each chance as an exact fraction.

* One table: {ref "finite-weighted-reward"}[its mean and its chance of loss], {ref "finite-audit-rates"}[its rates] and {ref "finite-check-displayed-reward-probabilities"}[the rates on the screen].
* Several draws: {ref "finite-combine-weighted-draws"}[combined draws] and {ref "finite-merge-repeated-outcomes"}[repeated outcomes].
* Recorded draws: {ref "finite-replay-draws-from-a-seed"}[replay from a seed] and {ref "finite-check-recorded-draws-after-a-patch"}[checks after a patch].

For guarantees after misses, see {ref "attempts"}[attempts and guarantees]. For cards, see {ref "decks"}[cards].

# Compute a reward table’s mean and chance of loss
%%%
tag := "finite-weighted-reward"
%%%

A chest costs two coins to open. Three tickets return nothing, two return three coins each and one returns eight. The table records each payout after subtracting the cost.

Import `Gamelib.Core.Distribution`.

```lean
namespace FiniteExamples.WeightedReward
open Gamelib

def chest : Distribution Int :=
  ⟨[(-2, 3), (1, 2), (6, 1), (100, 0)], by decide⟩

#guard chest.matchingTickets (· < 0) == 3
#guard chest.probability (· < 0) == 1/2
#guard Distribution.weightedSum chest.entries (fun x => x) == 2
#guard chest.expectation (fun x => x) == 1/3
#guard chest.draw ⟨3, by decide⟩ == 1
end FiniteExamples.WeightedReward
```

The total net reward over six tickets is two coins. The mean is one third of a coin per opening, even though half the tickets lose money. Tickets start at zero. Ticket 3 selects the first one-coin gain.

A distribution requires positive total weight. Repeated outcomes contribute separately. Zero-weight rows occupy no tickets, and compiled queries skip their score and event functions. The calculation visits rows once, regardless of the number of tickets they represent.

# Compare rewards after a win
%%%
tag := "finite-compare-rewards-after-a-win"
%%%

A player receives a bonus on three of four winning tickets and on two of six losing tickets. The table also records the player's net coin change. Each row contains the win flag, the bonus flag and the coin change.

Import `Gamelib.Core.Probability.Conditional`.

```lean
namespace FiniteExamples.CompareRewardsAfterAWin
open Gamelib

abbrev Run := Bool × Bool × Int
def runs : Distribution Run :=
  ⟨[((true,true,6),3),((false,false,-3),4),
    ((true,false,-2),1),((false,true,1),2)],by decide⟩

def won (r : Run) := r.1
def bonus (r : Run) := r.2.1
def net (r : Run) : Rat := r.2.2

#guard runs.probability bonus == 1/2
#guard runs.probabilityGiven? won bonus == some (3/4)
#guard (runs.given bonus).map (·.probability won) == some (3/5)
#guard runs.expectationGiven? won net == some 4
#guard runs.probabilityGiven? won (fun r => r.2.2 > 6) == some 0
#guard runs.probabilityGiven? (fun r => r.2.2 > 6) won == none
#guard (runs.given (fun r => r.2.2 > 6)).isNone
#guard runs.ticketFor won 3 == some 7
end FiniteExamples.CompareRewardsAfterAWin
```

Use `expectationGiven?` or `probabilityGiven?` for one question. The first argument after the distribution selects the rows. No winning run pays more than six coins, so that probability is `some 0`. Conditioning on a payout above six returns `none` because there are no such tickets. The compiled queries skip zero weights and compute both totals without allocating a filtered table.

`given` keeps matching rows in their original order and retains their weights. It returns `none` when their total weight is zero. A condition with no possible runs has no conditional mean. To replay ticket 3 from the winning table, use ticket 7 in the original table. `draw?_given` proves that the two lookups agree.

`probability_given` divides the joint probability by the probability of the condition. `expectation_given` applies the same rule to scores, counting excluded runs as zero in the numerator. `bayes` reverses the condition when both events have positive probability. `given_given` proves that two successive filters give exactly the table for their conjunction.

# Combine weighted draws
%%%
tag := "finite-combine-weighted-draws"
%%%

Compiled `Distribution.expectation` skips score evaluation on entries with zero weight. Those entries remain in the original table. This matters when scoring an outcome requires exploring further draws.

A chest has a 3 in 4 chance of using the common table. The common table awards a key on one of four tickets. The rare table awards a key on two of three tickets.

Import `Gamelib.Core.Probability.Bind`.

```lean
namespace FiniteExamples.CombineWeightedDraws
open Gamelib

def rare : Distribution Bool := ⟨[(false,3),(true,1)],by decide⟩
def key (isRare : Bool) : Distribution Bool :=
  if isRare then ⟨[(true,2),(false,1)],by decide⟩
  else ⟨[(true,1),(false,3)],by decide⟩

#guard (rare.bind key).probability id == 17/48
example : (rare.bind key).probability id = rare.expectation (fun r => (key r).probability id) :=
  rare.probability_bind key id

def chest := rare.bind key
#guard (chest.productWith chest (· && ·)).probability id == (17/48)^2
end FiniteExamples.CombineWeightedDraws
```

Use `bind` when the first result selects the next table. Each table normalizes its own weights. Pooling the raw tickets would give the common and rare tables different influence from the intended 3 to 1 ratio. Use `productWith` for independent draws, such as checking whether two chests both award a key.

`expectation_bind` and `expectation_productWith` give the same rules for rational scores. If you only need a mean, average each branch separately with `expectation` to avoid constructing the combined table.

## Prove a mean stays constant over time
%%%
tag := "finite-prove-a-mean-stays-constant-over-time"
%%%

A player holding one token can exchange it for zero or two tokens with equal odds. Both endpoints are final. The average token count stays the same after any fixed number of rounds.

Import `Gamelib.Core.Probability.Evolution`.

```lean
namespace FiniteExamples.ProveAMeanStaysConstantOverTime
open Gamelib

inductive Holding where
  | empty | one | two
  deriving DecidableEq, Hashable

def trade : Holding → Distribution Holding
  | .one => ⟨[(.empty,1),(.two,1)],by decide⟩
  | x => .certain x

def tokens : Holding → Rat
  | .empty => 0
  | .one => 1
  | .two => 2

example (start : Distribution Holding) (rounds : Nat) :
    (start.evolve trade rounds).expectation tokens = start.expectation tokens := by
  apply Distribution.expectation_evolve_of_step
  intro state
  cases state <;> decide +kernel

def initial := Distribution.certain Holding.one

example (extra : Nat) : initial.evolve trade (1 + extra) = initial.evolve trade 1 := by
  apply Distribution.evolve_add_of_stable
  decide +kernel

#guard (initial.evolve trade (10^20)).entries == [(.empty,1),(.two,1)]

def swap : Holding → Distribution Holding
  | .one => trade .one
  | .empty => .certain .two
  | .two => .certain .empty

example (extra : Nat) :
    initial.evolve swap (1 + extra) = initial.evolve swap (1 + extra % 2) :=
  initial.evolve_add_of_periodic swap 1 2 extra (by decide) (by decide +kernel)

#guard (initial.evolve swap (10^20)).entries == [(.two,1),(.empty,1)]
#guard (initial.evolve swap (10^20+1)).entries == [(.empty,1),(.two,1)]
end FiniteExamples.ProveAMeanStaysConstantOverTime
```

The first proof checks the mean for one transition from each state. Individual runs can lose the token. For a score whose mean changes, `expectation_evolve` expresses the final mean by averaging the score backward through the transitions.

The first trade changes the distribution even though the mean stays at one. The second trade leaves both rows unchanged. `evolve_add_of_stable` extends this equality to every later round. Use `evolve_add` to split a run at any tick.

With `swap`, the two outcomes exchange places every round after the first. Their probabilities stay equal, but the first ticket alternates between zero and two tokens. The ordered rows at rounds one and three match. By `evolve_add_of_periodic`, only the parity of the remaining round count matters.

Compiled `evolve` keeps one earlier distribution for comparison. It doubles the interval between checkpoints until it finds the same outcomes and integer weights in the same order or finishes the run. On a match it skips whole periods and computes the remaining rounds. A distribution whose weights keep changing may require every step.

# Find a ticket for a recorded outcome
%%%
tag := "finite-find-a-ticket-for-a-recorded-outcome"
%%%

A chest awards a map on tickets 3, 4 and 6. To exercise the second positive-weight map entry, request rank 2 among the matching tickets.

Import `Gamelib.Core.Tickets.Rank`.

```lean
namespace FiniteExamples.FindATicketForARecordedOutcome
open Gamelib

def chest : Distribution String :=
  ⟨[("map",0),("coin",3),("map",2),("coin",1),("map",1)],by decide⟩

def isMap (item : String) := item == "map"

#guard Distribution.countTickets chest.entries isMap == 3
#guard Distribution.drawFrom? [("map",0)] 0 == none
#guard chest.matchingTickets isMap == 3
#guard chest.probability isMap == 3/7
#guard chest.ticketFor isMap == some 3
#guard chest.ticketFor isMap 2 == some 6
#guard chest.draw? 6 == some "map"
#guard chest.ticketsBefore isMap 6 == 2
#guard chest.ticketFor isMap 3 == none
#guard chest.draw? 7 == none
end FiniteExamples.FindATicketForARecordedOutcome
```

Use {name Gamelib.Distribution.countTickets}`Distribution.countTickets` and {name Gamelib.Distribution.drawFrom?}`Distribution.drawFrom?` on raw rows before constructing a distribution. If all weights are zero, the count is zero and every draw returns `none`. A `Distribution` requires a positive total.

Tickets and ranks start at zero. A rank counts matching tickets, so a row of weight two occupies two ranks. `ticketFor` skips zero weights and scans rows without expanding them. An omitted rank selects the first match. Use the same table and row order for replay.

`ticketFor_iff` proves that the returned ticket matches the event and that exactly the requested number of matches precede it. By `probability_pos_iff_draw`, an event has positive probability exactly when some valid ticket produces it. A generated ticket gives a reproducible test case. It does not tell you which ticket a player originally drew.

# Check recorded draws after a patch
%%%
tag := "finite-check-recorded-draws-after-a-patch"
%%%

A patch adds two tickets for a map after eight existing tickets. Every old draw still works. Moving the new tickets ahead of the key would change the reward on ticket 6.

Import `Gamelib.Core.Variation`.

```lean
namespace FiniteExamples.CheckRecordedDrawsAfterAPatch
open Gamelib

def live : Distribution String :=
  ⟨[("coin",6),("key",2)],by decide⟩

def extended : Distribution String :=
  ⟨[("coin",3),("coin",3),("key",2),("map",2)],by decide⟩

def reordered : Distribution String :=
  ⟨[("coin",6),("map",2),("key",2)],by decide⟩

#guard live.firstTicketChange extended == some 8
#guard live.firstReplayFailure extended == none
#guard live.firstReplayFailure reordered == some 6
#guard live.draw? 6 == some "key"
#guard reordered.draw? 6 == some "map"
#guard extended.totalVariation reordered == 0

#guard live.firstTicketWhere reordered
  (fun a b => a == some "key" && b == some "map") == some 6

example : live.totalVariation extended ≤ 1/5 := by
  exact Rat.le_trans (live.totalVariation_le_of_replay extended (by decide +kernel))
    (by decide +kernel)
end FiniteExamples.CheckRecordedDrawsAfterAPatch
```

Use `firstReplayFailure` to find the first old ticket whose reward changed or disappeared. Use `firstTicketChange` to include newly valid tickets. Both scan table rows without expanding weights. Their `_eq_some` theorems prove that all earlier tickets pass. Their `_eq_none` theorems cover every ticket.

Use `firstTicketWhere` for custom comparisons, including migrations between different reward ID types. Each missing draw appears as `none`. A predicate that accepts two missing draws can match the first ticket beyond both tables.

When every old ticket still works, `ticketFor_of_replay` preserves its rank among matching outcomes. `totalVariation_le_of_replay` bounds the probability change for any event by the fraction of new tickets in the updated table. Here the two added tickets account for 1/5 of all tickets, and the chance of a map rises by exactly 1/5. With identical ticket mappings, `totalVariation_eq_zero_of_no_change` gives zero distance. The reverse implication fails for `extended` and `reordered`.

# Replay draws from a seed
%%%
tag := "finite-replay-draws-from-a-seed"
%%%

The original chest has two tickets. The patch adds one gem ticket at the end, so both old ticket numbers keep their rewards. Replaying from a seed can still change the next draw.

This example uses a short deterministic sequence to show the word positions. Starting from 6, the source emits 6, 0, 2, 4 and repeats. Replace `next` with the game's generator and include its full state.

Import `Gamelib.Core.TicketSource.Wide`, `Gamelib.Core.Tickets.Replay`.

```lean
namespace FiniteExamples.ReplayDrawsFromASeed
open Gamelib

def source : TicketSource Nat 8 where
  next n := (⟨n % 8,by omega⟩,n+2)

def live : Distribution String := ⟨[("coin",1),("gem",1)],by decide⟩
def patch : Distribution String := ⟨[("coin",1),("gem",2)],by decide⟩
def bonus : Distribution String := ⟨[("key",2),("map",2)],by decide⟩

#guard live.firstReplayFailure patch == none

def original := source.run 2 6 [live,bonus]
def updated := source.run 2 6 [patch,bonus]

#guard original.rows == [⟨"coin",0,1⟩,⟨"key",0,1⟩]
#guard updated.rows == [⟨"coin",0,2⟩,⟨"map",2,1⟩]
#guard original.firstDifference updated == some 0
#guard updated.consumed == 3
#guard updated.state == 12

#guard source.run 1 6 [patch,bonus] == ⟨[],8,.exhausted 1⟩
#guard source.sample 3 8 1 == ⟨some 0,10,1⟩
end FiniteExamples.ReplayDrawsFromASeed
```

Each row records the reward, zero-based ticket and number of words consumed. Both runs start with a coin on ticket zero. The original table accepts 6 immediately. The three-ticket table rejects 6 and 7 because only the first six words form complete blocks of three. It then accepts 0. The bonus draw now reads 2 instead of 0.

`run` takes an attempt budget per draw, an initial state and the tables in draw order. A failed run retains the successful rows. Their count identifies the stopped draw. `.exhausted n` consumes all `n` attempts on that draw. A table that does not fit one source word reads {ref "finite-draw-from-a-table-larger-than-the-source-range"}[several words per attempt].

`firstDifference` stops at the first changed or missing draw. If all rows agree and the terminal statuses differ, it returns the number of draws. It ignores the generator states so that two implementations can use different state types. For the same source and initial state, `run_eq_iff` proves that matching logs imply identical final states. `run_row` checks each ticket against its table. `run_state` relates the final state to the total number of words consumed.

Compiled `run` accumulates rows in reverse order and restores draw order
at the first failure or the end of the table list. The trace uses space proportional
to the number of successful draws. Summing the table weights and counting consumed
words use a running total.

Use `sample` for one ticket. It consumes at most the supplied budget even if every word is rejected. `sample_spec` identifies the first accepted word. `sample_add` proves that a failed search can continue from its saved state with the remaining budget.

`decode_iff` proves that each ticket has exactly one input per complete block. Uniform independent words therefore give equal chances to all tickets on acceptance. The example cycle visits only even words. The proof does not certify a generator's randomness or a game's use of this conversion rule.

# Draw from a table larger than the source range
%%%
tag := "finite-draw-from-a-table-larger-than-the-source-range"
%%%

A generator emits values from zero to three. A six-ticket chest needs two words per attempt. Read the first word as the high digit, so the pair `[1,2]` gives `1 * 4 + 2 = 6`.

Import `Gamelib.Core.TicketSource.Wide`.

```lean
namespace FiniteExamples.DrawFromATableLargerThanTheSourceRange
open Gamelib

def stream : TicketSource Nat 4 where
  next n := (([3,3,1,2,0] : List (Fin 4))[n]?.getD 0,n+1)

def chest : Distribution String := ⟨[("key",1),("coin",5)],by decide⟩
def bonus : Distribution String := ⟨[("map",1),("coin",1)],by decide⟩

#guard TicketSource.widthFor 4 6 == 2
#guard stream.run 1 0 [chest] == ⟨[],2,.exhausted 2⟩
#guard stream.sampleWide 6 2 1 == ⟨some 0,4,2⟩

def replay := stream.run 2 0 [chest,bonus]
#guard replay.rows == [⟨"key",0,4⟩,⟨"map",0,1⟩]
#guard replay.consumed == 5
#guard replay.state == stream.advance 0 5

def saved := stream.run 1 0 [chest,bonus]
#guard stream.resume 1 [chest,bonus] saved == replay
#guard (stream.checkedResume 1 1 0 [chest,bonus] saved).toOption == some replay
private def checkResult1 : Bool :=
  match stream.checkedResume 1 1 0 [chest,bonus] {saved with state := 5} with
    | .error (.state 2 5) => true
    | _ => false
#guard checkResult1
end FiniteExamples.DrawFromATableLargerThanTheSourceRange
```

Two base-four words give 16 possible values. Accept zero through 11 so each ticket has two representatives. The first pair `[3,3]` gives 15 and costs one rejected attempt. The next pair `[1,2]` gives 6, which selects ticket zero. The bonus table needs only one word.

`run` chooses the shortest positive width for each draw. The budget counts attempts per draw. Rows and `.exhausted` count original words, including rejected blocks. `sampleWide_add` proves that you can resume a failed draw with a fresh attempt budget at the returned state. Use `pack` directly for games that always read a fixed number of words. A packed source counts whole blocks as its own words.

Pass the original list of tables, including completed draws, to `resume`. In the example the interrupted draw receives one extra attempt. The bonus draw can use two attempts. The saved word count divided by the block width recovers the original attempt budget. `resume_run` proves that the resulting trace equals a fresh run with the larger budget.

Use `checkedResume` when loading a saved trace. Supply the original attempt budget, the increment, the initial seed, the tables and the trace. It first reconstructs the original run. The example rejects a saved cursor of 5 because the two rejected words left the cursor at 2. `Trace.issue` checks rows in order, then the terminal status and generator state. Each issue lists the expected value first. A missing or extra row has `none` on the shorter side.

`widthFor_le_iff` proves minimality for a source with at least two possible values. A one-value source cannot reach a larger range, so `run` returns `.tooLarge` on those tables and consumes no words. `widthFor_one` proves that a table that fits one word reads one word per attempt.

# Check a table of exact probabilities
%%%
tag := "finite-audit-rates"
%%%

A chest gives one reward. Check the rates before you assign ticket weights.

Import `Gamelib.Core.Distribution`.

```lean
namespace FiniteExamples.RateTable
open Gamelib

def rates : List (String × Rat) := [("key",1/3),("coin",2/3)]
#guard (Distribution.auditRates rates).toOption == some ()
#guard (Distribution.auditRates (rates ++ [("map",1/100)])).toOption == none
end FiniteExamples.RateTable
```

{name Gamelib.Distribution.auditRates}`auditRates` checks every row, including repeated keys.
It reports the first rate below zero or above one. Otherwise, it reports the exact sum if the sum differs from one.
{name Gamelib.Distribution.auditRates_iff}`auditRates_iff` states both conditions for success.
Confirm that the events cover all outcomes and cannot occur together.
A rounded display can give a different sum. A separate bonus draw needs its own table.

# Merge repeated outcomes
%%%
tag := "finite-merge-repeated-outcomes"
%%%

Two entries award the same item. Combine their weights before expanding the next draw.

Import `Gamelib.Core.Probability.Rates`, `Gamelib.Core.Probability.Evolution`.

```lean
namespace FiniteExamples.MergeRepeatedOutcomes
open Gamelib

def prize : Distribution String :=
  ⟨[("key",0),("coin",6),("key",4),("coin",2),("map",0)],by decide⟩

#guard Distribution.totalWeight prize.entries == 12
#guard (Distribution.ofEntries? [("key",0),("map",0)]).isNone
#guard (Distribution.ofEntries? prize.entries).map (·.entries) == some prize.entries
#guard prize.compact.entries == [("key",1),("coin",2)]
#guard prize.rates == [("key",1/3),("coin",2/3)]
#guard (prize.evolve Distribution.certain 1).entries == prize.compact.entries
#guard prize.compact.probability (· == "coin") == 2/3
example (score : String → Rat) :
    prize.compact.expectation score = prize.expectation score :=
  prize.expectation_compact score
end FiniteExamples.MergeRepeatedOutcomes
```

Use {name Gamelib.Distribution.ofEntries?}`ofEntries?` to validate rows loaded at runtime.
It returns `none` when {name Gamelib.Distribution.totalWeight}`totalWeight` is zero.
{name Gamelib.Distribution.compact}`compact` needs a `Hashable` instance for the outcomes.
A table with many distinct outcomes uses a hash table to add the weights.

Use {name Gamelib.Distribution.rates}`rates` for exact probabilities. The first key row has zero weight, but it fixes the key’s position ahead of the coin. The map has no positive weight, so it drops out.

For repeated draws, {name Gamelib.Distribution.evolve}`evolve` merges outcomes after each transition. Zero transitions leave the original rows intact. Compiled code skips complete cycles when the ordered rows and weights repeat.

`compact` orders outcomes by their first appearance, even if the first entry has weight zero. It drops outcomes with zero total weight and divides all remaining weights by their greatest common divisor. Keep the original table to replay recorded ticket numbers. In this example ticket zero selects a coin in the original table and a key in the smaller table.

`compact_nodup` and `compact_positive` prove that each remaining outcome occurs once with positive weight. `probability_compact`, `expectation_compact` and `variance_compact` prove that event probabilities, expected scores and variances stay the same for any event or rational score.

# Compare two versions of a reward table
%%%
tag := "finite-compare-two-versions-of-a-reward-table"
%%%

A patch raises the chance of a ruby and an opal from 1/10 each to 1/5 each. A check that allows each item to gain at most 1/10 would pass. Players who want either gem gain 1/5. Use total variation distance to set one limit for every possible group of rewards.

Import `Gamelib.Core.Variation`.

```lean
namespace FiniteExamples.CompareTwoVersionsOfARewardTable
open Gamelib

def live : Distribution String :=
  ⟨[("ruby",1),("coin",8),("opal",1)],by decide⟩

def patch : Distribution String :=
  ⟨[("opal",2),("ruby",1),("coin",6),("ruby",1)],by decide⟩

#guard live.increases patch == ["opal","ruby"]
#guard patch.increases live == ["coin"]
#guard live.totalVariation patch == 1/5
#guard live.totalVariation patch > 1/6

example (event : String → Bool) :
    patch.probability event - live.probability event ≤ 1/5 :=
  Rat.le_trans (live.probability_gain_le patch event) (by decide +kernel)

def grantsBonus (item : String) : Distribution Bool :=
  if item == "coin" then .certain false else ⟨[(true,1),(false,1)],by decide⟩

#guard (live.bind grantsBonus).totalVariation (patch.bind grantsBonus) == 1/10
end FiniteExamples.CompareTwoVersionsOfARewardTable
```

`increases` lists each outcome that became more likely once, in first occurrence order in the new table. Together those outcomes attain the largest increase. Reverse the arguments to see the largest loss. `totalVariation_le_iff` proves that the distance fits a limit exactly when every event's increase and decrease fit it.

A distance of zero means every event has the same probability. The same ticket can still select a different reward after the rows move. Keep the original table when replaying tickets. `totalVariation_eq_one_iff` proves that the distance is one exactly when no pair of tickets can yield the same reward.

For any score from zero to one, `expectation_gain_le` and `expectation_loss_le` bound the change in its mean. Applying the same grouping or random follow-up to both tables cannot increase the distance. In the example, each gem grants a bonus half the time, so the chance of a bonus rises by 1/10.

When both the table and the follow-up change, `totalVariation_bind_le` adds the first draw's distance to the mean distance between follow-ups, weighted by the original draw. Use `totalVariation_triangle` to combine bounds across successive patches.

# Check displayed reward probabilities
%%%
tag := "finite-check-displayed-reward-probabilities"
%%%

A chest awards gems from two rows. The UI shows one fraction per reward. The retired map has no tickets, so it should have no row.

Import `Gamelib.Presentation.ProbabilityText`.

```lean
namespace FiniteExamples.CheckDisplayedRewardProbabilities
open Gamelib

def chest : Distribution String :=
  ⟨[("gem",1),("coin",4),("gem",1),("map",0)],by decide⟩

#guard chest.rates == [("gem",1/3),("coin",2/3)]
#guard ProbabilityText.labels chest == [("gem","1/3"),("coin","2/3")]
#guard ProbabilityText.audit chest [("coin","2/3"),("gem","1/3")] == none
#guard ProbabilityText.audit chest [("gem","1/2"),("coin","1/2")] ==
  some (.changed 0 "gem" "1/3" "1/2")
#guard ProbabilityText.audit chest [("coin","2/3")] == some (.missing "gem" "1/3")

example : (chest.rates.map Prod.snd).sum = 1 := chest.sum_rates

def bundle : Distribution String :=
  ⟨[("ruby",1),("coin",4),("opal",1)],by decide⟩

#guard ProbabilityText.auditOrdered bundle [("coin","2/3")] == some (.missing "ruby" "1/6")
#guard ProbabilityText.auditOrdered bundle [("coin","1/2")] ==
  some (.changed 0 "coin" "2/3" "1/2")
#guard ProbabilityText.auditOrdered bundle [("opal","1/6"),("coin","2/3"),("ruby","1/6")] == none

example (shown : List (String × String)) :
    ProbabilityText.auditOrdered bundle shown = none ↔ shown.Perm (ProbabilityText.labels bundle) :=
  ProbabilityText.auditOrdered_perm bundle shown (fun _ => toString)

def category (item : String) := if item == "coin" then "currency" else "gem"

#guard (bundle.map category).rates == [("gem",1/3),("currency",2/3)]
def shown : List (String × ProbabilityText.RateLabel) :=
  [("gem",.rounded 33 100),("coin",.rounded 67 100)]
#guard ProbabilityText.matchesRates chest.rates shown
#guard ProbabilityText.matchesRates [("gem",33/100),("coin",67/100)] shown
#guard !ProbabilityText.matchesRates [("gem",33/100),("coin",2/3)] shown
end FiniteExamples.CheckDisplayedRewardProbabilities
```

Use {name Gamelib.ProbabilityText.matchesRates}`ProbabilityText.matchesRates` when the display rounds probabilities. Give the exact rates and the labels in the same order. Each label specifies an exact fraction or a count and a scale. For example, 33 percent uses a count of 33 and a scale of 100. At the midpoint, use the higher count. Both tables in the first two checks fit the same labels. The last table fails because its exact rates do not sum to one.

Use `rates` for calculations. `mem_rates_iff` identifies each positive outcome with its exact probability. `sum_filter_rates` proves that summing any selection of rows recovers the probability of that event. Use `map` before `rates` to group items by category. `mem_rates_map_iff` relates each group to the corresponding event in the original table.

The compiled {name Gamelib.ProbabilityText.audit}`ProbabilityText.audit` starts by adding up weights in a list. The retired map counts as a distinct ID even though its zero weight leaves it off the display. If more rows follow the ninth distinct ID, the audit copies the accumulated weights into a hash table, including zeros. It continues with the next row. The hash table merge skips the original rows whose weights the list already contains.

Use stable IDs as keys when checking UI text. Both audits accept any display order and report the first changed, duplicate or unexpected row with a zero-based index. They check for missing IDs only after all supplied rows match.

When several IDs are missing, `audit` picks one in hash table traversal order. Use {name Gamelib.ProbabilityText.auditOrdered}`ProbabilityText.auditOrdered` to report the first missing ID in label order. A display with just the coin omits both ruby and opal. The audit reports ruby because it comes first in the bundle. {name Gamelib.ProbabilityText.auditOrdered_perm}`auditOrdered_perm` proves that the display passes exactly when its rows form a permutation of the expected labels.

For other UI tables, pass the expected rows and then the displayed rows to {name Gamelib.TableAudit.diagnoseOrdered}`TableAudit.diagnoseOrdered`. If an ID repeats in the expected rows, its first occurrence sets the order and its last occurrence sets the value.

The default formatter expects `1/3` even when the source weights give `2/6`. Pass a function of the outcome ID and exact probability to `labels`, `audit` or `auditOrdered` for localized text. `audit_iff` proves agreement with that formatter. If it rounds two probabilities to the same text, the audit cannot distinguish them.
