import VersoManual
import Gamelib.Core.Deck.Encoding
import Gamelib.Core.Deck.Index
import Gamelib.Core.Deck.Probability
import Gamelib.Core.Deck.Replay
import Gamelib.Core.Lineup.Probability
import Gamelib.Core.Lineup.Schedule
import Gamelib.Core.Lineup.Slot

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Cards and shuffled schedules" =>
%%%
tag := "decks"
%%%

Draws without replacement change the chances of later draws.

* Hands: {ref "finite-draw-cards-without-replacement"}[the chance of a card] and {ref "finite-exchange-hand"}[an exchange before the first turn].
* Replay: {ref "finite-replay-an-ordered-draw"}[an ordered draw] and {ref "finite-indexed-deck"}[a deck between turns].
* Schedules: {ref "finite-pick-one-event-per-group-and-shuffle-the-schedule"}[one event for each group] and {ref "finite-calculate-event-odds-for-one-week"}[the odds for one week].

To test a whole card game, see {ref "balance"}[simulations and balance].

# Draw cards without replacement
%%%
tag := "finite-draw-cards-without-replacement"
%%%

A four-card deck contains two keys and two maps. Draw two cards. Of the six pairs of positions, four contain one key and one contains both keys. The chance of finding at least one key is 5/6.

Import `Gamelib.Core.Deck.Probability`.

```lean
namespace FiniteExamples.DrawCardsWithoutReplacement
open Gamelib

def deck := ["key","map","key","map"]
def opening := Deck.draw (· == "key") deck 2

#guard Deck.probabilityAt (· == "key") deck 2 1 == some (2/3)
#guard Deck.probabilityAt (· == "key") deck 2 3 == some 0
#guard opening.map (·.entries) == some [(0,1),(1,4),(2,1)]
#guard opening.map (·.probability (· ≥ 1)) == some (5/6)
#guard opening.map (·.expectation (fun n => n)) == some 1
#guard (Deck.draw (· == "key") deck 5).isNone
end FiniteExamples.DrawCardsWithoutReplacement
```

Use `Deck.draw` for a uniformly chosen set of positions. Each position can appear once. Equal values in different positions count separately. The result is a `Distribution Nat` of match counts. Drawing zero cards yields zero matches with probability one. An overdraw returns `none`. The distribution counts matches without tracking draw order or returning the remaining cards.

`Deck.weights` keeps an entry for each count from zero through the hand size, including impossible counts with weight zero. For a valid hand of size H from N cards, let K = min(H, N − H). Compiled code uses O(N + H + 1) integer operations and O(K+1) working counters, plus the H+1 output entries. The cost of each multiplication and division grows with the size of the integers.

Use `Deck.probabilityAt test deck H k` for the probability of exactly k matches. It returns `some 0` for an impossible count and `none` for an overdraw. It skips building the distribution. `Deck.probabilityAt_eq` proves agreement with `Deck.draw` for every input.

Use `Deck.ways` for the number of hands with k matches. If M positions match and 0 ≤ k ≤ H, `Deck.ways_eq_binomial` gives the weight as C(M, k) × C(N − M, H − k), where C is `Deck.binomial`. For hands larger than half the deck, `Deck.weights` counts the positions left behind. By `Deck.complement_ways`, a hand with k matches leaves M − k matches when k ≤ M.

Use `Deck.hands` only for small examples. It enumerates hands in the original card order. `Deck.weights_sum` proves that the weights sum to the number of hands. `Deck.probability_eq` proves that a predicate on the match count gives the same probability as counting all qualifying hands and dividing by the total.

# Replay an ordered draw
%%%
tag := "finite-replay-an-ordered-draw"
%%%

Record a zero-based position in the remaining deck for each draw. Attach original positions with `zipIdx` when copies have the same value. Here the first ticket selects the second key. The next ticket selects the map, now at position one.

Import `Gamelib.Core.Deck.Encoding`.

```lean
namespace FiniteExamples.ReplayAnOrderedDraw
open Gamelib

def deck := ["key","map","key","coin"]
def log := [2,1]

#guard Deck.deal deck.zipIdx log ==
  some ⟨[("key",2),("map",1)],[("key",0),("coin",3)]⟩
#guard Deck.ticketsFor (List.range deck.length) [2,1] == some log
#guard Deck.ticketsFor deck ["key","map"] == some [0,0]
#guard Deck.deal deck [2,3] == none
#guard Deck.firstInvalid deck.length [2,3] == some (1,3)

def failure (tickets : List Nat) :=
  match Deck.dealChecked deck tickets with
  | .ok _ => none
  | .error bad => some bad

#guard (Deck.dealChecked deck log).toOption == some ⟨["key","map"],["key","coin"]⟩
#guard failure [2,3,99] == some (1,3)
#guard Deck.ticketsFor deck ["key","coin","key"] == some [0,2,1]
#guard Deck.ticketsFor deck ["key","key","key"] == none
end FiniteExamples.ReplayAnOrderedDraw
```

`Deck.deal` consumes supplied tickets. For random draws, supply a uniform ticket from zero through the current deck length minus one on each step. A bad ticket rejects the whole log. Use `Deck.dealChecked` to get either the complete deal or the first failing draw index and its ticket in one pass. Both numbers are zero-based. After ticket 2 removes a key, only positions 0 through 2 remain. Ticket 3 fails at draw index 1, so the replay stops before ticket 99.

Use `Deck.firstInvalid` to validate a log with just the initial deck size. `dealChecked_error_iff` proves that both checks report the same error. `dealChecked_toOption` proves that discarding the diagnostic gives the result of `deal`.

`Deck.deal_spec` proves that drawn and remaining cards together form a permutation of the original deck and that the remaining cards keep their relative order. `Deck.deal_append` lets you resume a replay from the remaining deck. Carry the existing position tags across turns.

`Deck.ticketsFor` converts a requested draw order to tickets. For repeated values it takes the first available copy. A request for a missing or exhausted card returns `none`. Use original position IDs to recover the exact tickets, as proved by `Deck.recover_tickets`.

`ticketsFor_iff` proves that a sequence can be encoded exactly when the deck contains enough copies of each value. `ticketsFor_exists_iff` proves that choosing the first available copy succeeds whenever any log can produce the requested sequence.

Compiled replay starts with list operations. Once the sum of zero-based tickets exceeds the original deck length, replay indexes the remaining cards if more tickets follow. A log of front draws never builds the index. For N cards and M valid tickets, replay takes O(N + M log(N + 1)) work in the worst case.

`ticketsFor` needs hashable cards and finds each copy by value. Import `Gamelib.Core.Deck` for both replay and {ref "finite-draw-cards-without-replacement"}[uniform hand probabilities].

# Exchange cards before the first turn
%%%
tag := "finite-exchange-hand"
%%%

Keep card 1. Return cards 2 and 3 in that order. After you remove card 2,
card 3 moves to position 1. Each ticket starts at zero and refers to the
cards left in that pile.

Import `Gamelib.Core.Deck.Replay`.

```lean
namespace FiniteExamples.Exchange
open Gamelib

def hand : Deck.Deal Nat := ⟨[1,2,3],[4,5,6]⟩
#guard Deck.redraw? hand [1,1] [2,0] == some ⟨[1,6,4],[5,2,3]⟩
#guard Deck.redraw? hand [1,2] [2,0] == none
#guard Deck.redraw? hand [1] [3] == none
#guard Deck.redraw? hand [1] [] == none
end FiniteExamples.Exchange
```

{name Gamelib.Deck.redraw?}`Deck.redraw?` draws replacements before it
adds returned cards to the reserve. Supply the same number of valid tickets
for each pile. {name Gamelib.Deck.redraw?_spec}`Deck.redraw?_spec` proves
that a successful exchange preserves both pile sizes and all card copies.
Set the exchange limit and shuffle rule in your game.

# Keep an indexed deck between turns
%%%
tag := "finite-indexed-deck"
%%%

Use `Deck.prepare` when the next ticket depends on a player's decision. Each successful draw returns the selected card and the next deck. Keep the original index to explore another choice from the same position.

Import `Gamelib.Core.Deck.Index`.

```lean
namespace FiniteExamples.IndexedDeck
open Gamelib

def initial := Deck.prepare ["map","key","key","coin","bell"].zipIdx

def branch := do
  let (first,afterFirst) ← initial.draw? 2
  let (second,afterSecond) ← afterFirst.draw? 2
  return (first,second,afterSecond.size,afterSecond.toList)

#guard branch == some (("key",2),("coin",3),3,[("map",0),("key",1),("bell",4)])
#guard (initial.draw? 2).map Prod.fst == some ("key",2)
#guard (initial.draw? initial.size).isNone
end FiniteExamples.IndexedDeck
```

The second ticket selects the coin that shifted into position 2. The original index still holds the second key there. `Index.draw?_result` proves that a successful draw removes exactly one occurrence and preserves survivor order. `Index.draw?_none_iff` characterizes the upper boundary.

Building the index takes linear work. Each draw follows one path through a balanced tree with counts of remaining cards. The path length is at most logarithmic in the original deck size. Read `size` directly and call `toList` only when you need the entire remaining deck. Materializing the survivors after each draw can take quadratic work over a full game.

# Encode long draw requests by card value
%%%
tag := "finite-encode-by-value"
%%%

Use `Deck.ticketsFor` for hashable cards. A request with more than eight cards builds an index, so many draws from deep in the deck stay fast.

Import `Gamelib.Core.Deck.Encoding`.

```lean
namespace FiniteExamples.EncodeByValue
open Gamelib

def cards := ["map","key","coin","key"]

#guard Deck.ticketsFor cards ["key","key"] == some [1,2]
#guard Deck.ticketsFor cards ["key","key","key"] == none

end FiniteExamples.EncodeByValue
```

The first key occupies position 1. Removing it shifts the second key from position 3 to position 2. The encoder chooses the first remaining copy and returns `none` if any request fails.

The index stores each card's original positions in draw order. With constant expected time per hash table operation, encoding M draws from N cards takes O(N + M log(N + 1)) expected work. Hash collisions can slow lookups without changing the result.

`Deck.Index.partitionPoint` finds the current position of a card from its original position. For a custom predicate, all false entries must precede all true entries. Under that condition, `Deck.Index.partitionPoint_eq` proves that the result equals the first matching index, or the deck size if no entry matches.

# Pick one event per group and shuffle the schedule
%%%
tag := "finite-pick-one-event-per-group-and-shuffle-the-schedule"
%%%

Schedule one event from each of four groups in weeks 2, 4, 6 and 9. Each group offers three cards. There are 81 ways to choose the four cards and 24 orders, giving 1,944 tickets.

Import `Gamelib.Core.Lineup.Schedule`, `Gamelib.Core.Lineup.Slot`.

```lean
namespace FiniteExamples.PickOneEventPerGroupAndShuffleTheSchedule
open Gamelib.Lineup

def events := [
  ["storm","fog","heat"],
  ["fair","concert","parade"],
  ["exam","debate","quiz"],
  ["repairs","inspection","blackout"]]
def weeks := [2,4,6,9]

def preview (ticket : Nat) := (schedule events weeks ticket).map fun log =>
  log.map fun (week,pick) => (week,pick.value)

#guard count events == 1944
#guard pickAt? events 2 1375 == some ⟨0,1,"fog"⟩
#guard matchesSlot (· == "fog") events 2 1375
#guard pickAt? events 4 1375 == none
#guard pickAt? events 2 1944 == none
#guard preview 1375 == some [(2,"exam"),(4,"blackout"),(6,"fog"),(9,"fair")]
#guard (schedule events weeks 1375).bind (ticketForSchedule events weeks) == some 1375
#guard scheduleIssue events [2,4,6] 0 == some (.slotCount 4 3)
#guard scheduleIssue events [2,4,4,9] 0 == some (.duplicate 4)
#guard scheduleIssue events weeks 1944 == some (.invalidTicket 1944 1944)
end FiniteExamples.PickOneEventPerGroupAndShuffleTheSchedule
```

Supply a uniform ticket from zero up to but excluding `count events`. Each ordered selection of positions then has probability 1/1944. With no groups and no slots, ticket zero produces the empty schedule.

Use `schedule` with one distinct key per group. Keys can identify weeks, rooms or player seats. The result preserves the supplied key order. Save the full record before projecting it to display values. `ticketForSchedule_iff` proves that a recovered ticket reproduces every key and pick in order.

To preview week 6, pass its zero-based position 2 to `pickAt?`. Ticket 1375 places entry 1 of group 0 there. Use `matchesSlot` to test the value directly. Both functions check the entire ticket without constructing the shuffled list. An invalid ticket or slot gives `none` from `pickAt?` and `false` from `matchesSlot`. The theorem `pickAt_eq` relates the lookup to indexing the full draw.

If `schedule` returns `none`, `scheduleIssue` checks the slot count first. Then it reports the first key that appears again later, the first empty group by zero-based index or a ticket outside the valid range. `scheduleIssue_spec` verifies the reported details. For a draw without keys, use `draw` and `ticketFor`.

`draw_iff` proves the ticket bounds. `draw_exists_iff` and `draw_unique` prove that every order containing one valid pick from each group has exactly one ticket. Equal values at different positions count separately. Keep each pick's zero-based group and entry indices for replay. `ticketFor_iff` proves that recovery succeeds exactly when the ticket reproduces the full record.

The decoder reads groups in input order. For each group it divides the ticket by the group size and uses the remainder as the entry index. It divides the quotient by the number of groups still to process, including this one. That remainder is the insertion position in the shuffled tail. Keep group and entry order stable when replaying saved tickets.

# Calculate event odds for one week
%%%
tag := "finite-calculate-event-odds-for-one-week"
%%%

A schedule places one event from each group in a uniformly shuffled order. One group has two rain entries and one fog entry. The other always gives rain. Either group is equally likely to occupy the first week, so the probability of rain is `(2/3 + 1)/2 = 5/6`.

Import `Gamelib.Core.Lineup.Probability`.

```lean
namespace FiniteExamples.CalculateEventOddsForOneWeek
open Gamelib.Lineup

def weather := [["rain","fog","rain"],["rain"]]

#guard count weather == 6
#guard slotCount (· == "rain") weather == 5
#guard slotProbability (· == "rain") weather 0 == some (5/6)
#guard slotProbability (· == "rain") weather 1 == some (5/6)
#guard slotProbability (· == "snow") weather 0 == some 0
#guard slotProbability (· == "rain") weather 2 == none
#guard slotProbability (· == "fog") [["fog"],[]] 0 == none
end FiniteExamples.CalculateEventOddsForOneWeek
```

`slotProbability` returns an exact fraction for a zero-based slot under uniform tickets. It returns `none` when the slot is out of range or any group is empty. The calculation visits each group once and keeps integer totals for schedules and matches. It never generates the schedule list.

`slotCount_eq` proves that every valid slot has the same matching ticket count. `slotProbability_eq` proves agreement with checking the selected slot on every ticket. Two weeks can still be dependent. In this example, fog in the first week guarantees rain in the second.

# Update event odds after an observation
%%%
tag := "finite-update-event-odds-after-an-observation"
%%%

Rain in the first week could have come from either group. Of the six equally likely tickets, five give rain in week one. Only one of those five gives fog in week two. Observing rain therefore changes the chance of fog in week two from `1/6` to `1/5`.

Import `Gamelib.Core.Lineup.Probability`.

```lean
namespace FiniteExamples.UpdateEventOddsAfterAnObservation
open Gamelib.Lineup

def weather := [["rain","fog","rain"],["rain"]]
def rain (s : String) := s == "rain"
def fog (s : String) := s == "fog"

#guard slotProbability fog weather 1 == some (1/6)
#guard jointProbability rain fog weather 0 1 == some (1/6)
#guard jointProbability fog rain weather 1 0 == some (1/6)
#guard jointProbability rain fog weather 0 0 == some 0
#guard jointProbability (· == "snow") rain weather 0 1 == some 0
#guard pairCount rain fog weather == 1
#guard conditionalProbability rain fog weather 0 1 == some (1/5)
#guard conditionalProbability fog rain weather 0 1 == some 1
#guard conditionalProbability fog fog weather 0 1 == some 0
#guard conditionalProbability (· == "snow") rain weather 0 1 == none
end FiniteExamples.UpdateEventOddsAfterAnObservation
```

Use `jointProbability` to ask how often both events happen. One of six tickets gives rain followed by fog. Swapping the two tests together with their slot indices preserves this probability, as `jointProbability_swap` proves. Snow never occurs, so the joint probability of snow followed by rain is zero.

For `conditionalProbability`, the first predicate and slot describe the observation. The second predicate and slot describe the event to predict. If the slots coincide, the same card must pass both tests. An impossible observation or invalid slot returns `none`. A possible observation that rules out the target returns `some 0`.

`pairCount` counts tickets satisfying both tests for any two distinct valid slots. The calculation tracks both individual counts and their joint count as each group enters the schedule. It needs no list of tickets. `pairCount_eq`, `jointProbability_eq` and `conditionalProbability_eq` prove agreement with testing every ticket under the uniform draw rule.
