import VersoManual
import Gamelib.Core.History
import Gamelib.Logic.Ranking
import Gamelib.Logic.Ranking.Ties
import Gamelib.Logic.Leaderboard.Basic
import Gamelib.Logic.Leaderboard.Index
import Gamelib.Logic.Leaderboard.Range
import Gamelib.Logic.RankRewards
import Gamelib.Simulation.Claims
import Gamelib.Simulation.Season
import Gamelib.Time.TimeTrial
import Gamelib.Time.TrialClock

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Time trials, leaderboards and seasons" =>

# Save a time trial after the final lap
%%%
tag := "systems-save-a-time-trial-after-the-final-lap"
%%%

A two-lap course requires the bridge and the tunnel in that order. The driver crosses the finish line before reaching the tunnel. The HUD still points to the tunnel, and the clock keeps running.

Import `Gamelib.Time.TimeTrial`.

```lean
namespace SystemsExamples.SaveATimeTrialAfterTheFinalLap
open Gamelib TimeTrial

inductive Gate where
  | bridge | tunnel
  deriving DecidableEq

def course : TimeTrial Gate := { gates := [.bridge,.tunnel], laps := 2 }
def old : Records := { lap := some 5, total := some 10 }

def missed : List (Crossing Gate) :=
  [⟨2,.gate .bridge⟩,⟨1,.finish⟩]
def rest : List (Crossing Gate) :=
  [⟨2,.gate .tunnel⟩,⟨2,.finish⟩,
   ⟨1,.gate .bridge⟩,⟨2,.gate .tunnel⟩,⟨1,.finish⟩]

#guard (course.run missed).next == some (.gate .tunnel)
#guard (course.finish old missed).isNone
#guard (course.run missed).resume rest == course.run (missed ++ rest)

def result := course.finish old (missed ++ rest)
#guard result.any fun r =>
  r.laps == [7,4] && r.total == 11 && r.delta == some 1 &&
    r.updated == ⟨some 4,some 10⟩
#guard course.finish old (missed ++ rest ++ [⟨10,.finish⟩]) == result
end SystemsExamples.SaveATimeTrialAfterTheFinalLap
```

Each crossing carries the active ticks since the preceding crossing or the start. Exclude paused time before submitting the event. Zero ticks allow simultaneous crossings in input order. Each event advances at most one mark, even when a route repeats a gate. Use a positive lap count. A course with no gates requires only a finish crossing per lap.

Use `State.resume` to continue from a saved state. `TimeTrial.run_append` proves that resuming after any prefix gives the same state as replaying the entire log. `TimeTrial.done_iff` requires the complete route as an ordered subsequence. `TimeTrial.frozen` proves that later crossings cannot change a completed run.

Save `Result.updated` for the course only when `finish` returns a result. The lap times add up to the elapsed ticks at the first valid finish of the last lap. The second lap improves the best lap by one tick, but the total is one tick slower than the old record. `delta` compares totals against the previous record. Negative values mean faster, zero means a tie, and `none` means there was no prior total. The caller chooses which saved records belong to this course.

# Read time trials from wall timestamps
%%%
tag := "systems-read-time-trials-from-wall-timestamps"
%%%

Start the trial at tick 10. Two overlapping pauses cover ticks 12 through 17. The checkpoint at 12 does not count. The same checkpoint at 18 counts, and the finish at 21 gives five active ticks.

Import `Gamelib.Time.TrialClock`.

```lean
namespace SystemsExamples.ReadTimeTrialsFromWallTimestamps
open Gamelib TimeTrial

def course : TimeTrial String := { gates := ["bridge"] }
def index := (PausePlan.prepare [⟨15,18,by decide⟩,⟨12,16,by decide⟩]).index

def first : Timeline Nat (Mark String) := [⟨12,.gate "bridge"⟩,⟨16,.finish⟩]
def rest : Timeline Nat (Mark String) := [⟨18,.gate "bridge"⟩,⟨21,.finish⟩]

def checkpoint := (course.beginAt 10).read index first
#guard checkpoint.toOption.any fun c =>
  c.state.elapsed == 2 && c.state.next == some (.gate "bridge")

def finalClock := checkpoint.bind fun c => c.read index rest
#guard finalClock.toOption.any fun c =>
  c.wall == 21 && (c.result {}).map Result.total == some 5

private def checkResult1 : Bool :=
  (course.beginAt 10).read index (first ++ [⟨14,.finish⟩]) matches
    .error ⟨16,14⟩
#guard checkResult1
end SystemsExamples.ReadTimeTrialsFromWallTimestamps
```

Use absolute timestamps for both the pause schedule and the log. Each pause includes its start and excludes its end. A paused mark contributes no route progress. The clock still counts the active ticks leading up to it. Simultaneous marks retain input order. Before the final finish, a timestamp earlier than the last reading returns `Rewind` with the previous and received timestamps. The clock ignores all input after the finish.

Keep the `TrialClock` in memory between batches and reuse the same schedule. `TrialClock.read_append` proves that splitting a log preserves both success and failure. `TrialClock.done_iff` checks route completion against the unpaused marks. `TrialClock.result_total` proves that the saved total equals the difference between the active clock readings at the start and finish.

# Verify a saved time trial against its log
%%%
tag := "systems-verify-a-saved-time-trial-against-its-log"
%%%

A saved run claims two three-tick laps. The total agrees with the race clock, but the crossings show laps of two and four ticks. Compare each split before updating personal records.

Import `Gamelib.Time.TrialClock`.

```lean
namespace SystemsExamples.VerifyASavedTimeTrialAgainstItsLog
open Gamelib TimeTrial

def course : TimeTrial String := { gates := ["bridge"], laps := 2 }
def start := course.beginAt 10
def index := (PausePlan.prepare [⟨13,15,by decide⟩]).index
def first : Timeline Nat (Mark String) := [⟨11,.gate "bridge"⟩,⟨12,.finish⟩]
def rest : Timeline Nat (Mark String) := [⟨16,.gate "bridge"⟩,⟨18,.finish⟩]

def saved : TrialClock.Snapshot := ⟨12,2,0,[2]⟩
#guard (start.read index first).toOption.map TrialClock.snapshot == some saved
#guard (start.restore index first saved).toOption.any fun clock =>
  (clock.read index rest).toOption.any fun finalClock =>
    (finalClock.result {}).map Result.total == some 6

private def checkResult1 : Bool :=
  start.restore index first {saved with remaining := 0} matches
    .error (.remaining 2 0)
#guard checkResult1
private def checkResult2 : Bool :=
  start.restore index (first ++ rest) ⟨18,0,0,[3,3]⟩ matches
    .error (.lap ⟨0,some 2,some 3⟩)
#guard checkResult2
end SystemsExamples.VerifyASavedTimeTrialAgainstItsLog
```

Store the wall timestamp, the number of remaining marks including finish lines and the ticks in the current lap. Also store the completed lap times in chronological order. `TrialClock.snapshot_injective` proves that these fields distinguish all states reachable from the same starting clock under the same pause plan.

Give `restore` the trusted starting clock, pause index and log up to the save point. It checks the replay for a timestamp reversal, then compares the fields in the order above. The first differing lap has a zero-based index, an expected time and a saved time. A missing side means that list ended. On success, `restore` returns the replayed clock. `TrialClock.restore_resume` proves that continuing from it matches uninterrupted replay.

The snapshot omits course identity and pause history. Keep those with the trusted replay inputs. This check cannot authenticate the log or distinguish different histories that lead to the same state.

# Rank personal bests and display ties
%%%
tag := "systems-rank-personal-bests-and-display-ties"
%%%

Ada and Zoe share first place. The display has room for one player, so it shows Ada first by ID. Zoe still sees her own first-place rank. Sam ranks third because two players scored higher.

Import `Gamelib.Logic.Leaderboard.Basic`.

```lean
namespace SystemsExamples.RankPersonalBestsAndDisplayTies
open Gamelib.Leaderboard

def scores : List (String × Int) :=
  [("Zoe",8), ("Sam",5), ("Ada",10), ("Zoe",10), ("Sam",4)]

#guard rows scores == [⟨"Ada",10,1⟩, ⟨"Zoe",10,1⟩, ⟨"Sam",5,3⟩]
#guard rankSorted (ordered scores) == rows scores
#guard view scores 1 "Zoe" == ⟨[⟨"Ada",10,1⟩],some ⟨"Zoe",10,1⟩⟩
#guard (view scores 0 "Sam").me == some ⟨"Sam",5,3⟩
#guard (view scores 5 "Pat").me == none
end SystemsExamples.RankPersonalBestsAndDisplayTies
```

Pass accepted results for one competition. `best` keeps the largest signed integer score per ID. `ordered` sorts by descending score and then ascending ID. `rows` assigns each player one plus the number of players with strictly higher scores. `view` limits the display by row count, even through a tie, and looks up the requested ID on the full board. `rows_perm` proves that changing submission order preserves the entire board.

If you already have one result per player in best-to-worst order, `rankSorted` assigns ranks in one pass. It preserves the supplied order within each tie. It does not sort, remove repeated IDs or check the order. `Direction.rankSorted_eq` proves the ranks agree with counting strictly better results when the input follows the scoring direction.

# Rank lower times first
%%%
tag := "systems-rank-lower-times-first"
%%%

Pass completed runs to `Leaderboard.lower.rows` in their original units. Lee improves from 13 ticks to 11. Jo never finishes, so the board has no entry for Jo.

Import `Gamelib.Time.TimeTrial`, `Gamelib.Logic.Leaderboard.Basic`.

```lean
namespace SystemsExamples.RankLowerTimesFirst
open Gamelib TimeTrial

def sprint : TimeTrial Unit := { gates := [] }
def runs : List (String × List (Crossing Unit)) :=
  [("Lee",[⟨13,.finish⟩]), ("Jo",[]), ("Kim",[⟨12,.finish⟩]), ("Lee",[⟨11,.finish⟩])]

def results := runs.filterMap fun (id,log) =>
  (sprint.finish {} log).map fun r => (id,r.total)

#guard Leaderboard.lower.rows results == [⟨"Lee",11,1⟩, ⟨"Kim",12,2⟩]
#guard (Leaderboard.lower.view results 1 "Kim").me == some ⟨"Kim",12,2⟩
#guard (Leaderboard.lower.view results 1 "Jo").me == none
end SystemsExamples.RankLowerTimesFirst
```

Use `lower` for times, move counts or penalties and `higher` for points or distances. Both directions keep the submitted value type, including `Nat`, `Int` and `Rat`. The value type needs a linear order with decidable comparisons and equality. Player IDs also need a hash function. Ties use ascending ID order in both directions.

# Reuse a leaderboard across player queries
%%%
tag := "systems-reuse-a-leaderboard-across-player-queries"
%%%

Build an index from accepted scores. Reuse it for personal lookups, pages and the rows around a player. {ref "systems-merge-a-batch-of-new-scores"}[Merge new scores] when more results arrive.

Import `Gamelib.Logic.Leaderboard.Index`.

```lean
namespace SystemsExamples.ReuseALeaderboardAcrossPlayerQueries
open Gamelib.Leaderboard

def scores : List (String × Nat) :=
  [("Ada",10), ("Zoe",10), ("Sam",5), ("Kim",3), ("Ada",8)]
def board := higher.index scores

#guard board.position "Zoe" == some 1
#guard board.lookup "Zoe" == some ⟨"Zoe",10,1⟩
#guard board.page 1 2 == [⟨"Zoe",10,1⟩, ⟨"Sam",5,3⟩]
#guard board.around "Zoe" 1 == some [⟨"Ada",10,1⟩, ⟨"Zoe",10,1⟩, ⟨"Sam",5,3⟩]
#guard board.around "Pat" 1 == none
#guard board.view 1 "Sam" == higher.view scores 1 "Sam"
end SystemsExamples.ReuseALeaderboardAcrossPlayerQueries
```

Zoe shares rank one with Ada and occupies the second row. Use the zero-based `position` to scroll to Zoe. Subtracting one from her rank would select Ada.

`page offset count` returns up to `count` rows with their original ranks. `around player radius` includes the player and up to `radius` neighbors on each side. At an edge it returns a shorter window. A missing player gives `none`. `Index.around_player` proves that the requested player appears at offset `min position radius` in this window.

The index stores the sorted rows in an array and maps player IDs to offsets. `Direction.view_eq` proves that indexed and direct views agree for every limit and player in either scoring direction.

# Include every player tied at a cutoff
%%%
tag := "systems-include-every-player-tied-at-a-cutoff"
%%%

The podium has room for two names. The prize goes to everyone ranked first or second. Three players share second place, so four players qualify.

Import `Gamelib.Logic.Leaderboard.Range`.

```lean
namespace SystemsExamples.IncludeEveryPlayerTiedAtACutoff
open Gamelib.Leaderboard

def scores : List (String × Nat) :=
  [("Zoe",12), ("Ada",10), ("Pat",10), ("Sam",10), ("Kim",8)]
def board := higher.index scores
#guard (board.page 0 2).map Row.player == ["Zoe","Ada"]
#guard (board.ranks 1 2).map Row.player == ["Zoe","Ada","Pat","Sam"]
#guard board.rankCount 1 2 == 4
#guard board.rankCount 3 4 == 0
#guard board.rankOffset 3 == 4
#guard board.ranks 3 4 == []
#guard board.ranks 5 5 == [⟨"Kim",8,5⟩]
end SystemsExamples.IncludeEveryPlayerTiedAtACutoff
```

`ranks lo hi` includes both endpoints and keeps global competition ranks. A reversed interval or a range containing only skipped ranks returns no rows. Both boundaries use binary search. To count qualifiers without copying rows, use `rankCount lo hi`. It subtracts the offset at `lo` from the offset at `hi + 1`. Each offset counts players strictly above that rank in the standings. `Direction.rankCount_eq` proves the count equals the number of rows that pass the same rank filter.

`Direction.ranks_eq` proves that the slice equals filtering the full standings by rank in either scoring direction. `Index.rankOffset_eq` gives the count for any index with nondecreasing ranks.

# Budget rank rewards with ties
%%%
tag := "systems-budget-rank-rewards-with-ties"
%%%

Pay 100 coins for first place, 50 for second and 20 for third. Every player also gets five coins. Three players share second place, so nobody gets the third-place prize.

Import `Gamelib.Logic.RankRewards`.

```lean
namespace SystemsExamples.BudgetRankRewardsWithTies
open Gamelib Leaderboard

def board := higher.index
  [("Zoe",12), ("Ada",10), ("Pat",10), ("Sam",10), ("Kim",8)]
def prizes : List (Band Nat) :=
  [⟨"first",1,some 2,100⟩, ⟨"second",2,some 3,50⟩,
   ⟨"third",3,some 4,20⟩, ⟨"participation",1,none,5⟩]

#guard prizes.map board.rewardCount == [1,3,0,5]
#guard board.rewardBudget prizes id == 275
#guard grants board.board.toList prizes ==
  [("Zoe",100), ("Zoe",5), ("Ada",50), ("Ada",5), ("Pat",50),
   ("Pat",5), ("Sam",50), ("Sam",5), ("Kim",5)]
#guard (board.update [("Kim",10)]).rewardBudget prizes id == 325
end SystemsExamples.BudgetRankRewardsWithTies
```

A `Band` includes its first rank and excludes its stop. Use `none` to include all remaining ranks. Empty and reversed bands pay nobody. Every matching rule pays once per player, including duplicate rules. `grants` lists the awards in board order and then table order. It does not record claims.

`rewardBudget` searches the rank boundaries of each band without building the grant list. For a reward with several resources, supply a cost function for each resource. For example, use `Prod.fst` for coins and `Prod.snd` for tickets in a pair of natural numbers. `Direction.rewardBudget_eq` proves that the budget equals the sum of that cost over the grants.

# Close a season after a submission grace period
%%%
tag := "systems-close-a-season-after-a-submission-grace-period"
%%%

Play runs from tick 10 through 19. Allow three more ticks for results to arrive. A run finished at 19 can arrive at 22. A run finished at 20 belongs outside this season, even if it arrives before settlement.

Import `Gamelib.Simulation.Season`, `Gamelib.Logic.RankRewards`.

```lean
namespace SystemsExamples.CloseASeasonAfterASubmissionGracePeriod
open Gamelib

def season : Season := {play := ⟨10,20,by decide⟩, grace := 3}
abbrev Key := String × Nat
def verify (_ : Key) (result : Timed Nat Nat) := some result
def log : Timeline Nat (Key × Timed Nat Nat) :=
  [⟨22,("Ada",1),⟨19,80⟩⟩, ⟨14,("Sam",1),⟨13,70⟩⟩,
   ⟨21,("Kim",1),⟨20,95⟩⟩, ⟨23,("Sam",2),⟨19,90⟩⟩]

#guard season.accepted verify 20 log == [(("Sam",1),70)]
#guard season.settle verify 22 log == none
def finalScores := (season.settle verify 23 log).map fun results =>
  results.map fun (key,score) => (key.1,score)
#guard finalScores == some [("Sam",70),("Ada",80)]
#guard finalScores.map (fun scores =>
  (Leaderboard.higher.index scores).rewards [⟨"winner",1,some 2,100⟩] "Ada") == some [100]
end SystemsExamples.CloseASeasonAfterASubmissionGracePeriod
```

The outer timestamp is the trusted receipt time. This example supplies verified results directly. For raw submissions, have `verify` return the finish tick and score after checking the run, or `none` on failure. Receipt must fall on or after the finish and strictly before `play.stop + grace`. Use zero grace to close both windows together.

`accepted` sorts visible records by receipt time. The first valid submission per key wins, with input order breaking equal-time ties. `Season.accepted_prefix` proves that reading a fixed log through a later tick only appends accepted records. Rankings can still change as new scores arrive.

`settle` returns `none` until the deadline and `some []` for a closed season with no accepted scores. `Season.settled_stable` proves that appending receipts timestamped at or after the deadline preserves the result. Backdated imports can change it. Keep the settled data and rules together for {ref "systems-claim-a-season-reward-as-one-bundle"}[reward claims].

# Reject backdated submissions during live play
%%%
tag := "systems-reject-backdated-submissions-during-live-play"
%%%

Supply one trusted receipt tick per batch. Keep the returned ledger for the next call. A retry at the same tick returns the first accepted score. A batch with an earlier tick cannot insert a new winner.

Import `Gamelib.Simulation.Season`.

```lean
namespace SystemsExamples.RejectBackdatedSubmissionsDuringLivePlay
open Gamelib

def race : Season := {play := ⟨10,20,by decide⟩, grace := 3}
def verify (_ : String) (result : Timed Nat Nat) := some result
def start := race.beginLedger verify
def first := start.ingest 21 [("Ada",⟨19,80⟩)]
def retry := first.1.ingest 21 [("Ada",⟨19,90⟩), ("Sam",⟨18,70⟩)]
#guard retry.2.toOption == some [.replayed "Ada" 80, .accepted "Sam" 70]
private def checkResult1 : Bool :=
  (retry.1.ingest 20 [("Kim",⟨18,95⟩)]).2 matches .error .backdated
#guard checkResult1
#guard retry.1.settlement == none

def finalLedger := retry.1.advance race.deadline
#guard finalLedger.settlement == some [("Ada",80), ("Sam",70)]
private def checkResult2 : Bool :=
  (finalLedger.ingest 22 [("Kim",⟨18,95⟩)]).2 matches .error .closed
#guard checkResult2
end SystemsExamples.RejectBackdatedSubmissionsDuringLivePlay
```

Use `advance` when the clock moves without submissions. The first call to `advance` or `ingest` at or beyond the deadline freezes the results. *Keep the returned state even on a closed batch*, because that call may have closed the season. Once frozen, every submission returns `.closed` and preserves the ledger. Earlier clock readings cannot reopen it.

The ledger keeps the last tick, receipts and accepted results in reverse order internally. It processes only the incoming batch. Read `results` for acceptance order or use `book.lookup` for one key. `Ledger.tracks_ingest` and `advance_tracks` preserve agreement with the admitted log. `results_eq` and `settlement_eq` connect those states to full replay. These guarantees assume one sequence of updates with a trusted clock. Restoring an older ledger can lose later receipts.

# Claim a season reward as one bundle
%%%
tag := "systems-claim-a-season-reward-as-one-bundle"
%%%

Sam shares second place. His wallet holds 10 coins and can hold 60. The 50-coin prize fits, but the five participation coins would overflow. Reject both credits and let him try again after spending five coins.

Import `Gamelib.Logic.RankRewards`, `Gamelib.Simulation.Claims`.

```lean
namespace SystemsExamples.ClaimASeasonRewardAsOneBundle
open Gamelib Leaderboard

def finalBoard := higher.index [("Zoe",12), ("Ada",10), ("Sam",10)]
def prizes : List (Band Nat) :=
  [⟨"second",2,some 3,50⟩, ⟨"participation",1,none,5⟩]
def rewards (season : Nat) :=
  if season = 7 then finalBoard.rewards prizes "Sam" else []
#guard rewards 7 == [50,5]

def wallet : Gamelib.System Nat Nat Nat :=
  ⟨10,fun balance spend => some ⟨balance - spend,[]⟩⟩
def credit (_ : Nat) (balance coins : Nat) : Option (Change Nat Nat) :=
  if balance + coins ≤ 60 then some ⟨balance + coins,[coins]⟩ else none

def plan := Claims.bundles wallet rewards credit
def result := (plan.system []).replay [.inr 7, .inl 5, .inr 7, .inr 7]
#guard result.map Change.state == some (60,[7])
#guard result.map Change.signals == some
  [.denied 7 .blocked, .source 50, .source 5, .granted 7, .denied 7 .paid]
end SystemsExamples.ClaimASeasonRewardAsOneBundle
```

Freeze the standings and prize rules at season close. `Direction.rewards_eq` proves that the personal lookup preserves every matching entry in the full grant list, including repeats. This wallet belongs to one player. Use a player and season pair as the receipt key for shared accounts.

`Claims.bundles` takes a game, a reward list per key and a transition for one item. An empty list is locked. A nonempty list earns one receipt after every item succeeds. `Claims.bundles_rollback` proves that a failed item leaves the state and receipts unchanged and emits only the denial. Apply external effects only from the returned signals. Save the resulting wallet and receipts together.

# Merge a batch of new scores
%%%
tag := "systems-merge-a-batch-of-new-scores"
%%%

Use `Index.update` when new results arrive for the same competition. Keep the returned index for the next batch. The index remembers whether higher or lower values win.

Import `Gamelib.Logic.Leaderboard.Index`.

```lean
namespace SystemsExamples.MergeABatchOfNewScores
open Gamelib.Leaderboard

def opening : List (String × Nat) := [("Ada",10),("Zoe",10),("Sam",5)]
def board := higher.index opening
def batch : List (String × Nat) := [("Sam",10),("Sam",8),("Zoe",12),("Pat",10)]
def nextBoard := board.update batch

#guard nextBoard.page 0 4 ==
  [⟨"Zoe",12,1⟩,⟨"Ada",10,2⟩,⟨"Pat",10,2⟩,⟨"Sam",10,2⟩]
#guard nextBoard.view 2 "Sam" == higher.view (opening ++ batch) 2 "Sam"
#guard (nextBoard.update batch).board == nextBoard.board
end SystemsExamples.MergeABatchOfNewScores
```

The update sorts the personal bests in the incoming batch. If nobody joins or improves, it returns the existing index. Otherwise it merges the changes with the retained rows and recomputes ranks and offsets in display order. It does not read older submissions. `Direction.update_eq` proves that the entire index equals a rebuild from the concatenated submissions.

The index keeps one value per player. If a score is revoked or the scoring direction changes, rebuild from the accepted history so earlier attempts can count again.

# Count votes for the next map
%%%
tag := "systems-plurality"
%%%

Players can vote for maps 4 and 2. Map 9 has closed.
Count repeated votes. List each winning map once, in menu order.

Import `Gamelib.Logic.Ranking`.

```lean
namespace RankingExamples.Maps
open Gamelib

def menu := [4,2,4]
def votes := [2,9,9,4,9]
def leaders := plurality menu votes
#guard leaders == [4,2]
#guard leaders.head? == some 4
#guard plurality menu votes 2 == []
#guard plurality menu [] == []
#guard plurality menu [] 0 == [4,2]
end RankingExamples.Maps
```

Use {name Gamelib.plurality}`plurality` to keep all ties. Take the first result if menu order breaks a tie.
Use a minimum of zero to include all eligible maps when no vote is valid.
The minimum applies to votes per map. Check voter identities before you count votes if each player has one vote.
Use {name Gamelib.mem_plurality}`mem_plurality` to prove that a map qualifies.

# Find the largest producers by volume
%%%
tag := "systems-producer-volume"
%%%

Use deliveries from the last twelve months. Each pair gives a producer ID and a quantity in tonnes.
Producer 4 makes two deliveries. Producer 2 delivers the same total in one trip. Producer 9 is ineligible.

Import `Gamelib.Logic.Ranking`.

```lean
namespace SystemsExamples.ProducerVolume
open Gamelib

def deliveries : List (Nat × Nat) := [(4,3),(9,50),(2,8),(4,5)]
#guard voteWeight deliveries 4 == 8
#guard weightedPlurality [2,4,2] deliveries 8 == [2,4]
#guard weightedPlurality [2,4] deliveries 9 == []
end SystemsExamples.ProducerVolume
```

Filter by date and product before you call {name Gamelib.weightedPlurality}`weightedPlurality`.
Each delivery adds its full quantity. The result lists each leader once in eligibility order.
Use {name Gamelib.mem_weightedPlurality}`mem_weightedPlurality` to prove that a producer qualifies.
When each row has weight one, {name Gamelib.weightedPlurality_ones}`weightedPlurality_ones` proves that both counts give the same list.

# Rank players by results within a tie
%%%
tag := "systems-rank-by-ties"
%%%

Three players share the lead. Count only wins against other leaders.
Player 1 beat player 4, but player 4 has a lower score.

Import `Gamelib.Logic.Ranking.Ties`.

```lean
namespace RankingExamples.Ties
open Gamelib

def players := [1,4,3,2]
def points (p : Nat) : Int := if p == 4 then 3 else 5
def games := [(1,4),(2,1),(3,1),(2,3)]
def withinGroup (group : List Nat) (p : Nat) : Int :=
  -((group.countP fun q => games.contains (p,q)) : Int)

#guard tieKeys (fun p => -points p) withinGroup players ==
  [(1,-5,0),(4,-3,0),(3,-5,-1),(2,-5,-2)]
#guard rankByTies (fun p => -points p) withinGroup players == [2,3,1,4]
end RankingExamples.Ties
```

Use {name Gamelib.tieKeys}`tieKeys` to inspect the two keys for each player.
Use primary keys with lawful equality. The secondary rule receives all players with the same primary key in input order.
Use {name Gamelib.rankByTies}`rankByTies` for ascending order. Negate signed scores to put higher values first.
If both keys match, the players keep their input order.

# Finish before a signal
%%%
tag := "systems-before-cutoff"
%%%

A player must clear the board before a bell rings. Record one pair
per frame. The first flag marks a clear board. The second marks the bell.

Import `Gamelib.Core.History`.

```lean
namespace RankingExamples.Bell
open Gamelib

def award (frames : List (Bool × Bool)) :=
  beforeCutoff? Prod.fst Prod.snd frames

#guard award [(false, false)] == none
#guard award [(true, false), (false, true)] == some true
#guard award [(false, true), (true, false)] == some false
#guard award [(true, true)] == some false
end RankingExamples.Bell
```

Pass frames to {name Gamelib.beforeCutoff?}`beforeCutoff?` in play order.
Keep simultaneous signals in one frame. The bell wins a tie.
{name Gamelib.beforeCutoff?_eq_true_iff}`beforeCutoff?_eq_true_iff` compares
the first matching positions. The player can win before the log contains
a bell. {name Gamelib.beforeCutoff?_eq_none_iff}`beforeCutoff?_eq_none_iff`
identifies logs with neither signal. Use
{name Gamelib.beforeCutoff?_append}`beforeCutoff?_append` to combine two
batches. Keep the first result unless it is `none`.

# Track the current and best streak
%%%
tag := "systems-count-streaks"
%%%

Count hits in play order. A miss ends the current run. A later hit starts
a new run. Keep the longest run for the results screen.

Import `Gamelib.Core.History`.

```lean
namespace RankingExamples.Streaks
open Gamelib

def counts := streaks (· == "hit") ["hit", "hit", "miss", "hit"]
#guard counts.current == 1
#guard counts.best == 2
#guard counts.step false == ⟨0, 2⟩
#guard (counts.step true).step true == ⟨3, 3⟩

def points := weightedStreaks Prod.fst Prod.snd
  [(true, 4), (true, 0), (true, 5), (false, 10), (true, 2)]
#guard points.current == 2
#guard points.best == 9
#guard points.weightedStep true 8 == ⟨10, 10⟩

def attempts := keyStreaks id [some 3, some 3, some 8, none, some 8]
#guard attempts.counts == ⟨1, 2⟩
#guard (attempts.step (some 8)).counts == ⟨2, 2⟩

end RankingExamples.Streaks
```

Use {name Gamelib.keyStreaks}`keyStreaks` to count repeated answers. A new
answer starts a run at one. A missing answer breaks the run. The two
answers of 8 in the example are on opposite sides of a break. Use
{name Gamelib.KeyStreak.step}`KeyStreak.step` to continue with the next answer.
{name Gamelib.keyStreaks_best_iff}`keyStreaks_best_iff` shows that a positive
target requires one answer to reach that target on its own.

{name Gamelib.streaks_current}`streaks_current` gives the length of the accepted
suffix. Use {name Gamelib.streaks_best_iff}`streaks_best_iff` to check whether
a run reached a target at any point. Both results hold for every finite history.

To add points per hit, use {name Gamelib.weightedStreaks}`weightedStreaks`.
A hit for zero points keeps the run open. A miss discards its points and ends
the run. The best total in the example is 9. The next hit adds 8 to the current
2 points and sets a new record.

{name Gamelib.weightedStreaks_unit}`weightedStreaks_unit` gives the same counts
as {name Gamelib.streaks}`streaks` when each hit earns one point.
Use {name Gamelib.weightedStreaks_append}`weightedStreaks_append` to continue
from the previous totals when another batch arrives.

# Average recent valid times
%%%
tag := "systems-recent-mean"
%%%

Keep attempts in time order. A false start has no time.
Remove it before you select the last two results.

Import `Gamelib.Core.History`.

```lean
open Gamelib
namespace RankingExamples.Recent
def attempts : List (Option Rat) := [some 190, some 145, none, some 150]
def times := recent 2 (attempts.filterMap id)
#guard times == [145,150]
#guard recent 2 (times ++ [148]) == [150,148]
#guard recent 0 times == []
#guard recentMean? 2 (attempts.filterMap id) == some (295/2)
#guard recentMean? 2 [145] == some 145
#guard recentMean? 2 [] == none
end RankingExamples.Recent
```

Use {name Gamelib.recent}`recent` to keep the latest results in time order.
It keeps repeated values. A zero limit gives an empty list.
With a fixed limit, you can discard older results before you add the next batch.
See {name Gamelib.recent_append}`recent_append`.

Use {name Gamelib.recentMean?}`recentMean?` for an exact mean.
A zero limit or an empty list gives no result.

# Keep replay blocks within a memory budget
%%%
tag := "systems-recent-within"
%%%

Store one block per minute, oldest first. Each value gives the block size in bytes.
Keep at most three minutes. Then apply a budget of seven bytes.

Import `Gamelib.Core.History`.

```lean
open Gamelib
namespace RankingExamples.Replay
def blocks := recent 3 [1,2,3,4]
#guard recentWithin id 7 blocks == [3,4]
#guard recentWithin id 6 blocks == [4]
#guard recentWithin id 3 blocks == []
#guard recentWithin id 0 [2,0,0] == [0,0]
end RankingExamples.Replay
```

At six bytes, you cannot skip the three-byte block to fit the older one.
At zero bytes, you can still keep trailing entries with no cost.
{name Gamelib.recentWithin_le}`recentWithin_le` proves the cost bound.
{name Gamelib.recentWithin_maximal}`recentWithin_maximal` proves that the result contains every suffix that fits.
