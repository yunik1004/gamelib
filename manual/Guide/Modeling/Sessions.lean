import VersoManual
import Gamelib.Core.Ramp
import Gamelib.Simulation.ReadyCheck
import Gamelib.Simulation.Submission
import Gamelib.Simulation.ReadyCheck.Delivery
import Gamelib.Simulation.Session
import Gamelib.Simulation.TeamRoster
import Gamelib.Simulation.Undo
import Gamelib.Simulation.ScoreRace
import Gamelib.Time.Clock
import Gamelib.Time.Pulse.Duration

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Sessions and interaction" =>
%%%
tag := "modeling-sessions-and-interaction"
%%%

# Check team assignments and scores
%%%
tag := "modeling-team-assignments"
%%%

Before you assign teams, check the party with {name Gamelib.TeamRoster.partyFits}`partyFits`.
Set a positive minimum and an inclusive maximum. Supply each active player ID once.

Import `Gamelib.Simulation.TeamRoster`.

```lean
open Gamelib

#guard TeamRoster.partyFits 2 4 [1,2,3]
#guard !TeamRoster.partyFits 2 4 [1]
#guard !TeamRoster.partyFits 2 4 [1,2,1]
#guard !TeamRoster.partyFits 0 4 [1]
```

{name Gamelib.TeamRoster.partyFits_iff}`partyFits_iff` gives the size and uniqueness conditions.
The next check assigns three players to two sides. One side has two slots. The other has one.
Compare the team lists with the players who joined.

Continue in the same file.

```lean
namespace ModelingExamples.TeamScores
open Gamelib

def sides : TeamRoster String Nat := ⟨[("Blue",[3,1]),("Red",[2])]⟩
def seats := [("Red",1),("Blue",2)]
def joined := [1,2,3]
#guard sides.fits seats joined
#guard !(TeamRoster.mk [("Blue",[3,1]),("Red",[1])]).fits seats joined
#guard sides.totals (fun p => p * 2) == [("Blue",8),("Red",4)]

example (points : Nat → Int) :
    ((sides.totals points).map Prod.snd).sum = (joined.map points).sum :=
  sides.sum_totals (sizes := seats) (expected := joined) (by decide) points
end ModelingExamples.TeamScores
```

{name Gamelib.TeamRoster.fits}`fits` accepts different orders for the assignment and the expected lists.
The second assignment puts player 1 on both teams and omits player 2.
{name Gamelib.TeamRoster.totals}`totals` counts every seat, so check the assignment first.
{name Gamelib.TeamRoster.sum_totals}`sum_totals` proves that grouping preserves the sum for a valid assignment.
The proof does not establish that a score was earned.

Use {name Gamelib.TeamRoster.fitsWithin}`fitsWithin` when one player can use several seats.
Player 3 needs two seats. Blue needs three seats for two players.
Red can leave one seat empty. Each player must appear once.

Continue in the same file.

```lean
namespace ModelingExamples.TeamScores
open Gamelib

def seatCost (p : Nat) := if p == 3 then 2 else 1
def limits := [("Red",2),("Blue",3)]
#guard sides.fitsWithin limits joined seatCost
#guard !sides.fitsWithin [("Blue",2),("Red",2)] joined seatCost
#guard sides.fitsWithin [("Blue",2),("Red",2)] joined
end ModelingExamples.TeamScores
```

The last check uses one seat per player.
{name Gamelib.TeamRoster.sum_totals_of_fitsWithin}`sum_totals_of_fitsWithin` preserves the sum of scores even if the seat costs differ.

# Replace a player in the same seat
%%%
tag := "modeling-party-substitution"
%%%

Player 5 leaves a three-player party. Player 9 takes the middle seat.
Keep the other players in place so their controller assignments stay valid.

Import `Gamelib.Simulation.TeamRoster`.

```lean
namespace ModelingExamples.Replacement
open Gamelib

def seats := [2,5,7]
#guard TeamRoster.substitute? seats 5 9 == some [2,9,7]
#guard TeamRoster.substitute? seats 4 9 == none
#guard TeamRoster.substitute? seats 5 2 == none
#guard TeamRoster.substitute? seats 5 5 == none
#guard TeamRoster.substitute? [2,5,2] 5 9 == none
end ModelingExamples.Replacement
```

{name Gamelib.TeamRoster.substitute?}`TeamRoster.substitute?` requires
distinct IDs. The outgoing player must have a seat. The incoming player
must have none. Check whether the match allows substitutions before
you change the roster. A returning player can reclaim an existing seat
without a substitution.

With lawful equality and a compatible hash,
{name Gamelib.TeamRoster.substitute?_eq_some}`substitute?_eq_some` gives
the exact seat order. {name Gamelib.TeamRoster.partyFits_substitute}`partyFits_substitute`
proves that the same size limits apply before and after the change.

# Check the winning margin
%%%
tag := "modeling-winning-margin"
%%%

The first side to reach three points must also lead by two.
A score of three to two keeps the game open. A fourth point for the leader ends it.

Import `Gamelib.Simulation.ScoreRace`.

```lean
namespace ModelingExamples.WinningMargin
open Gamelib

def roundRule : ScoreRace := {target := 3, margin := 2}
def rallies : List ScoreRace.Side := [.left,.right,.left,.right,.left,.left]
#guard roundRule.winner (3,2) == none
#guard roundRule.winner (4,2) == some .left
#guard roundRule.game.endpoint (0,0) rallies == some (4,2)
#guard roundRule.game.rejectsLast (rallies ++ [.right])

#guard roundRule.award (2,2) .left 3 == some (5,2)
#guard roundRule.weightedGame.endpoint (2,2) [(.left,3)] == some (5,2)
#guard roundRule.game.endpoint (2,2) [.left,.left,.left] == none
#guard roundRule.weightedGame.endpoint (2,2) [(.left,0)] == none
end ModelingExamples.WinningMargin
```

{name Gamelib.ScoreRace.first_terminal}`first_terminal` proves that every shorter prefix of an accepted recording has no winner.
{name Gamelib.ScoreRace.rejects_after_win}`rejects_after_win` rules out another point after a win.
A recording can end before either side wins. Check the final pair with {name Gamelib.ScoreRace.winner}`winner`.

At two points each, one three-point award gives a final score of five to two.
{name Gamelib.ScoreRace.award}`award` adds the full amount in one step.
If you enter three separate points, the second ends the game and the third fails.
Use {name Gamelib.ScoreRace.weightedGame}`weightedGame` to preserve each award in a recording.
Each amount must be positive.

# Check a series of sets
%%%
tag := "modeling-score-series"
%%%

The first side to win two sets wins the match.
Each set starts at zero. A side needs three points and a lead of two to win a set.
Keep the same side for each player throughout the match.

Import `Gamelib.Simulation.ScoreRace`.

```lean
namespace ModelingExamples.SetSeries
open Gamelib

def setRule : ScoreRace := {target := 3, margin := 2}
def matchRule : ScoreRace := {target := 2}
def contest := matchRule.series setRule
def closeSet : List ScoreRace.Side := [.left,.right,.left,.right,.left]
def sweep : List ScoreRace.Side := [.right,.right,.right]
def results := [sweep,closeSet ++ [.left],sweep]

#guard setRule.complete? closeSet == none
#guard contest.rejectsLast [sweep,closeSet]
#guard contest.rejectsLast [sweep ++ [.left]]
#guard contest.endpoint (0,0) results == some (1,2)
#guard contest.rejectsLast (results ++ [sweep])
end ModelingExamples.SetSeries
```

At three to two, {name Gamelib.ScoreRace.complete?}`complete?` returns `none`.
One more point for the leader completes the set.
{name Gamelib.ScoreRace.series}`series` also rejects a set with points after its win.
{name Gamelib.ScoreRace.series_endpoint}`series_endpoint` proves that valid sets give the same match score as their winners in order.
{name Gamelib.ScoreRace.series_rejects_after_win}`series_rejects_after_win` rules out another set after the match ends.

# Check a win rate
%%%
tag := "modeling-win-rate"
%%%

Pass the number of wins first and the number of matches second.
A player with no matches has no win rate. Four losses give a rate of zero.

Import `Gamelib.Core.Ramp`.

```lean
namespace ModelingExamples.WinRate
open Gamelib

#guard proportion? 0 0 == none
#guard proportion? 0 4 == some 0
#guard proportion? 3 4 == some (3/4)
#guard proportion? 5 4 == none

example (wins matchesPlayed : Nat) (rate : Rat)
    (found : proportion? wins matchesPlayed = some rate) :
    0 ≤ rate ∧ rate ≤ 1 :=
  proportion?_bounds found

end ModelingExamples.WinRate
```

{name Gamelib.proportion?_none_iff}`proportion?_none_iff` identifies both invalid inputs.
{name Gamelib.proportion?_of_le}`proportion?_of_le` gives the exact fraction for valid counts.
For elapsed time, {name Gamelib.Ramp.fraction}`Ramp.fraction` takes the duration first and clamps late samples.

# Count night hours across sessions
%%%
tag := "modeling-night-hours"
%%%

Use one tick per hour. The first night starts at hour 22 and lasts eight hours.
The second starts at hour 46. Keep the same clock across both sessions.
{name Gamelib.Cycle.Pulse.activeTicks}`Cycle.Pulse.activeTicks` includes the
start of a session and excludes its stop.

Import `Gamelib.Time.Pulse.Duration`.

```lean
namespace SessionExamples.Night
open Gamelib

def night : Cycle.Pulse := ⟨⟨22,24,by decide⟩,8⟩
def early : Window := {start := 20, stop := 26}
def late : Window := {start := 46, stop := 48}

#guard night.activeTicks early == 4
#guard night.activeTicks late == 2
#guard night.activeTicks early + night.activeTicks late == 6
#guard night.activeTicks {start := 30, stop := 46} == 0

end SessionExamples.Night
```

The two sessions do not overlap. If the logs share hours, merge those intervals
before you add the results. Within one window, each tick counts at most once.
{name Gamelib.Cycle.Pulse.activeTicks_eq_countP}`Cycle.Pulse.activeTicks_eq_countP`
proves that the result agrees with checking each tick.

# Check the time between cooperative inputs
%%%
tag := "modeling-cooperative-inputs"
%%%

Two players press switches in round 4. Both inputs must arrive within two ticks on the same clock.
The input list can start with either player.

Import `Gamelib.Simulation.Submission`.

```lean
namespace ModelingExamples.Switches
open Gamelib

def pair (later : Nat) : List (Submission String Nat) :=
  [⟨"Blue",4,later⟩,⟨"Red",4,10⟩]
def collect := collectRoundWithin (C := Nat) ["Red","Blue"] 4 id 2
#guard collect (pair 12) == some [("Red",10),("Blue",12)]
#guard collect (pair 13) == none
#guard collect [⟨"Red",4,10⟩,⟨"Red",4,11⟩] == none
end ModelingExamples.Switches
```

{name Gamelib.collectRoundWithin}`collectRoundWithin` returns the choices in roster order.
It applies the same checks as {name Gamelib.collectRound}`collectRound`.
Supply a function that reads the tick of each choice. The example uses the tick as the choice.
{name Gamelib.collectRoundWithin_iff}`collectRoundWithin_iff` covers all pairs of choices in the result.
It does not measure clock drift or transport delay.


# Collect rematch votes
%%%
tag := "modeling-rematch"
%%%

Keep one vote per player while the results screen is open. A repeated vote from Blue cannot stand in for Red.
In this example the roster stays fixed. A temporary disconnect blocks the next round but leaves the player's vote in place.

Import `Gamelib.Simulation.ReadyCheck`.

```lean
namespace ModelingExamples.Rematch
open Gamelib

def lobby : ReadyCheck String := {players := ["Red", "Blue"], round := 3}
def blue := lobby.submit "Blue" ⟨"Blue", 3, true⟩
def both := blue.bind fun c => c.submit "Red" ⟨"Red", 3, true⟩
def nextRound := both.bind fun c => c.advance (fun _ => true)

#guard (blue.bind fun c => c.submit "Blue" ⟨"Blue", 3, true⟩) == blue
#guard (blue.map fun c => c.missing (fun _ => true)) == some ["Red"]
#guard (both.bind fun c => c.advance (· != "Red")) == none
#guard nextRound == some {lobby with round := 4}
#guard (nextRound.bind fun c => c.submit "Blue" ⟨"Blue", 3, true⟩) == none
end ModelingExamples.Rematch
```

Pass the authenticated identity separately to {name Gamelib.ReadyCheck.submit}`submit`. Send `false` to withdraw a vote.
{name Gamelib.ReadyCheck.advance}`advance` requires a nonempty roster with distinct players. It clears all votes on success.
The caller controls when voting opens and closes. Within a round, the last accepted choice for each player wins.

# Reject a late rematch vote after a withdrawal
%%%
tag := "modeling-rematch-serials"
%%%

Blue votes yes, then withdraws. A delayed copy of the first vote arrives after Red votes yes.
Give each player a separate sequence of serial numbers so the old message cannot start a rematch.

Import `Gamelib.Simulation.ReadyCheck.Delivery`.

```lean
namespace ModelingExamples.RematchSerials
open Gamelib

def start : ReadyCheck.Sequenced String :=
  { lobby := { players := ["Red","Blue"], round := 3 } }

def waiting := do
  let yes ← start.submit "Blue" 0 ⟨"Blue",3,true⟩
  let withdrawn ← yes.submit "Blue" 1 ⟨"Blue",3,false⟩
  withdrawn.submit "Red" 0 ⟨"Red",3,true⟩

#guard waiting.any fun s =>
  (s.submit "Blue" 0 ⟨"Blue",3,true⟩).isNone &&
  (s.submit "Blue" 1 ⟨"Blue",3,true⟩).isNone &&
  s.lobby.missing (fun _ => true) == ["Blue"]

def rematch := do
  let s ← waiting
  let both ← s.submit "Blue" 2 ⟨"Blue",3,true⟩
  both.advance (fun _ => true)

#guard rematch.any fun s =>
  (s.submit "Blue" 3 ⟨"Blue",3,true⟩).isNone &&
  (s.submit "Blue" 0 ⟨"Blue",4,true⟩).isSome
end ModelingExamples.RematchSerials
```

{name Gamelib.ReadyCheck.Sequenced.submit}`submit` accepts a vote only if its serial exceeds that player's last accepted serial in this round.
On rejection, keep the previous state.
{name Gamelib.ReadyCheck.Sequenced.advance}`advance` clears the serials for round 4. Blue can start again at zero, and a round 3 vote still fails even with serial 3.

Use {name Gamelib.ReadyCheck.Sequenced.deliver}`deliver` to process a batch in arrival order.
Here Blue's old vote arrives before Red's first vote. The receiver ignores the stale packet and accepts Red's vote.

Continue in the same file.

```lean
namespace ModelingExamples.RematchSerials
open Gamelib

def withdrawn := start.deliver [⟨"Blue",0,"Blue",3,true⟩, ⟨"Blue",1,"Blue",3,false⟩]
def received := withdrawn.deliver
  [⟨"Blue",0,"Blue",3,true⟩, ⟨"Red",0,"Red",3,true⟩,
   ⟨"Blue",9,"Blue",2,true⟩, ⟨"Red",8,"Blue",3,true⟩]

#guard received.latest "Blue" == some 1
#guard received.lobby.ready == ["Red"]
#guard (received.advance (fun _ => true)).isNone

def tied := received.deliver [⟨"Blue",2,"Blue",3,true⟩, ⟨"Blue",2,"Blue",3,false⟩]
#guard tied.latest "Blue" == some 2
#guard (tied.advance (fun _ => true)).isSome
end ModelingExamples.RematchSerials
```

By {name Gamelib.ReadyCheck.Sequenced.deliver_preserves}`deliver_preserves`, Blue's withdrawal stands if every packet from Blue in round 3 has serial 1 or lower.
Both the authenticated identity and the claimed sender must be Blue. Serial 9 belongs to round 2, and Red sent serial 8.

{name Gamelib.ReadyCheck.Sequenced.deliver_winner}`deliver_winner` proves that the first packet with the highest eligible serial determines the player's final vote.
Here Blue votes yes and then no with serial 2. The first vote wins the tie, so `advance` can start the next round.

# Limit undo and redo in an editor
%%%
tag := "modeling-undo-edits"
%%%

An editor keeps two edits for one tile. Place a belt, a splitter and a lift in sequence.
Undo two edits. Select the belt again before replacing it with a rail.

Import `Gamelib.Simulation.Undo`.

```lean
namespace ModelingExamples.TileEdits
open Gamelib

def tile := Undo.start 2 "floor"
def built := ((tile.record "belt").record "splitter").record "lift"
def earlier := built.undo?.bind Undo.undo?
def sameTile := earlier.map (·.recordIfChanged "belt")

#guard earlier.map Undo.current == some "belt"
#guard (earlier.bind Undo.undo?).isNone
#guard (earlier.bind Undo.redo?).bind Undo.redo? == some built
#guard sameTile == earlier
#guard (sameTile.bind Undo.redo?).map Undo.current == some "splitter"
#guard (sameTile.map (·.recordIfChanged "rail")).any fun h => h.current == "rail" && h.redo?.isNone

end ModelingExamples.TileEdits
```

The third edit removes the floor from the history.
Use {name Gamelib.Undo.recordIfChanged}`recordIfChanged` when the tile type has decidable equality and only changes count.
Selecting the belt again keeps the splitter available for redo. Replacing the belt with a rail clears the redo history.
{name Gamelib.Undo.redo?_recordIfChanged}`redo?_recordIfChanged` proves these two cases for all histories.
Use {name Gamelib.Undo.record}`record` if each selection must count as an edit.
If a command returns `none`, keep the current history.

{name Gamelib.Undo.bounded}`bounded` limits the total number of past and future snapshots.
The current tile uses no history slot. With a zero limit, both directions stay empty.
{name Gamelib.Undo.redo?_of_undo?}`redo?_of_undo?` proves that a redo after a successful undo restores the full history.

# Recover a session
%%%
tag := "modeling-recover-a-session"
%%%

Pass each authenticated identity alongside its submission. `Session.orders` checks the sender, turn, roster and permissions against the same starting state. The resolver receives one choice per player in roster order. `collectRound_iff` proves that rebuilding the submissions from those choices gives a permutation of the input. Every player appears once and every command belongs to the requested turn.

Import `Gamelib.Simulation.Session`.

```lean
namespace ModelingExamples.RecoverASession
open Gamelib

def matchSession : Session Nat (List Nat) Nat where
  players := [2,1]
  authorized := fun _ player choice => choice ≤ player
  resolve := fun history orders => some (history ++ orders.map Prod.snd)

def checkpoint : Snapshot (List Nat) := ⟨4,[]⟩
def packets : List (Nat × Submission Nat Nat) :=
  [(1,⟨1,4,1⟩),(2,⟨2,4,2⟩)]

#guard matchSession.advance checkpoint packets.reverse == some ⟨5,[2,1]⟩
private def checkResult1 : Bool :=
  match matchSession.replayChecked checkpoint [packets,packets] with
    | .error failure =>
      failure.before == ⟨5,[2,1]⟩ && failure.issue == .wrongTurn 1 4
    | .ok _ => false
#guard checkResult1
end ModelingExamples.RecoverASession
```

The first round succeeds. Reusing the same packets fails because turn 5 requires new submissions. `checkOrders` reports identity mismatches, invalid rosters, wrong turns, missing or duplicate participants, unexpected senders and unauthorized choices. `checkRound` also reports resolver rejection. When several packets fail at the same stage, the reported player can depend on arrival order.

`advance_perm` and `replay_perm` prove that reordering packets within a turn preserves acceptance and the resulting snapshot. Keep the turns themselves in order. Each accepted turn increments the turn number by one. `replayChecked_eq` connects the diagnostic replay to `replay`. On failure, `first_rejection` proves that the earlier rounds replay to the reported snapshot and the next round fails there.

For reconnection, supply a trusted checkpoint, the authoritative current snapshot and all intervening rounds. Recovery requires roster membership and exact replay agreement on both turn and state. `reconnect_suffix` lets you start at a verified intermediate checkpoint and replay only the remaining rounds. The caller handles transport, authentication and storage.

# Pause gameplay while a menu fade continues
%%%
tag := "modeling-pause-gameplay-while-a-menu-fade-continues"
%%%

Import `Gamelib.Time.Clock`.

```lean
namespace ModelingExamples.PauseGameplayWhileAMenuFadeContinues
open Gamelib

inductive Bus where
  | world | soundtrack | menu
  deriving DecidableEq

def live : Clocks Bus := fun _ => ⟨175,false⟩
def stopped := (live.setPaused (· != .menu) true).advance 50
def nextFrame := (stopped.setPaused (fun _ => true) false).advance 1
def fade : Ramp := { start := 1, finish := 0, duration := 50 }
#guard Ramp.fraction 50 25 == 1/2
#guard (stopped .menu).sample fade 200 == 1/2
#guard (stopped .menu).sample fade 175 == 0
#guard ((stopped .soundtrack).phase 100).val == 75
#guard (nextFrame .world).ticks == 176
end ModelingExamples.PauseGameplayWhileAMenuFadeContinues
```

Supply elapsed ticks per update. Paused cursors discard elapsed time. Resuming preserves the cursor position. Use the menu clock for the gain envelope if the sound cursor must stay frozen. The ramp duration and start tick use the sampling clock's units. The caller stores the previous game mode and applies playback commands.
