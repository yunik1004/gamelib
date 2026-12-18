import VersoManual
import Gamelib.Simulation.ReadyCheck
import Gamelib.Simulation.ReadyCheck.Delivery
import Gamelib.Simulation.Session
import Gamelib.Time.Clock

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Sessions and interaction" =>
%%%
tag := "modeling-sessions-and-interaction"
%%%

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
