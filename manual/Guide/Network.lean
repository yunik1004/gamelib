import VersoManual
import Gamelib.Simulation.Prediction
import Gamelib.Simulation.Prediction.Buffer
import Gamelib.Simulation.Prediction.Stream
import Gamelib.Simulation.Reaction

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Event cascades and predicted inputs" =>
%%%
tag := "network"
%%%

A game can apply several events together, or show an input before the server confirms it.

* {ref "finite-commit-an-event-cascade"}[Commit all events of a cascade or none].
* {ref "finite-correct-prediction"}[Correct a wrong prediction], {ref "finite-confirm-prediction"}[release confirmed events] and {ref "finite-pending-prediction"}[choose the length of the history].

For matchmaking and rollback, see {ref "systems-multiplayer-balance"}[play with others].

# Commit an event cascade
%%%
tag := "finite-commit-an-event-cascade"
%%%

Import `Gamelib.Simulation.Reaction`.

```lean
namespace FiniteExamples.CommitAnEventCascade
open Gamelib

inductive Event where
  | finish | pay | refresh

def finish : Reaction (Bool × Nat) Event Nat :=
  ⟨"objective",fun s e => match e with
    | .finish => if s.1 then none else
        some ([0],fun t => some ⟨(true,t.2),[.pay]⟩)
    | _ => none⟩
def pay : Reaction (Bool × Nat) Event Nat :=
  ⟨"payment",fun _ e => match e with
    | .pay => some ([1],fun t => some ⟨(t.1,t.2+1),[.refresh]⟩)
    | _ => none⟩

def base : Gamelib.System (Bool × Nat) Unit Event :=
  ⟨(false,0),fun s _ => some ⟨s,[.finish]⟩⟩
#guard ((base.react [finish,pay] 3).replay [(),()]).any (·.state == (true,1))
#guard ((base.react [finish,pay] 2).replay [()]).isNone
end FiniteExamples.CommitAnEventCascade
```

Each selector sees the state at the start of its event. Effects run in list order and receive previous effects' updates. Declare exclusive write keys for each handler. Two handlers claiming the same key on the same event abort the cascade. The caller must declare writes accurately. Lean functions do not expose their write sets.

New signals join the back of the queue. The limit counts every delivered event, including the original signals and events without subscribers. Use `Reaction.dispatch` to distinguish a conflict, a rejected effect and an exhausted budget. `System.react` treats all three as disabled transitions. Commit external effects only after success. The completion flag in the example prevents duplicate payment.

# Correct a predicted multiplayer input
%%%
tag := "finite-correct-prediction"
%%%

The client predicts three hits. The server confirms the first hit, then reports that
the opponent blocked the second. Blocking resets the combo, so the third hit should
show a combo of one.

Import `Gamelib.Simulation.Prediction`.

```lean
namespace FiniteExamples.RemoteGuard
open Gamelib

structure Input where
  attack : Bool
  guardHeld : Bool

inductive Signal where
  | hit (combo : Nat)
  | blocked
  deriving DecidableEq

def duel : Gamelib.System Nat Input Signal where
  initial := 0
  step combo input :=
    if !input.attack then some ⟨combo,[]⟩
    else if input.guardHeld then some ⟨0,[.blocked]⟩
    else some ⟨combo+1,[.hit (combo+1)]⟩

def strike : Input := ⟨true,false⟩
def blocked : Input := ⟨true,true⟩
def client := duel.predict [strike] [strike,strike]
def server := client.bind fun p => p.correct 1 blocked

#guard client.toOption.any fun p =>
  p.output.state == 3 && p.output.signals == [.hit 1,.hit 2,.hit 3]
#guard server.toOption.any fun p =>
  p.output.state == 1 && p.output.signals == [.hit 1,.blocked,.hit 1] &&
    p.forecast.signals == [.blocked,.hit 1]

def packet := client.bind fun p => p.correctMany [(2,blocked),(1,blocked),(2,strike)]
#guard packet.toOption.any fun p =>
  p.output.state == 1 && p.output.signals == [.hit 1,.blocked,.hit 1]
end FiniteExamples.RemoteGuard
```

{name Gamelib.System.predict}`System.predict` records a checkpoint after the confirmed inputs.
Each input combines both players' commands for one tick. Tick numbers start at zero,
so tick 1 is the first provisional input. If you already have a checkpoint, pass its
input array, state and signals with a replay proof to
{name Gamelib.System.predictFrom}`System.predictFrom`.

{name Gamelib.System.Prediction.correct}`Prediction.correct` replaces one tick and replays
the provisional segment from the checkpoint. It keeps the confirmed boundary fixed.
Apply further corrections to the returned prediction, even if packets arrive out of order.
The caller decides which packets are authoritative.

{name Gamelib.System.Prediction.correct_replay}`Prediction.correct_replay` proves that
the corrected state and ordered signals equal a full replay of the revised inputs.
Replace the speculative event log with `forecast.signals`. Appending it to the old
log would keep the two stale hits. Delay irreversible effects such as awarding
currency until confirmation.

A correction to the confirmed prefix returns `.confirmed`. A tick past the final input
returns `.outOfRange`. If the new input or a later command becomes illegal, the result
is `.rejected` with the first rejected tick and its input. No partial prediction is returned.

Use {name Gamelib.System.Prediction.correctMany}`Prediction.correctMany` when a packet changes
several ticks together. It checks tick bounds in packet order before running the simulation.
The last update to tick 2 wins, so the packet above keeps the third strike.
The client replays the revised provisional inputs once. This also lets a packet replace
a combo and its finisher together when changing the combo alone would disable the finisher.

# Release events as the server confirms inputs
%%%
tag := "finite-confirm-prediction"
%%%

A client predicts a pickup worth five gems. The server corrects it to two.
The client updates its preview immediately and credits the wallet only when the server
confirms that tick. A repeated acknowledgement should credit nothing.

Import `Gamelib.Simulation.Prediction.Stream`.

```lean
namespace FiniteExamples.ConfirmPickup
open Gamelib

def gems : Gamelib.System Nat Nat Nat where
  initial := 0
  step total amount :=
    if amount > 5 then none
    else some ⟨total + amount, if amount == 0 then [] else [amount]⟩

def packets : Bool :=
  let result := do
    let client ← gems.predict [1] [5,0]
    let revised ← client.correct 1 2
    let live ← revised.extend [3]
    let (pending,first) ← live.confirmBefore 3
    let (same,duplicate) ← pending.confirmBefore 3
    let (done,last) ← same.confirmBefore 4
    return pending.checkpoint.state == 3 && pending.forecast.state == 6 &&
      first == [2] && duplicate == [] && last == [3] &&
      done.checkpoint.signals == [1,2,3] && done.provisional.isEmpty
  result.toOption == some true

#guard packets

private def pickupRejected : Bool :=
  match (gems.predict [1] [5,0]).bind (·.extend [3,6]) with
    | .error (.rejected 4 6) => true
    | _ => false

#guard pickupRejected
end FiniteExamples.ConfirmPickup
```

{name Gamelib.System.Prediction.extend}`Prediction.extend` runs the new inputs from the forecast.
A rejected input reports its absolute tick. The caller keeps the previous prediction.

{name Gamelib.System.Prediction.confirmBefore}`Prediction.confirmBefore` takes an exclusive
boundary. At boundary 3, tick 0 was already confirmed and tick 2 is silent. Only tick 1
contributes to the returned events. Keep the returned prediction for the next packet.
Moving the boundary backward gives `.confirmed`. Advancing past the input log gives
`.outOfRange`. Confirmation checks the local replay. The caller authenticates the server message.

{name Gamelib.System.Prediction.confirmBefore_trans}`confirmBefore_trans` proves that two
successful confirmations produce the same prediction and ordered events as one at the later
boundary. {name Gamelib.System.Prediction.extend_confirmBefore}`extend_confirmBefore` lets
you append accepted future inputs before confirming an existing prefix.

Extension appends to the provisional input list. When the boundary covers every pending
tick, both prediction types reuse the forecast state and signals without running the inputs
again. A partial confirmation runs only the newly confirmed inputs. Extension and
confirmation reuse the existing signal list when those inputs emit nothing.
Appending signals can copy the prior list, so batch updates when the log is long.

# Choose how much prediction history to keep
%%%
tag := "finite-pending-prediction"
%%%

A player reconnects at tick 500 with three charges. The client predicts two shots,
then learns that the first shot never happened. The server confirms tick 500 before
the client appends another shot.

Import `Gamelib.Simulation.Prediction.Buffer`.

```lean
namespace FiniteExamples.PendingShots
open Gamelib Gamelib.System.Prediction

def charges : Gamelib.System Nat Bool Nat where
  initial := 5
  step n fire :=
    if !fire then some ⟨n,[]⟩
    else if n == 0 then none
    else some ⟨n-1,[n-1]⟩

def reconnect : Bool :=
  let result := do
    let joined ← Live.start charges 500 3 [true,true]
    let revised ← joined.correct 500 false
    let (pending,quiet) ← revised.confirmBefore 501
    let longer ← pending.extend [true]
    let (done,released) ← longer.confirmBefore 503
    return quiet.isEmpty && pending.first == 501 && pending.base == 3 &&
      pending.provisional == [true] && released == [2,1] &&
      done.base == 1 && done.provisional.isEmpty && done.forecast.signals.isEmpty
  result.toOption == some true

#guard reconnect

private def shotRejected : Bool :=
  match (Live.start charges 500 1 [true]).bind (·.extend [false,true]) with
    | .error (.rejected 502 true) => true
    | _ => false

#guard shotRejected
end FiniteExamples.PendingShots
```

Use {name Gamelib.System.Prediction.Live.start}`Live.start` when the caller supplies a trusted
state and the first pending tick. Lean checks the forecast from that state. The discarded
history cannot establish the origin of the supplied state. With an existing prediction,
{name Gamelib.System.Prediction.compact}`Prediction.compact` keeps its checkpoint state,
absolute boundary, pending inputs and forecast. Save any confirmed history you need first.

{name Gamelib.System.Prediction.Live.confirmBefore}`Live.confirmBefore` returns newly
confirmed signals and a replacement window. Keep that window for the next update.
Tick numbers remain absolute. Confirming the same boundary twice releases nothing
the second time. The current window retains no separate list of earlier inputs or signals.
A caller that keeps old windows, or a state that itself records history, can retain those data.

{name Gamelib.System.Prediction.compact_correctMany}`compact_correctMany`,
{name Gamelib.System.Prediction.compact_extend}`compact_extend` and
{name Gamelib.System.Prediction.compact_confirmBefore}`compact_confirmBefore` prove that
the operations agree with keeping a full prediction and discarding its history afterward.
Corrections still replay pending inputs.

To save a replay, start with a full prediction and call
{name Gamelib.System.Prediction.journal}`Prediction.journal`. This time the player
starts with five charges and fires at tick 0. The server cancels the shot at tick 1.
The client keeps that silent tick in the replay. Each confirmed shot reports the
remaining charges. The two new confirmations report three charges and then two.

Continue in the same file.

```lean
namespace FiniteExamples.PendingShots
open Gamelib

def saveReplay : Bool :=
  let result := do
    let initial ← charges.predict [true] [true,true]
    let revised ← initial.journal.correctMany [(1,false)]
    let (pending,first) ← revised.confirmBefore 3
    let longer ← pending.extend [true,false]
    let (done,last) ← longer.confirmBefore 5
    let replay := done.toPrediction
    return first == [3] && last == [2] && done.live.first == 5 &&
      replay.confirmed == #[true,false,true,true,false] &&
      replay.checkpoint.signals == [4,3,2]
  result.toOption == some true

#guard saveReplay
end FiniteExamples.PendingShots
```

Use {name Gamelib.System.Prediction.Journal.live}`Journal.live` for the pending window.
The journal stores confirmed inputs and signals in reverse order. Call
{name Gamelib.System.Prediction.Journal.toPrediction}`Journal.toPrediction` once at
export to restore chronological order. If many ticks remain unconfirmed, batch new
inputs in one {name Gamelib.System.Prediction.Journal.extend}`Journal.extend` call.
Appending one tick at a time can copy the growing pending lists on each call.

When inputs arrive one tick at a time, open a buffer with
{name Gamelib.System.Prediction.Live.buffer}`Live.buffer`. This counts the pending
inputs once to locate the next tick. The player has one pending shot, waits a tick
and fires again. The client can read the remaining charges and the next tick
before confirming the shots.

Continue in the same file.

```lean
namespace FiniteExamples.PendingShots
open Gamelib

def bufferShots : Bool :=
  let result := do
    let initial ← charges.predict [true] [true]
    let log := initial.journal
    let quiet ← log.live.buffer.extend [false]
    let shot ← quiet.extend [true]
    let (done,released) ← (log.withBuffer shot).confirmBefore shot.nextTick
    return quiet.state == 3 && shot.state == 2 && shot.nextTick == 4 &&
      released == [3,2] && done.live.provisional.isEmpty
  result.toOption == some true

#guard bufferShots
end FiniteExamples.PendingShots
```

{name Gamelib.System.Prediction.Buffer.extend}`Buffer.extend` processes only new
inputs and signals. Keep the buffer between ticks. When you need the pending log,
call {name Gamelib.System.Prediction.Buffer.toLive}`Buffer.toLive`. To keep
confirmed history, use {name Gamelib.System.Prediction.withBuffer}`Prediction.withBuffer`
or {name Gamelib.System.Prediction.Journal.withBuffer}`Journal.withBuffer` on the
original prediction or journal. Converting a nonempty buffer takes time proportional
to the pending inputs and signals, without replaying the game.
