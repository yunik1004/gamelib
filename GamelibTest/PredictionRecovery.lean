import Gamelib.Simulation.Prediction.Recovery

namespace GamelibTest.PredictionRecovery
open Gamelib

private def game : Gamelib.System Nat Nat Nat where
  initial := 0
  step n a := if a > 10 then none else some ⟨n+a,[a,n+a]⟩

private def result (guess : List Nat) (packets : List (Nat × Nat)) := do
  let p ← (game.predict [5] guess).toOption
  let next ← (p.correctMany packets).toOption
  return (p.missingTicks packets,next.inputs,next.output.state,next.output.signals)

private def expected := some (([] : List Nat),[5,1,2,3],11,[5,5,1,6,2,8,3,11])
#guard result [9,9,9] [(3,3),(1,1),(3,3),(2,2)] == expected
#guard result [0,0,0] [(1,1),(2,2),(3,3)] == expected
#guard result [0,0,0] [(2,2)] == some ([1,3],[5,0,2,0],7,[5,5,0,5,2,7,0,7])
#guard result [] [] == some ([],[5],5,[5,5])
#guard (game.predict [5] [1,2,3]).toOption.any fun p =>
  p.missingTicks [(0,1),(2,2),(4,4)] == [1,3]
#guard (result [9] [(0,2)]).isNone
#guard (result [9] [(2,2)]).isNone
#guard (result [9] [(1,11)]).isNone
-- Conflicting copies violate the server assumption, even with complete delivery.
#guard result [0] [(1,1),(1,2)] != result [0] [(1,2),(1,1)]

open LagCompensation

-- The server retires tick 1. It accepts tick 2 on the retry.
private def resumeSession := do
  let client ← (game.predict [5] [9,9,3]).toOption
  let server : StreamRecovery := ⟨1,none⟩
  let late : Packet Nat := ⟨2,7,2⟩
  let receive := fun (c : StreamRecovery) now =>
    c.receive 5 (fun _ => some ()) (fun _ a => some a) now late
  let gap := (receive server 8).1
  let resumed ← gap.timeout? 10 2
  let (cursor,result) := receive resumed 10
  let a ← result.toOption
  let (next,signals) ← (client.reconcile cursor 1 [0,a]).toOption
  guard (cursor.reconnect [late]).isEmpty
  guard ((next.reconcile cursor 1 [0,a]) matches .error (.wrongStart 3 1))
  let (_,repeated) ← (next.reconcile cursor 3 []).toOption
  return (next.inputs,next.output.state,signals,repeated,next.forecast.signals)

#guard resumeSession == some ([5,0,2,3],10,[0,5,2,7],[],[3,10])
#guard (game.predict [5] [9]).toOption.any fun p =>
  (p.reconcile ⟨3,none⟩ 1 [2] matches .error (.wrongEnd 3 2)) &&
  (p.reconcile ⟨3,none⟩ 1 [2,11] matches .error (.replay (.rejected 2 11))) &&
  (p.reconcile ⟨3,none⟩ 1 [2,3]).toOption.any fun (q,es) =>
    q.inputs == [5,2,3] && q.provisional.isEmpty && es == [2,7,3,10]

private def wallet : Gamelib.System Nat Nat Nat where
  initial := 10
  step n cost := if n < cost then none else some ⟨n-cost,[cost]⟩

#guard (wallet.predict [] [1,9]).toOption.any fun p =>
  p.reconcile ⟨1,none⟩ 0 [2] matches .error (.replay (.rejected 1 9))

end GamelibTest.PredictionRecovery
