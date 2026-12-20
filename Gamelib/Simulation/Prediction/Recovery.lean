import Gamelib.Simulation.Prediction.Confirm
import Gamelib.Simulation.StreamRecovery
import Gamelib.Simulation.Prediction
import Std.Data.HashSet

/-! Identify lost corrections and prove replay convergence after retransmission. -/

namespace Gamelib.System.Prediction

variable {S A E : Type} {game : System S A E} (p : Prediction game)

/-- Absolute ticks to request again, in order. Ignore repeats and ticks outside
the provisional segment. Use `correctMany` separately to validate packets. -/
def missingTicks (packets : List (Nat × A)) : List Nat :=
  let received := Std.HashSet.ofList (packets.map Prod.fst)
  (List.range' p.confirmed.size p.provisional.length).filter fun tick => !received.contains tick

theorem mem_missingTicks (packets : List (Nat × A)) (tick : Nat) :
    tick ∈ p.missingTicks packets ↔ p.confirmed.size ≤ tick ∧ tick < p.inputs.length ∧
      ∀ e ∈ packets, e.1 ≠ tick := by
  simp [missingTicks,List.mem_range',inputs]
  constructor
  · rintro ⟨⟨i,lt,rfl⟩,absent⟩
    exact ⟨by omega,by omega,fun a b h eq => absent b (eq ▸ h)⟩
  · rintro ⟨lo,hi,absent⟩
    exact ⟨⟨tick - p.confirmed.size,by omega,by omega⟩,fun b h => absent tick b h rfl⟩

private theorem restored {packets : List (Nat × A)} {next : Prediction game}
    (ok : p.correctMany packets = .ok next) (full : p.missingTicks packets = [])
    (server : Nat → A) (auth : ∀ e ∈ packets, e.2 = server e.1)
    (tick : Nat) (lo : p.confirmed.size ≤ tick) (hi : tick < p.inputs.length) :
    next.inputs[tick]? = some (server tick) := by
  rw [p.correctMany_getElem? ok tick hi]
  cases h : packets.reverse.find? (fun e => e.1 == tick) with
  | none =>
    have absent := List.find?_eq_none.mp h
    have missing := (p.mem_missingTicks packets tick).mpr
      ⟨lo,hi,fun e m => by simpa using absent e (by simpa using m)⟩
    simp [full] at missing
  | some e =>
    have eq := auth e (by simpa using List.mem_of_find?_eq_some h)
    have atTick : e.1 = tick := by simpa using List.find?_some h
    rw [atTick] at eq
    exact congrArg some eq

private theorem size_after {packets : List (Nat × A)} {next : Prediction game}
    (ok : p.correctMany packets = .ok next) : next.inputs.length = p.inputs.length := by
  rw [(p.correctMany_ok ok).2.2.2.1]
  generalize p.inputs = xs
  clear ok
  induction packets generalizing xs with
  | nil => rfl
  | cons e es ih => rw [List.foldl_cons,ih,List.length_set]

/-- Two clients with the same confirmed log and horizon converge after successful
correction of every provisional tick. Delivery order and retransmissions may differ.
All copies must carry the server input for their tick. Equality includes signals. -/
theorem converge (q : Prediction game) (server : Nat → A)
    (base : q.confirmed = p.confirmed) (horizon : q.inputs.length = p.inputs.length)
    {xs ys : List (Nat × A)} {left right : Prediction game}
    (authX : ∀ e ∈ xs, e.2 = server e.1) (authY : ∀ e ∈ ys, e.2 = server e.1)
    (fullX : p.missingTicks xs = []) (fullY : q.missingTicks ys = [])
    (okX : p.correctMany xs = .ok left) (okY : q.correctMany ys = .ok right) :
    left.inputs = right.inputs ∧ left.output = right.output := by
  have logs : left.inputs = right.inputs := by
    apply List.ext_getElem?
    intro tick
    by_cases hi : tick < p.inputs.length
    · by_cases lo : p.confirmed.size ≤ tick
      · rw [p.restored okX fullX server authX tick lo hi,
          q.restored okY fullY server authY tick (base ▸ lo) (horizon ▸ hi)]
      · have bound : tick < p.confirmed.toList.length := by simp; omega
        rw [inputs,inputs,(p.correctMany_ok okX).2.1,(q.correctMany_ok okY).2.1,base,
          List.getElem?_append_left bound,List.getElem?_append_left bound]
    · rw [List.getElem?_eq_none (by rw [p.size_after okX]; omega),
        List.getElem?_eq_none (by rw [q.size_after okY]; omega)]
  exact ⟨logs,Option.some.inj (left.replay_eq.symm.trans (logs ▸ right.replay_eq))⟩

/-- A client must supply the server input for each retired serial.
The game defines the input for a skipped command. -/
inductive SyncError (A : Type) where
  | wrongStart (expected received : Nat)
  | wrongEnd (expected received : Nat)
  | replay (failure : Failure A)
  deriving Repr, DecidableEq

/-- Replace the predicted prefix with a trusted server batch. Use one serial
per simulation tick. Include an idle input for each timeout. Replay the
remaining predictions and return only the new confirmed signals.
A batch can extend beyond the forecast. Reject a gap or a stale batch.
If a correction invalidates a later prediction, return the first rejected
tick. The client keeps the prior checkpoint and receives no signals. -/
def reconcile (cursor : StreamRecovery) (first : Nat) (batch : List A) :
    Except (SyncError A) (Prediction game × List E) :=
  if first != p.confirmed.size then .error (.wrongStart p.confirmed.size first)
  else if first + batch.length != cursor.expected then
    .error (.wrongEnd cursor.expected (first + batch.length))
  else if batch.isEmpty then .ok (p,[])
  else
    match game.predictFrom p.confirmed p.checkpoint p.trusted
        (batch ++ p.provisional.drop batch.length) with
    | .error e => .error (.replay e)
    | .ok q => (q.confirmBefore cursor.expected).mapError SyncError.replay

/-- The client commits exactly the batch. The old checkpoint retains its
signals. The new forecast starts after the last server input. -/
theorem reconcile_ok {cursor : StreamRecovery} {first : Nat} {batch : List A}
    {next : Prediction game} {signals : List E}
    (ok : p.reconcile cursor first batch = .ok (next,signals)) :
    first = p.confirmed.size ∧ next.confirmed.size = cursor.expected ∧
    next.inputs = p.confirmed.toList ++ (batch ++ p.provisional.drop batch.length) ∧
    game.runFrom p.checkpoint.state batch = some ⟨next.checkpoint.state,signals⟩ ∧
    next.checkpoint.signals = p.checkpoint.signals ++ signals := by
  unfold reconcile at ok
  split at ok
  · contradiction
  rename_i start
  split at ok
  · contradiction
  rename_i stop
  simp at start stop
  split at ok
  · rename_i empty
    simp at empty
    subst batch
    cases ok
    simp [inputs,runFrom,start] at stop ⊢
    exact stop
  split at ok
  · contradiction
  rename_i q h
  obtain ⟨base,checkpoint,rest⟩ := predictFrom_ok h
  cases eq : q.confirmBefore cursor.expected with
  | error => simp [eq,Except.mapError] at ok
  | ok pair =>
    simp [eq,Except.mapError] at ok
    subst pair
    obtain ⟨_,sz,inputs,_,step,log,_⟩ := q.confirmBefore_ok eq
    rw [checkpoint] at log step
    refine ⟨start,sz,by rw [inputs,Prediction.inputs,base,rest],?_,log⟩
    have n : cursor.expected - q.confirmed.size = batch.length := by
      rw [base]
      omega
    rw [n] at step
    simpa [rest] using step

end Gamelib.System.Prediction
