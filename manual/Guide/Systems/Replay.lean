import VersoManual
import Gamelib.Simulation.Checkpoint
import Gamelib.Verification.Mounts.Slots
import Gamelib.Verification.Reachability.Trace
import Gamelib.Verification.Save.Retry

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Replay and save data" =>
%%%
tag := "systems-replay-and-save-data"
%%%

# Replay a failing input
%%%
tag := "systems-replay-a-failing-input"
%%%

Suppose a counter can reach three but the display can show at most one. Search for the shortest input that violates the display constraint.

Import `Gamelib.Verification.Reachability.Trace`.

```lean
namespace SystemsExamples.ReplayAFailingInput
open Gamelib

def counter : Gamelib.System Nat Bool Unit :=
  ⟨0, fun n inc => some ⟨if inc then min 3 (n+1) else n, []⟩⟩

def display : Check Nat := ⟨"display capacity", (· ≤ 1)⟩
def failure := counter.violation [false, true] 3 [display]

#guard failure.map Trace.actions == some [true, true]
#guard (counter.replay [true, true]).map Change.state == some 2
#guard Check.failures [display] 2 == ["display capacity"]
end SystemsExamples.ReplayAFailingInput
```

Use `Check.on` to apply a rule to a field of a larger state and `Check.when` to restrict it to a mode. Use `Check.solution` to find a state that passes every rule. With `Check.inconsistent_iff`, a failed search proves inconsistency over the supplied domain. Include every legal state if you need a global conclusion.

For systems that share actions, `left.sync right` accepts an action only when both sides accept it. Signals from the left precede signals from the right. Use `left.disagreement right actions limit` to find an accepted prefix followed by an action that only one side accepts. The limit counts the prefix. Use `System.breach` to get a failing input sequence and the first failed contract on an accepted run.

## Scope and cost
%%%
tag := "systems-scope-and-cost"
%%%

`System.counterexample` checks the initial state, then successful runs in order of increasing length. Ties follow the order of the supplied actions. Distinct histories survive even if they end in the same state. With two always-available actions, length 20 alone yields 1,048,576 traces. Prefer a small bound for event histories. For a finite state graph, use `Transitions.audit` to check reachability without enumerating histories.

- `counterexample_sound` proves that replay reproduces the outcome and the predicate fails.
- `safe_replay` proves that a clean search covers every successful replay within the bound over the given actions. Rejected actions lie outside that guarantee.

# Find a stale equipment icon
%%%
tag := "systems-find-stale-equipment"
%%%

Removing the lamp clears the character's hand but leaves its icon on the HUD.
Both slots should be empty. Use {name Gamelib.Assembly.findSlotIssue}`Assembly.findSlotIssue`
to find a shortest sequence of inputs that exposes the stale icon.

Import `Gamelib.Verification.Mounts.Slots`.

```lean
namespace SystemsExamples.StaleEquipment
open Gamelib

inductive Input where
  | equip | remove
  deriving DecidableEq

structure Gear where
  equipped : Bool := false
  icon : Bool := false
  deriving DecidableEq, Hashable

def game : Gamelib.System Gear Input Unit where
  initial := {}
  step s
    | .equip => some ⟨⟨true,true⟩,[]⟩
    | .remove => some ⟨{s with equipped := false},[]⟩

def parts (s : Gear) : Assembly String String Unit :=
  [⟨⟨"hero","",()⟩,if s.equipped then [⟨"hand","lamp"⟩] else []⟩,
   ⟨⟨"hud","",()⟩,if s.icon then [⟨"hand","lamp-icon"⟩] else []⟩,
   ⟨⟨"lamp","",()⟩,[]⟩,⟨⟨"lamp-icon","",()⟩,[]⟩]

def requirements (s : Gear) : List (SlotExpectation String String String) :=
  [⟨⟨"hero",[]⟩,"hand",if s.equipped then some "lamp" else none⟩,
   ⟨⟨"hud",[]⟩,"hand",if s.equipped then some "lamp-icon" else none⟩]

def search := Assembly.findSlotIssue parts Asset.id requirements game [.equip,.remove]
#guard search 1 == .cutoff
#guard search 2 == .found [.equip,.remove] ⟨false,true⟩
  (⟨⟨"hud",[]⟩,"hand",none⟩,.mismatch 1 none (some "lamp-icon"))

def stale : Gear := ⟨false,true⟩
#guard (parts stale).index.firstSlotFailure? Asset.id (requirements stale) ==
  (search 2).diagnostic

example (limit : Nat) :
    Assembly.Index.findSlotIssue (fun s => (parts s).index) Asset.id requirements game
      [.equip,.remove] limit = search limit :=
  Assembly.index_findSlotIssue parts Asset.id requirements game [.equip,.remove] limit
end SystemsExamples.StaleEquipment
```

The search checks the opening state and explores paths up to the inclusive limit.
It stops early if it finds a failure or exhausts the reachable states for the supplied inputs.
One input leaves the search at `.cutoff`. With two inputs, the first requirement
passes and the second fails. Index 1 identifies the HUD requirement in the final
state. The report includes the parent path, slot, expected absence and actual icon ID.
A missing parent or dangling link yields `.broken` even when the slot should be empty.

{name Gamelib.Assembly.findSlotIssue_sound}`Assembly.findSlotIssue_sound` proves
shortest length among the supplied inputs.
{name Gamelib.Assembly.findSlotIssue_found}`Assembly.findSlotIssue_found` ties the
diagnostic to the first failed requirement at the replay endpoint.
With coverage of every accepted input, `.unreachable` establishes that all
reachable states pass, as in {name Gamelib.Assembly.slots_of_unreachable}`Assembly.slots_of_unreachable`.
A `.cutoff` excludes failures only through the limit for the supplied inputs.
An `.invalidCertificate` result gives no guarantee about the slots.
Slot lookup uses the first matching declaration. Check duplicate slots and cycles separately.

For many slot checks, build `parts.index` once and call
{name Gamelib.Assembly.Index.firstSlotFailure?}`Index.firstSlotFailure?` on the result.
Pass a state-to-index function to {name Gamelib.Assembly.Index.findSlotIssue}`Index.findSlotIssue`.
Rebuild the index when IDs, links or declaration order change. If only the payload
changes, apply the same edit with {name Gamelib.Assembly.Index.mapContent}`Index.mapContent`.
An old index can hide a new color or model mismatch.
{name Gamelib.Assembly.index_findSlotIssue}`Assembly.index_findSlotIssue` proves that indexing
each state's assembly preserves the entire report, including the choice between equally short paths.

# Restore a checkpoint without resetting the timer
%%%
tag := "systems-partial-checkpoint"
%%%

A runner reaches a gate on tick 2, advances one more step and falls. The retry costs three ticks. The runner returns to position 2 with six ticks on the clock.

Import `Gamelib.Simulation.Checkpoint`.

```lean
namespace SystemsExamples.RetryClock
open Gamelib

inductive Input where
  | advance | gate | fall

def cost : Input → Nat
  | .fall => 3
  | _ => 1

def course : Gamelib.System (Nat × Nat) Input Input where
  initial := (0,0)
  step s a := some ⟨(s.1 + 1, s.2 + cost a), [a]⟩

def mode (_ : Nat × Nat) (a : Input) (_ : Change (Nat × Nat) Input) : Checkpoint.Mode :=
  match a with
  | .advance => .keep
  | .gate => .save
  | .fall => .retry

def checkpoint : Checkpoint (Nat × Nat) Nat := .first
def race := checkpoint.system course mode

#guard (race.replay [.advance,.gate,.advance,.fall]).map Change.state == some ((2,6),2)
#guard (race.replay [.advance,.fall]).map Change.state == some ((0,4),0)
#guard (race.replay [.gate,.gate,.fall]).map Change.state != some ((2,2),2)

example {xs : List Input} {out : Change ((Nat × Nat) × Nat) Input}
    (h : race.replay xs = some out) :
    out.state.1.2 = xs.foldl (fun t a => t + cost a) 0 := by
  apply checkpoint.run_record course mode Prod.snd (fun t a => t + cost a)
    (by intros; rfl) _ (x := race.initial) h
  intro s a c step
  simp [course] at step
  subst c
  rfl
end SystemsExamples.RetryClock
```

{name Gamelib.Checkpoint.system}`Checkpoint.system` pairs the live state with the latest saved data. The opening position is the first checkpoint. A gate stores the position after the step. A fall restores the saved position into the state after the fall penalty. Rejected inputs cannot change the checkpoint. Accepted inputs keep the original signals.

{name Gamelib.Checkpoint.first}`Checkpoint.first` saves the first component of a pair. For a custom state, supply a capture function and a restore function that takes the live state and saved data. Keep spent lives, claimed rewards or elapsed time outside the restored fields when the design requires them to persist.

{name Gamelib.Checkpoint.run_record}`Checkpoint.run_record` proves the timer formula for every accepted input sequence. The proof needs two facts. Restoring a checkpoint leaves the timer untouched, and each accepted step adds the input cost. {name Gamelib.Checkpoint.saved_origin}`Checkpoint.saved_origin` characterizes where a reachable checkpoint can come from.

# Find a retry that refunds elapsed time
%%%
tag := "systems-checkpoint-diagnosis"
%%%

Crossing a gate takes one tick and saves the new position. A retry costs three ticks. The faulty restore resets the clock only after the player has crossed a gate, so retrying from the start misses the bug.

Import `Gamelib.Verification.Save.Retry`.

```lean
namespace SystemsExamples.RetryAudit
open Gamelib

def course : Gamelib.System (Nat × Nat) Bool Unit where
  initial := (0,0)
  step s gate := some ⟨(s.1 + 1, s.2 + (if gate then 1 else 3)),[]⟩

def mode (_ : Nat × Nat) (gate : Bool) (_ : Change (Nat × Nat) Unit) : Checkpoint.Mode :=
  if gate then .save else .retry

def faulty : Checkpoint (Nat × Nat) Nat :=
  ⟨Prod.fst,fun live saved => (saved, if saved == 0 then live.2 else 0)⟩

#guard faulty.findFailure Prod.snd course mode [true,false] 1 == .cutoff
#guard faulty.findFailure Prod.snd course mode [true,false] 2 == .found [true,false]
#guard faulty.diagnose Prod.snd course mode [true,false] == some [.retained 4 0]

def fixed : Checkpoint (Nat × Nat) Nat := .first
#guard fixed.diagnose Prod.snd course mode [true,false] == some []

end SystemsExamples.RetryAudit
```

{name Gamelib.Checkpoint.findFailure}`Checkpoint.findFailure` counts the retry in the depth limit. The shortest failure here takes two inputs. The clock should read four ticks after the penalty, but the restore returns zero.

{name Gamelib.Checkpoint.diagnose}`Checkpoint.diagnose` checks the last input. Rejection anywhere returns `none`. An empty trace, a non-retry or a successful check returns `some []`. To collect every mismatch, replay the trace with {name Gamelib.Checkpoint.audit}`Checkpoint.audit`. It replaces game signals with diagnostics and preserves the final state and rejection behavior.

An `.unreachable` result covers the supplied inputs. If they include every enabled input at each reachable state, {name Gamelib.Checkpoint.findFailure_clear}`Checkpoint.findFailure_clear` covers every reachable retry. It restores the saved fields and preserves the selected live fields. Neither `.cutoff` nor `.invalidCertificate` establishes that guarantee.

# Prove a timer formula through a search limit
%%%
tag := "systems-checkpoint-record"
%%%

The timer grows on every step, so the search cannot visit every state. A cutoff at three inputs still lets us prove the timer formula for every accepted trace of length at most three, including the last retry.

Import `Gamelib.Verification.Save.Retry`.

```lean
namespace SystemsExamples.RetryTimer
open Gamelib

def tick (t : Nat) (gate : Bool) := t + (if gate then 1 else 3)

def course : Gamelib.System (Nat × Nat) Bool Unit where
  initial := (0,0)
  step s gate := some ⟨(s.1 + 1, tick s.2 gate),[]⟩

def mode (_ : Nat × Nat) (gate : Bool) (_ : Change (Nat × Nat) Unit) : Checkpoint.Mode :=
  if gate then .save else .retry

def fixed : Checkpoint (Nat × Nat) Nat := .first

#guard fixed.findFailure Prod.snd course mode [true,false] 3 == .cutoff

example {path : List Bool} (short : path.length ≤ 3)
    {out : Change ((Nat × Nat) × Nat) Unit}
    (run : (fixed.system course mode).replay path = some out) :
    out.state.1.2 = path.foldl tick 0 := by
  apply fixed.findFailure_record Prod.snd course mode (actions := [true,false])
    (limit := 3) _ _ tick _ run
  · rw [show fixed.findFailure Prod.snd course mode [true,false] 3 = .cutoff by native_decide]
    exact short
  · intro a _
    cases a <;> simp
  · intro s a c _ step
    simp [course] at step
    subst c
    rfl

end SystemsExamples.RetryTimer
```

{name Gamelib.Checkpoint.findFailure_record}`Checkpoint.findFailure_record` combines two checks. Each accepted game step charges the specified time, and restoring a checkpoint preserves that charge. Every input in the trace must belong to the search list. Other inputs may exist in the game.

{name Gamelib.RouteResult.ExcludesThrough}`RouteResult.ExcludesThrough` gives the usable length bound. An unreachable result covers all lengths. A shortest failure at length four covers lengths zero through three. A cutoff at three covers those same lengths. An invalid certificate supplies no bound.

For a system without checkpoints, {name Gamelib.System.run_record}`System.run_record` lets you prove the update rule at each step using the preceding inputs and their endpoint.
