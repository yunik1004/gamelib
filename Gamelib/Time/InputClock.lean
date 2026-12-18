import Gamelib.Time.UnitClock
import Gamelib.Time.Spacetime.Basic
import Gamelib.Simulation.Dynamics.Basic

/-! Dispatch timestamped controls on one active timeline shared by every subsystem. -/

namespace Gamelib
open UnitClock

/-- Wall time includes pauses. Active time advances only while running. -/
structure InputClock where
  wall : Seconds := ⟨0⟩
  active : Seconds := ⟨0⟩
  paused : Bool := false

namespace InputClock
variable {S A E : Type}

inductive Control (A : Type) where
  | pause
  | resume
  | input (action : A)
  deriving Repr, DecidableEq

/-- The elapsed time up to a pause belongs to the running interval.
A resume excludes the entire pause. Equal timestamps retain input order. -/
def advance? (c : InputClock) (wall : Seconds) (event : Control A) : Option InputClock := do
  if ¬ c.wall.value ≤ wall.value then return ← none
  let paused ← match event with
    | .pause => if c.paused then none else some true
    | .resume => if c.paused then some false else none
    | .input _ => if c.paused then none else some false
  return ⟨wall,⟨if c.paused then c.active.value else c.active.value + (wall.value-c.wall.value)⟩,paused⟩

theorem advance?_elapsed {c d : InputClock} {w : Seconds} {e : Control A}
    (ok : c.advance? w e = some d) :
    c.wall.value ≤ w.value ∧ d.wall = w ∧
    d.active.value - c.active.value = (if c.paused then 0 else w.value-c.wall.value) := by
  by_cases hw : c.wall.value ≤ w.value <;> cases e <;> cases h : c.paused <;>
    simp [advance?,h,hw] at ok <;>
    subst d <;> simp [hw] <;> grind

/-- Pause controls update the clock only. The game receives each accepted
action with its absolute active timestamp. Use an explicit tick action to
observe a period without player input. -/
def system (game : System S (Timed Seconds A) E) :
    System (InputClock × S) (Timed Seconds (Control A)) E where
  initial := ({},game.initial)
  step st e := do
    let clock ← st.1.advance? e.atTime e.event
    match e.event with
    | .input a =>
      let change ← game.step st.2 ⟨clock.active,a⟩
      return ⟨(clock,change.state),change.signals⟩
    | _ => return ⟨(clock,st.2),[]⟩

/-- Convert a device log once. Keep the original order, including ties. -/
def controls (source : UnitClock U) (events : Timeline (Quantity U) (Control A)) :
    Timeline Seconds (Control A) :=
  events.map fun e => ⟨source.timeAt e.atTime,e.event⟩

end InputClock
end Gamelib
