import Gamelib.Core.Foundation.Types
import Gamelib.Interaction.Responsive
import Gamelib.Simulation.StateAudit
import Gamelib.Time.Spacetime.Basic

/-! Replay screen changes from compound gestures and recheck constraints on every resize. -/

namespace Gamelib

/-- A nonempty gesture. Each interval measures ticks since the preceding
event, including both bounds. The caller supplies one complete gesture at a time. -/
structure CompoundGesture (K : Type) where
  first : K
  rest : List (Interval Nat × K) := []

namespace CompoundGesture
variable {K : Type} [DecidableEq K]

private def follow (previous : Nat) : List (Interval Nat × K) → Timeline Nat K → Bool
  | [], [] => true
  | (gap,k)::more, e::es =>
    if e.event = k ∧ previous ≤ e.atTime ∧ gap.contains (e.atTime-previous) then
      follow e.atTime more es
    else false
  | _, _ => false

/-- Reject partial gestures, extra events and backward timestamps. For
simultaneous events the list order determines the sequence. -/
def accepts (g : CompoundGesture K) : Timeline Nat K → Bool
  | [] => false
  | e::es => e.event = g.first && follow e.atTime g.rest es

theorem accepts_length (g : CompoundGesture K) {events : Timeline Nat K}
    (accepted : g.accepts events) : events.length = g.rest.length + 1 := by
  have aux (prev : Nat) (rest : List (Interval Nat × K)) (xs : Timeline Nat K)
      (ok : follow prev rest xs) : xs.length = rest.length := by
    induction rest generalizing prev xs with
    | nil => cases xs <;> simp_all [follow]
    | cons head tail ih =>
      cases xs with
      | nil => simp [follow] at ok
      | cons e es =>
        simp only [follow] at ok
        split at ok
        · exact congrArg Nat.succ (ih _ _ ok)
        · contradiction
  cases events with
  | nil => contradiction
  | cons e es =>
    simp only [accepts,Bool.and_eq_true] at accepted
    exact congrArg Nat.succ (aux _ _ _ accepted.2)

end CompoundGesture

/-- Recompute available gestures and layout constraints from the current
screen and viewport. The first matching route wins. -/
structure ScreenFlow (S K I : Type) where
  initial : S
  viewport : Rect
  routes : S → Rect → List (CompoundGesture K × S)
  check : S → Rect → Option I

namespace ScreenFlow

inductive Input (K : Type) where
  | resize (viewport : Rect)
  | gesture (events : Timeline Nat K)
  deriving Repr, DecidableEq

/-- Find the first required widget whose selected frame cannot fit. -/
def missingFrame? {I : Type} (required : List (I × List (Breakpoint FrameSpec)))
    (viewport : Rect) : Option I :=
  (required.find? fun rule => (Breakpoint.place rule.2 viewport).isNone).map Prod.fst

theorem missingFrame?_none {I : Type} (required : List (I × List (Breakpoint FrameSpec)))
    (viewport : Rect) :
    missingFrame? required viewport = none ↔
      ∀ rule ∈ required, (Breakpoint.place rule.2 viewport).isSome := by
  simp [missingFrame?,List.find?_eq_none,Option.isSome_iff_ne_none]

variable {S K I : Type} [DecidableEq K] (flow : ScreenFlow S K I)

/-- Resize in place or take one screen transition. Each gesture has its own
clock. Only successful gestures emit the destination screen. -/
def system : System (S × Rect) (Input K) S where
  initial := (flow.initial,flow.viewport)
  step
    | (s,_), .resize r => some ⟨(s,r),[]⟩
    | (s,r), .gesture events =>
      ((flow.routes s r).find? fun row => row.1.accepts events).map fun row =>
        ⟨(row.2,r),[row.2]⟩

/-- Check the initial screen and every accepted destination, including a
viewport change that leaves the active screen unchanged. -/
def firstIssue? (inputs : List (Input K)) :=
  flow.system.firstStateIssue? (fun x => flow.check x.1 x.2) inputs

theorem firstIssue?_none (inputs : List (Input K)) :
    flow.firstIssue? inputs = none ↔
      ∀ pre, pre <+: inputs → ∃ t,
        flow.system.endpoint flow.system.initial pre = some t ∧ flow.check t.1 t.2 = none :=
  flow.system.firstStateIssue?_eq_none _ inputs

/-- Keep one clock across device changes, resizes and complete gestures. -/
inductive SessionInput (D K : Type) where
  | select (tick : Nat) (device : D)
  | resize (tick : Nat) (viewport : Rect)
  | gesture (device : D) (events : Timeline Nat K)
  deriving Repr, DecidableEq

structure Session (S D : Type) where
  screen : S
  viewport : Rect
  device : D
  tick : Nat
  deriving Repr, DecidableEq

variable {D : Type} [DecidableEq D]

/-- Supply the routes for each device. Only the initial device sets the
starting screen and viewport. Events at the same tick run in list order.
Reject input from an inactive device or an earlier tick. -/
def session (flows : D → ScreenFlow S K I) (initial : D) :
    System (Session S D) (SessionInput D K) S where
  initial := ⟨(flows initial).initial,(flows initial).viewport,initial,0⟩
  step s input := do
    match input with
    | .select t d =>
      guard (s.tick ≤ t)
      return ⟨{s with device := d,tick := t},[]⟩
    | .resize t r =>
      guard (s.tick ≤ t)
      return ⟨{s with viewport := r,tick := t},[]⟩
    | .gesture d events =>
      guard (d = s.device)
      let first ← events.head?
      guard (s.tick ≤ first.atTime)
      let last ← events.getLast?
      let c ← (flows d).system.step (s.screen,s.viewport) (.gesture events)
      return ⟨{s with screen := c.state.1,tick := last.atTime},c.signals⟩

/-- Check the current screen with the active device after each input.
A device change can expose a missing control without a screen transition. -/
def firstSessionIssue? (flows : D → ScreenFlow S K I) (initial : D)
    (inputs : List (SessionInput D K)) :=
  (session flows initial).firstStateIssue?
    (fun s => (flows s.device).check s.screen s.viewport) inputs

theorem firstSessionIssue?_none (flows : D → ScreenFlow S K I) (initial : D)
    (inputs : List (SessionInput D K)) :
    firstSessionIssue? flows initial inputs = none ↔
      ∀ pre, pre <+: inputs → ∃ s,
        (session flows initial).endpoint (session flows initial).initial pre = some s ∧
          (flows s.device).check s.screen s.viewport = none :=
  (session flows initial).firstStateIssue?_eq_none _ inputs

end ScreenFlow
end Gamelib
