import Gamelib.Interaction.Hold.Input

/-! Compare hold and toggle controls for one continuous action.
Read key states in order. A repeated down sample does not start a second press. -/

namespace Gamelib

/-- Hold keeps an action on until release. Toggle switches it on or off at each press. -/
inductive ControlMode where
  | hold
  | toggle
  deriving Repr, DecidableEq

namespace ControlMode

/-- Track the physical key separately from the action. Start with both off. -/
structure State where
  down : Bool := false
  active : Bool := false
  deriving Repr, DecidableEq

variable {K : Type} [DecidableEq K] (mode : ControlMode) (key : K)

/-- Process one sample or edge. Ignore ticks and other keys.
Cancel stops the action. If the key is down, release it before the next press.
If the device loses the release event, supply an up sample after cancellation. -/
def step (s : State) : Hold.Input K → State
  | .tick => s
  | .cancel => { s with active := false }
  | .key k =>
    if k.key ≠ key ∨ k.down = s.down then s
    else ⟨k.down, match mode with
      | .hold => k.down
      | .toggle => if k.down then !s.active else s.active⟩

/-- Replay a single key in input order. Reuse the last state only for the same key and mode. -/
def run (events : List (Hold.Input K)) (initial : State := {}) :=
  events.foldl (mode.step key) initial

theorem run_append (xs ys : List (Hold.Input K)) (s : State) :
    mode.run key (xs ++ ys) s = mode.run key ys (mode.run key xs s) :=
  List.foldl_append

/-- A repeated sample cannot change the action, even after cancellation. -/
theorem step_repeat (s : State) :
    mode.step key s (.key ⟨key,s.down⟩) = s := by
  simp [step]

/-- Press and release a key that starts up. A toggle changes once per click. -/
theorem toggle_click (active : Bool) :
    toggle.run key [.key ⟨key,true⟩,.key ⟨key,false⟩] ⟨false,active⟩ =
      ⟨false,!active⟩ := by
  simp [run,step]

/-- A hold cannot remain active with the key up, including after interruption. -/
theorem hold_active_down (events : List (Hold.Input K)) (s : State)
    (valid : s.active → s.down) : (hold.run key events s).active → (hold.run key events s).down := by
  induction events generalizing s with
  | nil => exact valid
  | cons event events ih =>
    apply ih (hold.step key s event)
    cases event with
    | tick => exact valid
    | cancel => simp [step]
    | key k =>
      simp only [step]
      split
      · exact valid
      · exact id

/-- After cancellation with the key down, no sequence without its release can restart the action. -/
theorem cancel_until_release (events : List (Hold.Input K)) (active : Bool)
    (noRelease : Hold.Input.key ⟨key,false⟩ ∉ events) :
    mode.run key (.cancel :: events) ⟨true,active⟩ = ⟨true,false⟩ := by
  change mode.run key events ⟨true,false⟩ = _
  induction events with
  | nil => rfl
  | cons event events ih =>
    simp only [List.mem_cons,not_or] at noRelease
    have same : mode.step key ⟨true,false⟩ event = ⟨true,false⟩ := by
      cases event with
      | tick | cancel => rfl
      | key k =>
        obtain ⟨k,d⟩ := k
        cases d <;> simp_all [step] <;> exact Ne.symm noRelease.1
    change mode.run key events (mode.step key ⟨true,false⟩ event) = _
    rw [same]
    exact ih noRelease.2

end ControlMode
end Gamelib
