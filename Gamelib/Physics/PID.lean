import Gamelib.Core.Foundation.Types

/-! Sample a proportional, integral and derivative (PID) controller on one axis.
Use the same time unit for the elapsed time and the controller gains.
The controller stores the error integral even if the actuator clips the command. -/

namespace Gamelib

/-- Signed gains for the error, its integral and its rate of change. -/
structure PID where
  kp : Rat
  ki : Rat
  kd : Rat
  deriving Repr, DecidableEq

namespace PID

/-- The previous error and its time integral. Use `{}` to reset both. -/
structure State where
  previous : Option Rat := none
  integral : Rat := 0
  deriving Repr, DecidableEq

/-- The state for the next sample and the output before actuator limits. -/
structure Sample where
  state : State
  output : Rat
  deriving Repr, DecidableEq

/-- Subtract the measurement from the target. Add the current error times `dt`
to the integral before computing the output. Use a backward difference of the
error for the derivative. Without a previous error, use zero for the derivative. -/
def step (pid : PID) (s : State) (target measured dt : Rat)
    (_positive : 0 < dt := by decide +kernel) : Sample :=
  let error := target - measured
  let integral := s.integral + error * dt
  let rate := match s.previous with
    | some old => (error - old) / dt
    | none => 0
  ⟨⟨some error, integral⟩, pid.kp * error + pid.ki * integral + pid.kd * rate⟩

/-- Return no sample if the elapsed time is zero or negative. -/
def step? (pid : PID) (s : State) (target measured dt : Rat) : Option Sample :=
  if h : 0 < dt then some (pid.step s target measured dt h) else none

theorem step?_eq_none (pid : PID) (s : State) (target measured dt : Rat) :
    pid.step? s target measured dt = none ↔ dt ≤ 0 := by
  simp [step?]
  grind

/-- Clip only the output to the closed interval of actuator commands. -/
def Sample.command (sample : Sample) (limits : Interval Rat) : Rat :=
  max limits.first (min limits.last sample.output)

theorem Sample.command_bounds (sample : Sample) (limits : Interval Rat) :
    limits.contains (sample.command limits) := by
  have := limits.ordered
  simp only [command, Interval.contains, Rat.max_def, Rat.min_def]
  grind

theorem Sample.command_eq_iff (sample : Sample) (limits : Interval Rat) :
    sample.command limits = sample.output ↔ limits.contains sample.output := by
  refine ⟨fun h => h ▸ sample.command_bounds limits, ?_⟩
  simp only [command, Interval.contains, Rat.max_def, Rat.min_def]
  grind

end PID
end Gamelib
