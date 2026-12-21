import Gamelib.Time.Pulse.Basic
import Gamelib.Time.Schedule.Window

/-! Count active ticks in a recurring window without listing its occurrences. -/

namespace Gamelib.Cycle.Pulse

variable (p : Pulse)

private def before (t : Nat) :=
  let elapsed := t - p.cycle.first
  let period := p.cycle.period
  elapsed / period * min p.width period + min (elapsed % period) p.width

/-- Count the ticks from `w.start` through `w.stop - 1` at which the pulse is active.
Overlapping occurrences count once. A pulse of width zero contributes no ticks.
The calculation uses two endpoint counts and does not iterate over the window. -/
def activeTicks (w : Window) : Nat :=
  p.before w.stop - p.before w.start

private theorem increment (d period width : Nat) (pos : 0 < period) :
    (d + 1) / period * min width period + min ((d + 1) % period) width =
      d / period * min width period + min (d % period) width +
        if d % period < width then 1 else 0 := by
  have old := Nat.mod_add_div d period
  have next := Nat.mod_add_div (d + 1) period
  have bound := Nat.mod_lt d pos
  by_cases wrap : (d + 1) % period = 0
  · rw [Nat.succ_div_of_mod_eq_zero wrap, Nat.mul_add, Nat.mul_one] at next
    rw [Nat.succ_div_of_mod_eq_zero wrap, Nat.add_mul, Nat.one_mul]
    split <;> omega
  · rw [Nat.succ_div_of_mod_ne_zero wrap] at next ⊢
    split <;> omega

private theorem before_succ (t : Nat) :
    p.before (t + 1) = p.before t + if p.active t then 1 else 0 := by
  by_cases started : p.cycle.first ≤ t
  · simp only [before, active, started, decide_true, Bool.true_and, decide_eq_true_eq,
      show t + 1 - p.cycle.first = t - p.cycle.first + 1 by omega]
    exact increment _ _ _ p.cycle.positive
  · simp [before, active, started, Nat.sub_eq_zero_of_le (show t + 1 ≤ p.cycle.first by omega),
      Nat.sub_eq_zero_of_le (show t ≤ p.cycle.first by omega)]

private theorem before_add (start length : Nat) :
    p.before (start + length) =
      p.before start + (List.range' start length).countP p.active := by
  induction length with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, before_succ, ih, List.range'_concat, List.countP_append]
    simp [Nat.add_assoc]

/-- The endpoint calculation agrees with checking each tick of the half-open window. -/
theorem activeTicks_eq_countP (w : Window) :
    p.activeTicks w = (List.range' w.start (w.stop - w.start)).countP p.active := by
  have span := p.before_add w.start (w.stop - w.start)
  rw [Nat.add_sub_of_le (Nat.le_of_lt w.ordered)] at span
  rw [activeTicks, span, Nat.add_sub_cancel_left]

end Gamelib.Cycle.Pulse
