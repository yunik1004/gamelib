import Gamelib.Core.Foundation.Types

/-! Check the time between consecutive events in a recorded trace. -/

namespace Gamelib.Cadence

variable {T : Type} [LE T] [DecidableLE T] [LT T] [DecidableLT T] [Sub T]
  (bounds : Interval T)

/-- Return the first adjacent pair that fails the timing rule.
Times must increase in input order. Each gap must lie within the closed bounds.
A trace with fewer than two events has no pair to report. -/
def firstGapViolation : List T → Option (T × T)
  | a :: b :: rest =>
    if a < b ∧ bounds.contains (b - a) then firstGapViolation (b :: rest)
    else some (a,b)
  | _ => none

theorem firstGapViolation_eq_none_iff (times : List T) :
    firstGapViolation bounds times = none ↔
      ∀ p ∈ times.zip times.tail, p.1 < p.2 ∧ bounds.contains (p.2 - p.1) := by
  induction times with
  | nil => simp [firstGapViolation]
  | cons a times ih =>
    cases times with
    | nil => simp [firstGapViolation]
    | cons b rest =>
      rw [firstGapViolation]
      split <;> simp_all [List.zip_cons_cons]

/-- Require at least one observed gap. Check each adjacent pair in input order. -/
def checkGaps (times : List T) : Bool :=
  match times with
  | _ :: _ :: _ => (firstGapViolation bounds times).isNone
  | _ => false

theorem checkGaps_iff (times : List T) :
    checkGaps bounds times ↔ 2 ≤ times.length ∧
      ∀ p ∈ times.zip times.tail, p.1 < p.2 ∧ bounds.contains (p.2 - p.1) := by
  rw [← firstGapViolation_eq_none_iff]
  match times with
  | [] | [_] | _ :: _ :: _ => simp [checkGaps]

end Gamelib.Cadence
