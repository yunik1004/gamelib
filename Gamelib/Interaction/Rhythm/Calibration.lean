import Gamelib.Core.Foundation.Types

/-! Find the signed offsets that place each recorded input inside its target.
Pair the events before calibration. All times use the same tick unit. -/

namespace Gamelib

/-- One recorded tick and its intended hit window, including both endpoints. -/
structure TimingSample where
  recorded : Nat
  target : Interval Nat

namespace TimingSample

/-- Add the offset to the recorded tick. A negative result misses the target. -/
def accepts (s : TimingSample) (offset : Int) : Bool :=
  let t := (s.recorded : Int) + offset
  decide ((s.target.first : Int) ≤ t ∧ t ≤ (s.target.last : Int))

private def narrow (bounds : Interval Int) (s : TimingSample) : Option (Interval Int) :=
  let lo := max bounds.first ((s.target.first : Int) - s.recorded)
  let hi := min bounds.last ((s.target.last : Int) - s.recorded)
  if h : lo ≤ hi then some ⟨lo, hi, h⟩ else none

/-- Intersect the allowed settings with all sample constraints in one pass.
Return the initial bounds for no samples and `none` for incompatible constraints. -/
def offsets? (samples : List TimingSample) (bounds : Interval Int) : Option (Interval Int) :=
  samples.foldlM narrow bounds

/-- The result contains exactly the allowed offsets that satisfy every pair. -/
theorem offsets?_iff (samples : List TimingSample) (bounds : Interval Int) (offset : Int) :
    (∃ r, offsets? samples bounds = some r ∧ r.contains offset) ↔
      bounds.contains offset ∧ ∀ s ∈ samples, s.accepts offset := by
  induction samples generalizing bounds with
  | nil => simp [offsets?]
  | cons s rest ih =>
    change (∃ r, (narrow bounds s >>= offsets? rest) = some r ∧ r.contains offset) ↔ _
    simp only [narrow, List.forall_mem_cons]
    split
    · simp only [Option.bind_eq_bind, Option.bind, ih]
      simp only [Interval.contains, accepts, decide_eq_true_eq]
      rw [← and_assoc]
      exact and_congr (by omega) Iff.rfl
    · simp [Interval.contains, accepts]
      intros
      omega

end TimingSample
end Gamelib
