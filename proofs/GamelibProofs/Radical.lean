import GamelibProofs.RealGeometry
import Gamelib.Core.Radical

/-! Interpret rational bounds of a square root over the reals. -/

namespace Gamelib.Radical

/-- The principal real square root lies in the returned interval.
The width is at most the reciprocal of the requested precision. -/
theorem sqrtBounds?_real {x : ℚ} {precision : ℕ} {b : ℚ × ℚ}
    (h : sqrtBounds? x precision = some b) :
    (b.1 : ℝ) ≤ √(x : ℝ) ∧ √(x : ℝ) ≤ (b.2 : ℝ) ∧
      (b.2 : ℝ) - b.1 ≤ 1 / (precision : ℝ) := by
  obtain ⟨lo,lower,upper,le,width⟩ := sqrtBounds?_spec h
  have hi := Rat.le_trans lo le
  have left := Real.sqrt_le_sqrt (show (b.1 : ℝ) * b.1 ≤ (x : ℝ) by exact_mod_cast lower)
  have right := Real.sqrt_le_sqrt (show (x : ℝ) ≤ (b.2 : ℝ) * b.2 by exact_mod_cast upper)
  rw [Real.sqrt_mul_self (by exact_mod_cast lo)] at left
  rw [Real.sqrt_mul_self (by exact_mod_cast hi)] at right
  refine ⟨left,right,?_⟩
  have hw : ((b.2 - b.1 : ℚ) : ℝ) ≤ ((1 / (precision : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr width
  push_cast at hw
  exact hw

end Gamelib.Radical
