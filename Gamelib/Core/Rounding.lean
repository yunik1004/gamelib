/-! Round exact rational values and count whole units for a required amount. -/

namespace Gamelib

inductive Rounding where
  | down | up
  deriving Repr, DecidableEq

/-- Floor or ceiling, including for negative inputs. -/
def Rounding.apply (mode : Rounding) (value : Rat) : Int :=
  match mode with
  | .down => value.floor
  | .up => value.ceil

theorem Rounding.apply_mono (mode : Rounding) {x y : Rat} (h : x ≤ y) :
    mode.apply x ≤ mode.apply y := by
  cases mode with
  | down => exact Rat.floor_monotone h
  | up => exact Rat.ceil_le_iff.mpr (Rat.le_trans h Rat.le_ceil)

def Rounding.scale (mode : Rounding) (factor : Rat) (n : Nat) : Int :=
  mode.apply (factor * (n : Rat))

/-- The least number of units of positive size needed to cover an amount.
An empty request needs zero units. -/
def Rounding.ceilDiv (amount size : Nat) (_positive : 0 < size := by decide) : Nat :=
  (amount + (size - 1)) / size

theorem Rounding.ceilDiv_le_iff (amount size count : Nat) (positive : 0 < size) :
    ceilDiv amount size positive ≤ count ↔ amount ≤ count * size := by
  unfold ceilDiv
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul positive, Nat.succ_mul]
  omega

/-- For a runtime size, reject zero even if the requested amount is zero. -/
def Rounding.ceilDiv? (amount size : Nat) : Option Nat :=
  if h : 0 < size then some (ceilDiv amount size h) else none

/-- A successful count covers the request and every smaller count falls short. -/
theorem Rounding.ceilDiv?_eq_some (amount size count : Nat) :
    ceilDiv? amount size = some count ↔
      0 < size ∧ amount ≤ count * size ∧ ∀ n < count, n * size < amount := by
  unfold ceilDiv?
  split
  next h =>
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨h, (ceilDiv_le_iff _ _ _ h).mp (Nat.le_refl _), fun n lt => ?_⟩
      exact Nat.lt_of_not_ge fun le => Nat.not_le_of_gt lt ((ceilDiv_le_iff _ _ _ h).mpr le)
    · rintro ⟨_, cover, small⟩
      refine Nat.le_antisymm ((ceilDiv_le_iff _ _ _ h).mpr cover) (Nat.le_of_not_gt ?_)
      intro lt
      exact Nat.not_le_of_gt (small _ lt) ((ceilDiv_le_iff _ _ _ h).mp (Nat.le_refl _))
  next h => simp [h]

end Gamelib
