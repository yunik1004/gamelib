import Gamelib.Core.Foundation.Types

/-! Round rational coordinates to a fixed grid and bound the error of each operation. -/

namespace Gamelib

/-- A positive number of equal subdivisions per unit. -/
structure Precision where
  divisions : Nat
  positive : 0 < divisions := by decide
  deriving Repr, DecidableEq

namespace Precision

def ofNat? (n : Nat) : Option Precision :=
  if h : 0 < n then some ⟨n,h⟩ else none

/-- Round to the nearest grid point. Ties go toward positive infinity. -/
def round (p : Precision) (v : Rat) : Rat :=
  ((v*p.divisions + 1/2).floor : Rat)/p.divisions

/-- Check the denominator and absolute error of a proposed approximation.
This checks an error budget, not membership on a particular grid. -/
def within (n : Nat) (a b : Rat) : Bool :=
  b.den ≤ n && 2*n*(a-b).abs ≤ 1

theorem round_den (p : Precision) (v : Rat) : (p.round v).den ≤ p.divisions := by
  have h : (p.divisions : Int) ≠ 0 := by have := p.positive; omega
  unfold round
  rw [← Rat.intCast_natCast, ← Rat.divInt_eq_div, Rat.den_divInt, ite_eq_right h]
  exact Nat.div_le_self _ _

theorem round_error (p : Precision) (v : Rat) :
    2*p.divisions*(v-p.round v).abs ≤ 1 := by
  have hp := Rat.natCast_pos.mpr p.positive
  have eq : p.round v * p.divisions = ((v*p.divisions+1/2).floor : Rat) :=
    Rat.div_mul_cancel (by exact Rat.ne_of_gt hp)
  have lo := Rat.floor_le (v*p.divisions+1/2)
  have hi := Rat.lt_floor_add_one (v*p.divisions+1/2)
  rw [Rat.intCast_add, Rat.intCast_one] at hi
  by_cases h : 0 ≤ v-p.round v
  · rw [Rat.abs_of_nonneg h]
    grind
  · rw [Rat.abs_of_nonpos (by grind)]
    grind

theorem within_round (p : Precision) (v : Rat) :
    within p.divisions v (p.round v) := by
  simp [within,p.round_den v,p.round_error v]

/-- Round a measurement without changing the unit tag. -/
def quantity (p : Precision) {U : Type} (v : Quantity U Rat) : Quantity U Rat :=
  ⟨p.round v.value⟩

end Precision
end Gamelib
