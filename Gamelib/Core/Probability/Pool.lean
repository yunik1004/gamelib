import Gamelib.Core.Probability.Rates

/-! Pools of dice that count successes. A pool for the attack and a pool for the defense give the damage. All chances are exact fractions, so a designer reads the
numbers of a rule and not of a sample. -/

namespace Gamelib.Pool

/-- One die with `good` faces that count as one success and `bad` faces that count as nothing. -/
def die (good bad : Nat) (some_ : 0 < bad + good := by decide) : Distribution Nat := ⟨[(0,bad),(1,good)],by simpa using some_⟩

/-- The successes of two independent pools together. -/
def both (a b : Distribution Nat) : Distribution Nat := (a.productWith b (· + ·)).compact

/-- The successes of `n` equal dice. The die can also have faces with two or more successes. -/
def roll (die : Distribution Nat) : Nat → Distribution Nat
  | 0 => .certain 0
  | n+1 => both (roll die n) die

/-- Successes of the attack that the defense does not answer. More defense than attack gives zero. -/
def margin (attack defense : Distribution Nat) : Distribution Nat := (attack.productWith defense (· - ·)).compact

/-- Damage of `a` attack dice against `d` defense dice of the same kind. -/
def damage (die : Distribution Nat) (a d : Nat) : Distribution Nat := margin (roll die a) (roll die d)

/-- The chance of at least `k`. -/
def atLeast (d : Distribution Nat) (k : Nat) : Rat := d.probability (k ≤ ·)

def mean (d : Distribution Nat) : Rat := d.expectation fun n => n

/-- The chances of all results of an attack have the sum one. -/
theorem damage_total (die : Distribution Nat) (a d : Nat) : ((damage die a d).rates.map Prod.snd).sum = 1 := Distribution.sum_rates _

theorem mean_both (a b : Distribution Nat) : mean (both a b) = mean a + mean b := by
  simp only [mean,both,Distribution.expectation_compact,Distribution.expectation_productWith,Rat.natCast_add,Distribution.expectation_add_const]
  rw [show (fun x : Nat => (x : Rat) + b.expectation fun n => (n : Rat)) = fun x : Nat => (b.expectation fun n => (n : Rat)) + (x : Rat) from
    funext fun x => Rat.add_comm ..,Distribution.expectation_add_const,Rat.add_comm]

/-- The mean of a pool grows by the same number for each die. -/
theorem mean_roll (die : Distribution Nat) (n : Nat) : mean (roll die n) = n * mean die := by
  induction n with
  | zero => simp [roll,mean,Distribution.expectation_certain,Rat.zero_mul]
  | succ n ih => rw [roll,mean_both,ih]; simp only [Rat.natCast_add]; grind

/-- One more attack die never lowers the mean damage. -/
theorem damage_attack (die : Distribution Nat) (a d : Nat) : mean (damage die a d) ≤ mean (damage die (a+1) d) := by
  simp only [mean,damage,margin,roll,both,Distribution.expectation_compact,Distribution.expectation_productWith]
  apply Distribution.expectation_mono; intro x _
  rw [← Distribution.expectation_const die ((roll die d).expectation fun b => ((x - b : Nat) : Rat))]
  apply Distribution.expectation_mono; intro y _
  apply Distribution.expectation_mono; intro b _
  exact Rat.natCast_le_natCast.mpr (by omega)

/-- One more defense die never raises the mean damage. -/
theorem damage_defense (die : Distribution Nat) (a d : Nat) : mean (damage die a (d+1)) ≤ mean (damage die a d) := by
  simp only [mean,damage,margin,roll,both,Distribution.expectation_compact,Distribution.expectation_productWith]
  apply Distribution.expectation_mono; intro x _
  apply Distribution.expectation_mono; intro b _
  rw [← Distribution.expectation_const die ((x - b : Nat) : Rat)]
  apply Distribution.expectation_mono; intro y _
  exact Rat.natCast_le_natCast.mpr (by omega)

/-- The mean and the variance of the damage for each number of attack dice up to `mostA` and defense dice up to `mostD`. Build this table once and give it to the simulation. -/
def table (die : Distribution Nat) (mostA mostD : Nat) : Array (Array (Rat × Rat)) :=
  let pools (n : Nat) := ((List.range n).foldl (fun (out : Array (Distribution Nat)) _ => out.push (both (out.back?.getD (.certain 0)) die)) #[.certain 0])
  let defense := pools mostD
  (pools mostA).map fun a => defense.map fun d => let m := margin a d; (mean m,m.variance fun n => n)

end Gamelib.Pool
