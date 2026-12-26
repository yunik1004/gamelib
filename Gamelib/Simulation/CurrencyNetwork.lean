import Gamelib.Core.Foundation.Sum
import Gamelib.Simulation.MarketConvergence

/-! Certify a bound on circulating value across any finite list of currencies. -/

namespace Gamelib

/-- List the currencies in scope once each. Measure all stocks and new issues in
a common value unit. `rate i j` is the output in j per unit of i, including
retention when i and j are the same. -/
structure CurrencyNetwork (K : Type) where
  keys : List K
  distinct : keys.Nodup := by decide
  mint : K → Rat
  rate : K → K → Rat

namespace CurrencyNetwork
variable {K : Type} (e : CurrencyNetwork K)

/-- Combined value over the listed currencies. -/
def total (stock : K → Rat) := sumBy stock e.keys

/-- Simultaneous conversion using opening balances, followed by issuance. -/
def step (stock : K → Rat) (j : K) :=
  e.mint j + e.total (fun i => stock i * e.rate i j)

/-- Largest output per unit of a single input currency, with zero as a floor. -/
def maxOutput : Rat := (e.keys.map (fun i => e.total (e.rate i))).foldl max 0

/-- Require nonnegative cap, issues and rates. At the largest output rate
the entire opening cap plus new issues must still fit. -/
def stable (cap : Rat) : Bool :=
  0 ≤ cap && e.keys.all (fun i => 0 ≤ e.mint i &&
    e.keys.all (fun j => 0 ≤ e.rate i j)) &&
    e.total e.mint + cap * e.maxOutput ≤ cap

/-- All listed balances are nonnegative and their sum fits the cap. -/
def Within (cap : Rat) (stock : K → Rat) : Prop :=
  (∀ i ∈ e.keys, 0 ≤ stock i) ∧ e.total stock ≤ cap

private theorem splitSum (xs : List K) (f g : K → Rat) :
    sumBy (fun k => f k + g k) xs = sumBy f xs + sumBy g xs := by
  induction xs with
  | nil => simp [Rat.zero_add]
  | cons a xs ih => simp [sumBy] at *; grind

private theorem scaleSum (xs : List K) (c : Rat) (f : K → Rat) :
    sumBy (fun k => c * f k) xs = c * sumBy f xs := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [sumBy,Rat.mul_add] at *; grind

private theorem converted (xs : List K) (stock : K → Rat) :
    e.total (fun j => sumBy (fun i => stock i * e.rate i j) xs) =
      sumBy (fun i => stock i * e.total (e.rate i)) xs := by
  induction xs with
  | nil =>
    unfold total
    generalize e.keys = ys
    induction ys <;> simp_all [Rat.zero_add]
  | cons a xs ih =>
    simp only [total,sumBy,List.map_cons,List.sum_cons] at *
    rw [← ih]
    exact (splitSum e.keys (fun j => stock a * e.rate a j)
      (fun j => sumBy (fun i => stock i * e.rate i j) xs)).trans
      (congrArg (· + _) (scaleSum e.keys (stock a) (e.rate a)))

theorem total_step (stock : K → Rat) :
    e.total (e.step stock) = e.total e.mint + e.total (fun i => stock i * e.total (e.rate i)) :=
  (splitSum e.keys e.mint (fun j => e.total (fun i => stock i * e.rate i j))).trans
    (congrArg (e.total e.mint + ·) (e.converted e.keys stock))

private theorem maxBound (xs : List Rat) (start : Rat) :
    start ≤ xs.foldl max start ∧ ∀ r ∈ xs, r ≤ xs.foldl max start := by
  induction xs generalizing start with
  | nil => simp
  | cons a xs ih =>
    specialize ih (max start a)
    simp only [List.foldl_cons,List.forall_mem_cons]
    grind

private theorem monoSum (xs : List K) (f g : K → Rat) (h : ∀ i ∈ xs, f i ≤ g i) :
    sumBy f xs ≤ sumBy g xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    rw [List.forall_mem_cons] at h
    exact Rat.le_trans (Rat.add_le_add_right.mpr h.1) (Rat.add_le_add_left.mpr (ih h.2))

theorem step_within {cap : Rat} {stock : K → Rat} (ok : e.stable cap)
    (start : e.Within cap stock) : e.Within cap (e.step stock) := by
  simp only [stable,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  constructor
  · intro j hj
    refine Rat.add_nonneg (ok.1.2 j hj).1 ?_
    have bound := monoSum e.keys (fun _ => 0) (fun i => stock i * e.rate i j)
      (fun i hi => Rat.mul_nonneg (start.1 i hi) ((ok.1.2 i hi).2 j hj))
    rw [show sumBy (fun _ => (0 : Rat)) e.keys = 0 by
      generalize e.keys = xs; induction xs <;> simp_all [Rat.zero_add]] at bound
    exact bound
  · have m := maxBound (e.keys.map fun i => e.total (e.rate i)) 0
    rw [total_step]
    apply Rat.le_trans _ ok.2
    apply Rat.add_le_add_left.mpr
    rw [Rat.mul_comm cap]
    apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left start.2 m.1)
    unfold total
    rw [← scaleSum]
    apply monoSum
    intro i hi
    rw [Rat.mul_comm _ (stock i)]
    exact Rat.mul_le_mul_of_nonneg_left (m.2 _ (List.mem_map.mpr ⟨i,hi,rfl⟩)) (start.1 i hi)

private theorem maxTaken (xs : List Rat) (start : Rat) : xs.foldl max start = start ∨ xs.foldl max start ∈ xs := by
  induction xs generalizing start with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons,List.mem_cons]
    rcases ih (max start a) with h | h
    · rw [h]; grind
    · exact .inr (.inr h)

private theorem single [DecidableEq K] (xs : List K) (distinct : xs.Nodup) (i : K) (c : Rat) (f : K → Rat) :
    sumBy (fun k => (if k = i then c else 0) * f k) xs = if i ∈ xs then c * f i else 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at distinct
    have rest := ih distinct.2
    simp only [sumBy,List.map_cons,List.sum_cons,List.mem_cons] at *
    rw [rest]
    by_cases h : a = i
    · subst h; simp [distinct.1,Rat.add_zero]
    · simp [h,Ne.symm h,Rat.zero_add]

/-- With nonnegative issues and rates, the check is necessary and sufficient: a rejected cap has a portfolio within it that one round takes out of it. -/
theorem stable_iff {cap : Rat} (mints : ∀ i ∈ e.keys, 0 ≤ e.mint i) (rates : ∀ i ∈ e.keys, ∀ j ∈ e.keys, 0 ≤ e.rate i j) :
    e.stable cap ↔ 0 ≤ cap ∧ ∀ stock, e.Within cap stock → e.Within cap (e.step stock) := by
  classical
  constructor
  · intro ok
    refine ⟨?_,fun _ start => e.step_within ok start⟩
    simp only [stable,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1.1
  · rintro ⟨pos,all⟩
    simp only [stable,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    refine ⟨⟨pos,fun i hi => ⟨mints i hi,rates i hi⟩⟩,?_⟩
    -- Put the whole cap into one currency, or into none.
    have spike (i : K) := single e.keys e.distinct i cap
    rcases maxTaken (e.keys.map fun i => e.total (e.rate i)) 0 with h | h
    · have empty : e.total (fun _ => (0 : Rat)) = 0 := by
        unfold total; generalize e.keys = xs; induction xs <;> simp_all [Rat.zero_add]
      have := (all (fun _ => 0) ⟨fun _ _ => Rat.le_refl,by rw [empty]; exact pos⟩).2
      rw [total_step] at this
      simp only [Rat.zero_mul,empty] at this
      rw [maxOutput,h,Rat.mul_zero]
      exact this
    · obtain ⟨i,hi,eq⟩ := List.mem_map.mp h
      have value := spike i fun _ => 1
      simp only [Rat.mul_one,ite_eq_left hi] at value
      have := (all (fun k => if k = i then cap else 0) ⟨fun k _ => by dsimp only; split; exact pos; exact Rat.le_refl,by rw [total,value]; exact Rat.le_refl⟩).2
      rw [total_step] at this
      have out := spike i fun k => e.total (e.rate k)
      rw [ite_eq_left hi] at out
      rw [maxOutput,← eq]
      unfold total at *
      rw [out] at this
      exact this

/-- The same simultaneous update as a linear market. -/
def market : LinearMarket K := ⟨e.keys,e.distinct,e.mint,fun j i => e.rate i j⟩

theorem market_step : e.market.step = e.step := by
  funext x j
  simp [LinearMarket.step,step,market,total,Rat.mul_comm]

/-- Cache each listed balance once per round, as `LinearMarket.advance` does. -/
def advance [DecidableEq K] (stock : K → Rat) (rounds : Nat) : K → Rat := e.market.advance stock rounds

/-- Each round uses the preceding simultaneous update for every key. -/
theorem advance_eq [DecidableEq K] (x : K → Rat) (rounds : Nat) :
    e.advance x rounds = Nat.repeat e.step rounds x := by
  rw [advance,LinearMarket.advance_eq,market_step]

theorem advance_within [DecidableEq K] {cap : Rat} {stock : K → Rat}
    (ok : e.stable cap) (start : e.Within cap stock) (rounds : Nat) :
    e.Within cap (e.advance stock rounds) := by
  rw [advance_eq]
  induction rounds with
  | zero => exact start
  | succ n ih => exact e.step_within ok ih

end CurrencyNetwork
end Gamelib
