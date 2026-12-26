import Gamelib.Core.FirstHit.Streak

/-! Rewards that a player can reach only for some days, and draws from a table with a guarantee.

`Visitor` counts what a player earns by playing. `paywalled` lists the rewards that no listed player reaches in the time, so only money reaches them. `Banner` gives the exact chance and the exact
worst price of a card. The hours and the income of a visitor are statements of the designer until records of real players replace them. -/

namespace Gamelib.Lab

/-- A player who pays nothing. The player plays `minutes` on each of `days` days and earns `income` in an hour. `start` is what the player owns at the beginning. -/
structure Visitor where
  name : String
  days : Nat
  minutes : Nat
  income : Nat
  start : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- A reward and its price in the same unit as the income. -/
structure Prize where
  name : String
  price : Nat
  deriving Repr, DecidableEq, Inhabited

namespace Visitor
variable (v : Visitor)

/-- Everything that the player owns after a number of minutes. Fractions of a unit do not count. -/
def owns (minutes : Nat) : Nat := v.start + v.income*minutes/60
/-- The least number of minutes to a price, without regard to the days. It is `none` if the income is zero and the start does not suffice. -/
def need? (price : Nat) : Option Nat := if price ≤ v.start then some 0 else if v.income = 0 then none else some (((price-v.start)*60 + v.income-1)/v.income)
/-- The player reaches the price in the listed days. -/
def reaches (price : Nat) : Bool := (v.need? price).any (· ≤ v.days*v.minutes)
/-- The day of the reward, counted from one. A reward that the player owns at the start has day zero. The answer is `none` if the days do not suffice. -/
def day? (price : Nat) : Option Nat := (v.need? price).bind fun n => if n ≤ v.days*v.minutes then some ((n+v.minutes-1)/max 1 v.minutes) else none

/-- The minutes suffice, and one minute less does not. -/
theorem need?_least {price n : Nat} (h : v.need? price = some n) : price ≤ v.owns n ∧ ∀ m < n, v.owns m < price := by
  unfold need? at h
  split at h
  · cases h; exact ⟨by unfold owns; omega,by simp⟩
  split at h
  · cases h
  rename_i a b
  cases h
  have pos : 0 < v.income := by omega
  constructor
  · unfold owns
    have : (price-v.start) ≤ v.income*(((price-v.start)*60 + v.income-1)/v.income)/60 := by
      rw [Nat.le_div_iff_mul_le (by decide)]
      have := Nat.lt_mul_div_succ ((price-v.start)*60 + v.income-1) pos
      rw [Nat.mul_add] at this
      omega
    omega
  · intro m lt
    unfold owns
    have : v.income*m/60 < price-v.start := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      have h := (Nat.le_div_iff_mul_le pos).mp (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul,Nat.mul_comm m] at h
      omega
    omega
end Visitor

/-- Rewards that none of these players reaches in the time. Without a player each reward is in the list. -/
def paywalled (visitors : List Visitor) (prizes : List Prize) : List String :=
  (prizes.filter fun p => !visitors.any (·.reaches p.price)).map (·.name)

theorem paywalled_nil {visitors : List Visitor} {prizes : List Prize} (h : paywalled visitors prizes = []) {p : Prize} (mem : p ∈ prizes) :
    ∃ v ∈ visitors, ∃ n ≤ v.days*v.minutes, p.price ≤ v.owns n := by
  have := List.filter_eq_nil_iff.mp (List.map_eq_nil_iff.mp h) p mem
  simp only [Bool.not_eq_true',Bool.not_eq_false,List.any_eq_true] at this
  obtain ⟨v,hv,ok⟩ := this
  obtain ⟨n,e,le⟩ := (Option.any_eq_true ..).mp ok
  exact ⟨v,hv,n,of_decide_eq_true le,(v.need?_least e).1⟩

/-- Draws for one wanted card. The card has `wins` of `tickets` tickets in each draw. `sure` is the number of misses in a row after which the player gets the card in the next draw. A hit
starts the count again. `price` is the price of one draw. -/
structure Banner where
  wins : Nat
  tickets : Nat
  sure : Nat
  price : Nat
  deriving Repr, DecidableEq, Inhabited

namespace Banner
variable (b : Banner)
/-- The chance is no chance, or the table is empty. -/
def broken : Bool := b.tickets ≤ b.wins || b.wins = 0
/-- The table of each draw before the sure one. A table without a possible card gives no tickets to a miss either, so check `broken` first. -/
def table : List (Distribution Bool) :=
  if h : 0 < b.wins + (b.tickets-b.wins) then List.replicate b.sure ⟨[(true,b.wins),(false,b.tickets-b.wins)],by simpa using h⟩ else List.replicate b.sure (.certain false)
/-- The exact chance of at least `copies` cards for a sum of money, after `carry` misses. -/
def chance (money : Nat) (copies : Nat := 1) (carry : Nat := 0) : Rat := FirstHit.Streak.chance id b.table carry (money/max 1 b.price) copies
/-- The price of one card in the worst case, after `carry` misses. -/
def worst (carry : Nat := 0) : Nat := b.price*(b.sure+1-min carry b.sure)
/-- The mean number of draws for one card, counted exactly. -/
def mean : Rat := let miss : Rat := (b.tickets-b.wins : Nat)/(b.tickets : Rat); ((List.range (b.sure+1)).map fun k => miss^k).sum

/-- With the worst price the card is certain. -/
theorem worst_sure {carry : Nat} (price : 0 < b.price) : b.chance (b.worst carry) 1 carry = 1 := by
  have len : b.table.length = b.sure := by unfold table; split <;> simp
  apply FirstHit.Streak.chance_one
  rw [len,worst,Nat.max_eq_right price,Nat.mul_div_cancel_left _ price]
  omega
end Banner
end Gamelib.Lab
