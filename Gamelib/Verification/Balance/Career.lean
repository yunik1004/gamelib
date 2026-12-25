import Gamelib.Verification.Balance.Lab

/-! Growth between repeated runs: permanent upgrades with prices, players who save for them, and the results by run number. Your simulation plays the single
runs. The checks find walls, long times without a purchase and players who never win. -/

namespace Gamelib.Career

/-- A permanent upgrade. `prices` holds the price of each level. `needs` lists other upgrades by their number in the shop and the level that they must have. -/
structure Item where
  name : String
  prices : List Nat
  needs : List (Nat × Nat) := []
  deriving Repr, DecidableEq, Inhabited

/-- The permanent upgrades that one currency buys. Use one shop for each currency. -/
structure Shop where
  items : List Item
  deriving Repr, DecidableEq, Inhabited

/-- What a player owns between two runs. `spent` counts all coins that the player has paid. -/
structure Stock where
  levels : List Nat
  coins : Nat := 0
  spent : Nat := 0
  deriving Repr, DecidableEq, Inhabited

def Stock.level (s : Stock) (i : Nat) : Nat := s.levels.getD i 0

namespace Shop
variable (shop : Shop)

/-- A new player. -/
def empty : Stock := {levels := shop.items.map fun _ => 0}

/-- The price of the next level, or `none` if the item has no more levels or misses a need. -/
def price? (s : Stock) (i : Nat) : Option Nat := do
  let item ← shop.items[i]?
  if item.needs.all fun (j,n) => n ≤ s.level j then item.prices[s.level i]? else none

/-- Buy the next level of an item. -/
def buy? (s : Stock) (i : Nat) : Option Stock :=
  match shop.price? s i with
  | none => none
  | some p => if p ≤ s.coins ∧ i < s.levels.length then some ⟨s.levels.set i (s.level i + 1),s.coins - p,s.spent + p⟩ else none

/-- A purchase adds one level and keeps the sum of owned and spent coins. -/
theorem buy?_pays {s t : Stock} {i : Nat} (h : shop.buy? s i = some t) :
    t.coins + t.spent = s.coins + s.spent ∧ t.level i = s.level i + 1 := by
  unfold buy? at h
  split at h
  · cases h
  split at h
  · rename_i ok
    cases h
    refine ⟨by simp only []; omega,?_⟩
    simp [Stock.level,List.getD_eq_getElem?_getD,ok.2]
  · cases h

/-- Buy what the player wishes until the coins do not suffice or no wish is left. A player who cannot pay for the wish saves the coins. -/
def spend (wish : Stock → Option Nat) (s : Stock) : Nat → Stock × List Nat
  | 0 => (s,[])
  | n+1 => match (wish s).bind fun i => (shop.buy? s i).map (i,·) with
    | none => (s,[])
    | some (i,t) => let (u,rest) := spend wish t n; (u,i :: rest)

theorem spend_keeps (wish : Stock → Option Nat) (s : Stock) (n : Nat) :
    (shop.spend wish s n).1.coins + (shop.spend wish s n).1.spent = s.coins + s.spent := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [spend]
    split
    · rfl
    · rename_i i t eq
      obtain ⟨j,-,found⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨u,buy,same⟩ := Option.map_eq_some_iff.mp found
      cases same
      exact (ih t).trans (shop.buy?_pays buy).1

/-- All levels of all items. -/
def levels : Nat := (shop.items.map (·.prices.length)).sum
/-- The price of everything. -/
def total : Nat := (shop.items.map (·.prices.sum)).sum
/-- The player owns every level of every item. -/
def sold (s : Stock) : Bool := shop.items.zipIdx.all fun (item,i) => item.prices.length ≤ s.level i

/-- A player who always wants the cheapest next level. -/
def cheapest (s : Stock) : Option Nat :=
  ((List.range shop.items.length).foldl (init := (none : Option (Nat × Nat))) fun best i =>
    match shop.price? s i with
    | some p => if best.all (p < ·.2) then some (i,p) else best
    | none => best).map (·.1)

/-- A player who wants each item of the list in full before the next one. An item with an unmet need waits. -/
def inOrder (l : List Nat) (s : Stock) : Option Nat := l.find? fun i => (shop.price? s i).isSome

/-- Items that no player can ever buy: an unknown need, a need above the last level or needs in a circle. Prices do not matter. -/
def stuck : List String :=
  let rich : Stock := {shop.empty with coins := shop.total}
  let wish (s : Stock) := (List.range shop.items.length).find? fun i => (shop.price? s i).isSome
  let last := (shop.spend wish rich shop.levels).1
  (shop.items.zipIdx.filter fun (item,i) => last.level i < item.prices.length).map (·.1.name)
end Shop

/-- One run of a career. `before` holds the levels at its start, `income` its coins and `after` the stock after the purchases that follow. -/
structure Entry (R : Type) where
  /-- The number of runs before this one. -/
  number : Nat
  before : List Nat
  result : R
  income : Nat
  bought : List Nat
  after : Stock
  deriving Repr, Inhabited

variable {R : Type}

/-- Play `runs` runs with one player. `run` receives the levels of the shop, the results of all earlier runs with the last one first and its dice. It gives the result and the coins. Use the
earlier results for a player who learns or for a difficulty that rises after a win. The player buys after each run. -/
def play (shop : Shop) (wish : Stock → Option Nat) (run : List Nat → List R → Lab.Dice → R × Nat) (runs : Nat) (dice : Lab.Dice)
    (stock : Stock := shop.empty) (past : List R := []) : List (Entry R) :=
  match runs with
  | 0 => []
  | n+1 =>
    let (seed,dice) := dice.roll (2^50)
    let (result,income) := run stock.levels past (.ofSeed seed)
    let (after,bought) := shop.spend wish {stock with coins := stock.coins + income} shop.levels
    ⟨past.length,stock.levels,result,income,bought,after⟩ :: play shop wish run n dice after (result :: past)

theorem play_length (shop : Shop) (wish : Stock → Option Nat) (run : List Nat → List R → Lab.Dice → R × Nat) (runs : Nat) (dice : Lab.Dice)
    (stock : Stock) (past : List R) : (play shop wish run runs dice stock past).length = runs := by
  induction runs generalizing dice stock past with
  | zero => rfl
  | succ n ih => simp [play,ih]

/-- No coin gets lost: the coins at the end and all prices paid are the start plus all income. -/
theorem play_account (shop : Shop) (wish : Stock → Option Nat) (run : List Nat → List R → Lab.Dice → R × Nat) (runs : Nat) (dice : Lab.Dice)
    (stock : Stock) (past : List R) :
    let entries := play shop wish run runs dice stock past
    let last := ((entries.getLast?).map (·.after)).getD stock
    last.coins + last.spent = stock.coins + stock.spent + (entries.map (·.income)).sum := by
  induction runs generalizing dice stock past with
  | zero => simp [play]
  | succ n ih =>
    simp only [play] at ih ⊢
    generalize run stock.levels past _ = r
    have keep := shop.spend_keeps wish {stock with coins := stock.coins + r.2} shop.levels
    have next := ih (dice.roll (2^50)).2 (shop.spend wish {stock with coins := stock.coins + r.2} shop.levels).1 (r.1 :: past)
    simp only [List.getLast?_cons,List.map_cons,List.sum_cons,Option.map_some,Option.getD_some] at keep next ⊢
    generalize play shop wish run n _ _ (r.1 :: past) = rest at next ⊢
    cases e : rest.getLast? with
    | none =>
      simp only [e,Option.map_none,Option.getD_none] at next ⊢
      omega
    | some x =>
      simp only [e,Option.map_some,Option.getD_some] at next ⊢
      omega

/-! ## Checks over many careers. Give all careers the same number of runs. -/

/-- The mean of a value for each run number. The first entry belongs to the first run. -/
def curve (careers : List (List (Entry R))) (value : R → Rat) : List Rat :=
  let most := careers.foldl (fun n c => max n c.length) 0
  (List.range most).map fun k =>
    let row := careers.filterMap fun c => (c[k]?).map fun e => value e.result
    row.sum/row.length

/-- Wins and runs from the run number `first` on, for `count` runs of each career. Give both numbers to `Lab.Band.judge`. -/
def tally (careers : List (List (Entry R))) (won : R → Bool) (first count : Nat) : Nat × Nat :=
  let rows := careers.flatMap fun c => (c.drop first).take count
  (rows.countP fun e => won e.result,rows.length)

/-- The share of careers with a win in the first `n` runs. -/
def wonBy (careers : List (List (Entry R))) (won : R → Bool) (n : Nat) : Rat :=
  ((careers.countP fun c => (c.take n).any fun e => won e.result) : Rat)/careers.length

/-- The mean of each block of `size` runs. A last block with fewer runs does not count. -/
def blocks (size : Nat) (curve : List Rat) : List Rat :=
  if size = 0 then [] else (List.range (curve.length/size)).map fun k => ((curve.drop (k*size)).take size).sum/size

/-- Blocks below `goal` after which the next block is not better by at least `rise`. A player there gets no nearer to the goal. The mean of few careers jumps, so use many careers and
blocks of several runs. -/
def walls (blocks : List Rat) (goal rise : Rat) : List Nat :=
  (List.range (blocks.length-1)).filter fun k => blocks.getD k 0 < goal && blocks.getD (k+1) 0 < blocks.getD k 0 + rise

/-- Without a wall, each block below the goal is followed by a better one. -/
theorem walls_nil {blocks : List Rat} {goal rise : Rat} (h : walls blocks goal rise = []) {k : Nat} (inside : k+1 < blocks.length)
    (below : blocks.getD k 0 < goal) : blocks.getD k 0 + rise ≤ blocks.getD (k+1) 0 := by
  have := List.filter_eq_nil_iff.mp h k (List.mem_range.mpr (by omega))
  simp only [below,decide_true,Bool.true_and,decide_eq_true_eq] at this
  exact Rat.not_lt.mp this

/-- The greatest number of runs in a row after which the player bought nothing. Runs after the last possible purchase do not count. -/
def drought (shop : Shop) (career : List (Entry R)) : Nat :=
  (career.foldl (init := (0,0)) fun (best,now) e =>
    if shop.sold e.after || !e.bought.isEmpty then (best,0) else (max best (now+1),now+1)).1

/-- The number of runs after which the player owns everything, if the career is long enough. -/
def complete? (shop : Shop) (career : List (Entry R)) : Option Nat := (career.findIdx? fun e => shop.sold e.after).map (· + 1)

end Gamelib.Career
