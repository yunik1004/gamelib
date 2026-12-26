import Gamelib.Simulation.CurrencyNetwork

namespace GamelibTest.CurrencyNetwork
open Gamelib

private def cycle : CurrencyNetwork Nat where
  keys := [0,1,2]
  mint k := if k == 0 then 1 else 0
  rate i j := if i == j then 1/2 else if j == (i+1)%3 then 1/4 else 0

#guard cycle.maxOutput == 3/4
#guard cycle.stable 4
#guard !cycle.stable (4-1/1000)
#guard !cycle.stable (-1)
#guard !({cycle with rate := fun _ _ => -1}).stable 100
#guard !({cycle with mint := fun _ => -1}).stable 100
#guard !({cycle with rate := fun _ _ => 1}).stable 100
#guard ({cycle with mint := fun _ => 0}).stable 0
#guard cycle.keys.map (cycle.advance (fun i => if i == 2 then 4 else 0) 1) == [2,0,2]
#guard cycle.total (cycle.advance (fun i => if i == 2 then 4 else 0) 100) == 4

-- Two currencies: `true` keeps 1/2 and converts 1/4, `false` keeps 1/4 and converts 1/2. Each extreme portfolio has a rate of 3/4.
private def town : CurrencyNetwork Bool where
  keys := [true,false]
  mint a := if a then 2 else 1
  rate _ a := if a then 1/2 else 1/4
private def coins (a b : Rat) (k : Bool) : Rat := if k then a else b
private def both (stock : Bool → Rat) : Rat × Rat := (stock true,stock false)

#guard town.stable 12
#guard !town.stable 11
#guard !town.stable (-1)
#guard both (town.step (coins 12 0)) == (8,4)
#guard both (town.step (coins 0 12)) == (8,4)
#guard both (town.advance (coins 8 4) 10) == (8,4)
#guard both (town.advance (coins 7 1) 0) == (7,1)
-- One rate above the others breaks the cap. Without new issues a cap of zero holds.
#guard !({town with rate := fun i a => if !i && a then 3/4 else town.rate i a}).stable 12
#guard !({town with rate := fun i a => if i && !a then 1 else town.rate i a}).stable 12
#guard ({town with mint := fun _ => 0}).stable 0

example (n : Nat) : town.Within 12 (town.advance (coins 1 4) n) :=
  town.advance_within (by decide +kernel) (by unfold CurrencyNetwork.Within; decide +kernel) n

-- A cap that fails the check has a portfolio that leaves it in one round.
example : ¬ ∀ stock, town.Within 11 stock → town.Within 11 (town.step stock) := fun all =>
  absurd ((town.stable_iff (by decide +kernel) (by decide +kernel)).mpr ⟨by decide +kernel,all⟩) (by decide +kernel)

-- Compare listed and unlisted queries with direct iteration.
#guard (List.range 6).all fun n =>
  let start := fun k : Nat => (k : Rat) + 1
  [0,1,2,3].all fun i => cycle.advance start n i == Nat.repeat cycle.step n start i
private def mintOnly : CurrencyNetwork Unit where
  keys := [()]
  mint _ := 1
  rate _ _ := 1
#guard mintOnly.advance (fun _ => 0) 100000 () == 100000

end GamelibTest.CurrencyNetwork
