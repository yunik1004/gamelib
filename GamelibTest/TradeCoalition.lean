import Gamelib.AI.Belief
import Gamelib.Simulation.StrategyPopulation
import Gamelib.Verification.Orbit.Shortage

/-! Two escorts protect a convoy. The carriers alternate routes each week.
Check the first week when the coalition cannot pay the route fees. -/

namespace GamelibTest.TradeCoalition
open Gamelib

-- Each scout identifies one pair of possible gates. Raiders can attack
-- the gate or its east neighbor. An escort can cover only one gate.
private def plans := [(0,1),(1,2),(2,3)]
private def attacks (gate : Nat) (_ : Nat × Nat) := [gate,gate+1]
private def covered (_ : Nat) (pair : Nat × Nat) (gate : Nat) :=
  gate == pair.1 || gate == pair.2
private def scouts : Belief Nat := ⟨[0,1]⟩
private def dispatch (report : Belief Nat) :=
  (scouts.shareIndexed report).secure? attacks covered plans

#guard dispatch ⟨[1,2]⟩ == some (1,2)
#guard dispatch ⟨[0,1]⟩ == none
#guard dispatch ⟨[2,3]⟩ == none

private def convoy : Population := ⟨10,by decide⟩
private def switchRoute (a b : Nat) : MetaDynamics Nat :=
  ⟨fun _ gate => .certain (if gate == a then b else a)⟩

-- Charge one coin at gate 1 and two coins at gate 2. Settle the weekly
-- subsidy and all fees together. A zero closing balance is valid.
private def income (subsidy : Int) (routes : List (Nat × Nat)) : Int :=
  subsidy - Int.ofNat ((routes.map fun (gate,count) => gate * count).sum)

private def ledger (report : Belief Nat) (subsidy : Int) (limit : Nat) := do
  let (a,b) ← dispatch report
  let table := convoy.forecastCounts (switchRoute a b) [(a,7),(b,3)] limit
  return table.totals (income subsidy)

private def periods := 10^20
#guard (ledger ⟨[0,1]⟩ 14 2).isNone
#guard ((ledger ⟨[1,2]⟩ 14 1).map (·.firstShortage 0)) == some .cutoff
#guard ((ledger ⟨[1,2]⟩ 15 2).map (·.firstShortage 0)) == some .safe
#guard (ledger ⟨[1,2]⟩ 14 2).any fun totals =>
  totals.get? (2*periods) == some (-2 * Int.ofNat periods) &&
  totals.get? (2*periods+1) == some (1 - 2 * Int.ofNat periods) &&
  totals.firstShortage (2*periods) == .atTick (2*periods+2)

end GamelibTest.TradeCoalition
