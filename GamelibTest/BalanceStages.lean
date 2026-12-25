import Gamelib.Verification.Balance.Stages

/-! Stages that end runs, lengths and choices for one plan or for all plans. -/
namespace GamelibTest.BalanceStages
open Gamelib Lab

/-! Four runs: one win, one end at the first stage and two at the last one. -/
def ends : List (Option Nat) := [none,some 0,some 2,some 2]
#guard hazard 3 ends == [(4,1),(3,0),(3,2)]
#guard hazard 0 ends == [] && hazard 2 [] == [(0,0),(0,0)]
#guard spikes (hazard 3 ends) (1/2) 1 == [2]
-- A share equal to the limit is no spike.
#guard spikes (hazard 3 ends) (2/3) 1 == [] && spikes (hazard 3 ends) (1/4) 1 == [2]
-- Too few arrivals give no answer, and `rarely` shows it.
#guard spikes (hazard 3 ends) (1/2) 4 == [] && rarely (hazard 3 ends) 4 == [1,2] && rarely (hazard 3 ends) 3 == []

#guard within 2 4 [1,2,4,5] == 1/2 && within 2 4 [] == 0
#guard quantile 50 [] == none && quantile 0 [5,1,3] == some 1 && quantile 50 [5,1,3] == some 3 && quantile 100 [5,1,3] == some 5

/-! The first item helps both plans, the second one plan and the third none. -/
def worth (a b : Nat) : Rat := ([[5,4],[0,9],[1,-3]].getD a []).getD b 0
#guard idle [0,1,2] [0,1] worth 2 == [2] && idle [0,1,2] [0,1] worth 1 == [] && idle [2] [0] worth 1 == []
#guard staples [0,1,2] [0,1] worth 2 == [0] && staples [0,1,2] [0,1] worth 1 == [] && staples [0,1,2] [] worth 1 == []
end GamelibTest.BalanceStages
