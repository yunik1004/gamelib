import Gamelib.Simulation.StrategyConvergence

namespace GamelibTest.StrategyConvergence
open Gamelib

private def p : Population := ⟨10, by decide⟩
private def reset : MetaDynamics Nat := ⟨fun _ _ => .certain 1⟩
private def rotate : MetaDynamics Nat := ⟨fun _ i => .certain ((i+1)%3)⟩
#guard Population.allocations [0] (10^15) == [[(0,10^15)]]
#guard (Population.allocations [0,1] 10000).length == 10001
#guard (Population.allocations [0,1,2] 10).length == 66
#guard !p.allSettleBy reset [] 4
#guard !p.allSettleBy reset [0,1,2] 0
#guard p.allSettleBy reset [0,1,2] 1
#guard !p.allSettleBy rotate [0,1,2] (10^10)
#guard !p.settledBy reset [(1,11)] 2
#guard p.settledBy reset [(1,10)] 0

-- The first allocation fails. Enumerating the entire roster is infeasible.
#guard !(Population.mk (10^10) (by decide)).allSettleBy reset [0,1,2,3] 0
#guard [[0],[0,1],[1,1],[0,1,2]].all fun roster =>
  [reset,rotate].all fun model =>
    [0,1,2,3].all fun budget =>
      p.allSettleBy model roster budget ==
        (Population.allocations roster p.size).all (p.settledBy model · budget)

#guard p.auditSettlement reset [] 1 0 == .invalidRoster
#guard p.auditSettlement reset [0] 1 0 == .cutoff
#guard p.auditSettlement reset [0] 1 1 == .passed
#guard p.auditSettlement reset [0,1,2] 1 65 == .cutoff
#guard p.auditSettlement reset [0,1,2] 1 66 == .passed
#guard p.auditSettlement reset [0,1,2] 1 67 == .passed
#guard p.auditSettlement rotate [0,1,2] 3 1 == .failed [(0,0),(1,0),(2,10)]
#guard (Population.mk (10^10) (by decide)).auditSettlement reset [0,1,2,3] 1 100 == .cutoff

-- Only the last opening moves. The deadline is round zero.
private def lastMoves : MetaDynamics Nat :=
  ⟨fun d _ => if d.entries.head? == some (0,0) then ⟨[(0,1),(1,99)],by decide⟩
                else if d.entries.head? == some (0,10) then .certain 1 else d⟩
#guard p.auditSettlement lastMoves [0,1] 0 10 == .cutoff
#guard p.auditSettlement lastMoves [0,1] 0 11 == .failed [(0,10),(1,0)]

-- A zero limit skips allocation even for a large roster.
#guard p.auditSettlement reset (List.replicate 100000 1) 1 0 == .cutoff
#guard p.auditSettlement reset [1,1] 0 1 == .failed [(1,0),(1,10)]
#guard p.auditSettlement reset [1,1] 1 (10^200) == .passed

private def reference (model : MetaDynamics Nat) (roster : List Nat) (cap : Nat) :
    Population.Settlement Nat :=
  if roster.isEmpty then .invalidRoster else
    let xs := Population.allocations roster p.size
    match (xs.take cap).find? (fun x => !p.settledBy model x 1) with
    | some opening => .failed opening
    | none => if xs.length ≤ cap then .passed else .cutoff

#guard [[],[0],[1,1],[0,1,2]].all fun roster =>
  [reset,rotate].all fun model =>
    [0,1,2,10,11,65,66,67,10^30].all fun cap =>
      p.auditSettlement model roster 1 cap == reference model roster cap

end GamelibTest.StrategyConvergence
