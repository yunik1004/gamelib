import Gamelib.Verification.Assignment.Impact

namespace AssignmentImpactTest
open Gamelib

private def pin (p : Nat × Nat) := Assignment.Restriction.pin id p.1 p.2
private def pinned := Assignment.requestCost (fun _ _ => true) pin [] [] (.additive id) [[1,2],[1,3]]

#guard pinned [] == some (.priced 2 [1,1] 2 [])
#guard pinned [(0,2),(1,3),(0,2)] == some (.priced 2 [2,3] 5 [(1,3),(0,2)])
#guard pinned [(0,1),(0,2)] == some (.conflict [(0,1),(0,2)])
#guard pinned [(2,1)] == none

-- A conflict check must stop at the first feasible solution even if the
-- original objective is positive on every assignment in that branch.
#guard Assignment.requestCost (fun _ _ => true) pin [] [] (.ofScore fun xs => xs.count 1)
    (List.replicate 40 [0,1]) [(0,1),(0,0)] == some (.conflict [(0,1),(0,0)])

-- Both pins together force the suffix. Dropping either leaves 2^38 choices
-- with a positive score below the original total.
private def cheaperSuffix (a b : Nat) := !(a == 1 && b == 2 || a == 3 && b == 4)
#guard Assignment.requestCost cheaperSuffix pin [] []
    (.ofScore fun xs => xs.count 1 + xs.count 3)
    ([[0,1],[0,3]] ++ List.replicate 38 [0,2,4]) [(0,1),(1,3)] ==
  some (.priced 0 ([1,3] ++ List.replicate 38 0) 2 [(0,1),(1,3)])

end AssignmentImpactTest
