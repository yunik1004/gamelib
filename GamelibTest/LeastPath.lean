import Gamelib.Core.LeastPath

namespace GamelibTest.LeastPath
open Gamelib LeastPath

/-- Stay at a place or go to a neighbor. An entry is the set of open places. -/
def moves (n : List Nat) (s : Nat) : List (Nat × Nat × Nat) :=
  n.filterMap fun t => let d := max s t - min s t; if d ≤ 1 then some (t,t,d) else none
/-- All ways with their costs, without a table. -/
def every (s : Nat) : List (List Nat) → List (List Nat × Nat)
  | [] => [([],0)]
  | n :: ns => (moves n s).flatMap fun (a,t,c) => (every t ns).map fun (l,d) => (a :: l,c+d)
def least (l : List Nat) : Option Nat := l.min?

#guard best? moves 0 ([] : List (List Nat)) == some ([],0)
#guard best? moves 0 [[1],[2],[1]] == some ([1,2,1],3)
#guard best? moves 0 [[2]] == none
#guard blocked moves 0 [[1],[3],[0]] == some 1
#guard blocked moves 0 [[1],[2]] == none
-- A cheap first step can lead to a dead end, so the table keeps the dearer state too.
#guard best? moves 0 [[0,1],[2]] == some ([1,2],2)

/-- Six kinds of entries in all lists of four entries. -/
def kinds : List (List Nat) := [[0],[1,2],[0,2],[2,3],[3],[0,1,2,3]]
def lists : List (List (List Nat)) := kinds.flatMap fun a => kinds.flatMap fun b => kinds.flatMap fun c => kinds.map fun d => [a,b,c,d]
#guard lists.length == 1296
#guard lists.all fun l => (best? moves 1 l).map (·.2) == least ((every 1 l).map (·.2))
#guard lists.all fun l => (blocked moves 1 l).isSome == (best? moves 1 l).isNone
#guard lists.any fun l => (best? moves 1 l).isNone
#guard lists.all fun l => (best? moves 1 l).all fun r => (every 1 l).contains r

/-- The proved law covers lists of any length. -/
theorem no_cheaper {ns : List (List Nat)} {as bs : List Nat} {c d s : Nat} (h : best? moves 1 ns = some (as,c)) (w : Way moves 1 ns bs s d) : c ≤ d := best?_least h w
end GamelibTest.LeastPath
