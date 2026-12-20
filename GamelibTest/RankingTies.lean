import Gamelib.Logic.Ranking.Ties

/-! Compute tie scores with one peer list per primary key. -/

namespace GamelibTest.RankingTies
open Gamelib

-- A cycle has no pairwise winner. Count the wins in the whole group.
private def defeats := [(1,2),(2,3),(3,1),(4,1),(2,4),(3,4)]
private def primary (i : Nat) := if i == 4 then 0 else 1
private def wins (group : List Nat) (i : Nat) : Int :=
  -((group.countP fun j => defeats.contains (i,j)) : Int)

#guard tieKeys primary wins [2,4,3,1] == [(2,1,-1),(4,0,0),(3,1,-1),(1,1,-1)]
#guard rankByTies primary wins [2,4,3,1] == [4,2,3,1]
#guard rankByTies primary wins [] == []
#guard rankByTies primary wins [1] == [1]
#guard rankByTies primary (fun group i => [wins group i, i]) [2,4,3,1] == [4,1,2,3]
#guard rankByTies primary wins [1,2,2,3] == [1,2,2,3]
#guard rankByTies (fun _ => 0) wins [1,2,3,4] == [2,3,1,4]
#guard tieKeys primary (fun group _ => group) [2,4,2,1] ==
  [(2,1,[2,2,1]),(4,0,[4]),(2,1,[2,2,1]),(1,1,[2,2,1])]

-- Equal hash codes must not combine unrelated groups.
private structure Bucket where
  id : Nat
  deriving DecidableEq

private instance : Hashable Bucket := ⟨fun _ => 0⟩
#guard tieKeys (Bucket.mk ∘ primary) wins [2,4,3,1] ==
  [(2,⟨1⟩,-1),(4,⟨0⟩,0),(3,⟨1⟩,-1),(1,⟨1⟩,-1)]

end GamelibTest.RankingTies
