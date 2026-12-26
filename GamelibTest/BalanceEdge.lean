import Gamelib.Verification.Balance.Edge

namespace GamelibTest.BalanceEdge
open Gamelib Lab

def table (rows : List (List Rat)) : Ladder := ⟨["low","middle","high"],["gift","bought"],rows⟩
def fair : Ladder := table [[10,14],[15,21],[20,28]]
#guard fair.complete && fair.overtakes 1 == [] && (fair.overtakes).map (fun o => (o.weaker,o.with_,o.better,o.against)) == [("middle","bought","high","gift")]
#guard (fair.overtakes).map (·.results) == [(21,20)]
-- A tie is no overtake. A better player with the same kit can lose too.
#guard (table [[10,20],[20,30],[30,40]]).overtakes == [] && ((table [[10,20],[9,30],[30,40]]).overtakes).length == 2
/-- The kit moves the lowest player past the best one. -/
def paid : Ladder := table [[10,31],[20,62],[30,93]]
#guard (paid.overtakes 1).map (fun o => (o.weaker,o.better)) == [("low","high")] && paid.overtakes 2 == []
#guard fair.worth == [("low",some (7/5)),("middle",some (7/5)),("high",some (7/5))] && (table [[0,1],[1,1],[1,1]]).worth.head? == some ("low",none)
example {a b : Nat × String × Rat} (ha : a ∈ fair.cells) (hb : b ∈ fair.cells) (h : a.1+1 < b.1) : a.2.2 ≤ b.2.2 := Ladder.overtakes_nil (by decide +kernel) ha hb h

/-! The parts of the spread. -/
#guard (table [[1,1],[2,2],[3,3]]).split == some ⟨1,0,0⟩ && (table [[1,3],[1,3],[1,3]]).split == some ⟨0,1,0⟩
#guard (table [[1,1],[1,1],[1,1]]).split == none && (table [[1,2],[1,2]]).split == none && (⟨[],[],[]⟩ : Ladder).split == none
#guard [fair,paid,table [[3,1],[4,1],[5,9]]].all fun t => t.split.any fun s => s.skill+s.kit+s.both == 1
#guard (table [[1,-1],[0,0],[-1,1]]).split == some ⟨0,0,1⟩
#guard Ladder.of [("a",1),("b",2)] [("x",3),("y",5)] (fun p k => (p*k : Nat)) == ⟨["a","b"],["x","y"],[[3,5],[6,10]]⟩
end GamelibTest.BalanceEdge
