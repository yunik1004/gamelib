import Gamelib.Simulation.RoundTable

namespace GamelibTest.RoundTable
open Gamelib

private def update (xs : List (Nat × Nat)) (k : Nat) :=
  xs.foldl (fun a row => 2*a + row.2) k

private def compute := RoundTable.advance [1,0,1] update id

#guard (compute 0).runMany [0,1,2] == [0,1,2]
#guard (compute 1).runMany [0,1,2] == [5,13,21]
#guard (compute 2).runMany [2,0,1,2] == [91,75,83,91]
#guard (RoundTable.advance [] update id 100).run 3 == 3

end GamelibTest.RoundTable
