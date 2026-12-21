import Gamelib.Space.Hex

/-! Check axial distances against a bounded search with and without a blocked cell. -/

namespace GamelibTest.Hex

open Gamelib

private def center : Hex := ⟨0, 0⟩
private def blocked : Hex := ⟨1, 0⟩
private def target : Hex := ⟨2, 0⟩

#guard center.neighbors == [⟨1,0⟩, ⟨1,-1⟩, ⟨0,-1⟩, ⟨-1,0⟩, ⟨-1,1⟩, ⟨0,1⟩]
#guard center.distance ⟨-3, -4⟩ == 7
#guard center.distance ⟨-3, 4⟩ == 4

private def board := Hex.network (fun p => p.distance center ≤ 2 && p != blocked)

#guard board.distance center target 2 == none
#guard board.distance center target 3 == some 3
#guard board.distanceIndexed target center 3 == some 3
#guard board.distance center blocked 4 == none
#guard board.distance blocked center 4 == none
#guard board.distance blocked blocked 0 == some 0

#guard
  let cells := [center, target, ⟨-1, -1⟩, ⟨-2, 2⟩] ++ center.neighbors
  let unrestricted := Hex.network fun _ => true
  cells.all fun a => cells.all fun b =>
    unrestricted.distance a b 4 == some (a.distance b)

example (a b : Hex) : b ∈ a.neighbors ↔ a ∈ b.neighbors := by
  rw [Hex.mem_neighbors_iff, Hex.mem_neighbors_iff, Hex.distance_comm]

example (a b : Hex) (n : Nat) (walk : board.Walk a b n)
    (short : n < a.distance b) : False :=
  Nat.not_le_of_lt short (Hex.distance_le_walk walk)

end GamelibTest.Hex
