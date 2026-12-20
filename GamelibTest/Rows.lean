import Gamelib.Space.Rows

/-! Check simultaneous clears, gaps, sparse coordinates and invalid positions. -/

namespace GamelibTest.Rows
open Gamelib.Rows

private def cells : List (Cell Char) :=
  [⟨0,6,'a'⟩,⟨1,4,'b'⟩,⟨1,0,'c'⟩,⟨0,1,'d'⟩,⟨0,4,'e'⟩,⟨1,3,'f'⟩,⟨1,1,'g'⟩]

#guard clear? 2 7 cells == some ⟨[1,4],[⟨0,4,'a'⟩,⟨1,0,'c'⟩,⟨1,2,'f'⟩]⟩
#guard clear? 3 7 cells == some ⟨[],cells⟩
#guard clear? 2 6 cells == none
#guard clear? 1 7 cells == none
#guard clear? 2 7 (⟨0,6,'z'⟩::cells) == none
#guard clear? 0 7 ([] : List (Cell Unit)) == none
#guard clear? 1 0 ([] : List (Cell Unit)) == none
#guard clear? 1 1 ([] : List (Cell Unit)) == some ⟨[],[]⟩
#guard clear? 1 2 [⟨0,1,()⟩,⟨0,0,()⟩] == some ⟨[0,1],[]⟩
#guard clear? 2 (10^20+1) [⟨0,10^20,1⟩,⟨1,0,2⟩,⟨0,0,3⟩] == some ⟨[0],[⟨0,10^20-1,1⟩]⟩

-- Compare all 512 boards with a direct scan of the three rows.
private def check (mask : Nat) : Bool :=
  let occupied := (List.range 9).filter (mask.testBit ·)
  let board := occupied.map fun i => Cell.mk (i%3) (i/3) i
  let rows := (List.range 3).filter fun y =>
    (List.range 3).all fun x => occupied.contains (3*y+x)
  let keep := board.filter fun c => !rows.contains c.y
  let moved := keep.map fun c => { c with y := c.y - rows.countP (· < c.y) }
  clear? 3 3 board == some ⟨rows,moved⟩

#guard (List.range 512).all check

end GamelibTest.Rows
