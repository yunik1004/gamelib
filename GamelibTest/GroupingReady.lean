import Gamelib.Core.Grouping.Ready

namespace GamelibTest.GroupingReady
open Gamelib

private def ready (tick : Nat) : Bool := tick ≤ 4

#guard extractReady ready 0 [1,2] == ([],[1,2])
#guard extractReady ready 3 [] == ([],[])
#guard extractReady ready 3 [5,6] == ([],[5,6])
#guard extractReady ready 2 [6,4,8,4,3] == ([4,4],[6,8,3])
#guard extractReady ready 5 [6,4,8,4,3] == ([4,4,3],[6,8])
#guard extractReady (· == 99999) 1 (List.range 100000) == ([99999],List.range 99999)

-- Compare every eight-seat eligibility mask with selection by position.
#guard (List.range 256).all fun mask =>
  let rows := List.range 8
  let eligible := fun i => mask.testBit i
  (List.range 10).all fun limit =>
    let chosen := (rows.filter eligible).take limit
    extractReady eligible limit rows == (chosen, rows.filter (!chosen.contains ·))

example (xs : List Nat) (n : Nat) :
    (extractReady ready n xs).1.length + (extractReady ready n xs).2.length = xs.length := by
  simpa using (extractReady_perm ready n xs).length_eq

end GamelibTest.GroupingReady
