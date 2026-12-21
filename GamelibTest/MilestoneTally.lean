import Gamelib.Simulation.Milestone.Tally

namespace GamelibTest.MilestoneTally
open Gamelib.Milestone

#guard tally? 0 ([] : List (Nat × Bool)) == some ⟨0,0⟩
#guard tally? 0 [(0,true)] == none
#guard tally? 2 [(0,true),(0,true)] == none
#guard tally? 2 [(0,true),(0,false)] == none
#guard tally? 3 [(0,true),(1,false)] == some ⟨1,1⟩
#guard tally? 3 [(1,false),(0,true)] == some ⟨1,1⟩
#guard tallyFor? ([] : List Nat) [] == some ⟨0,0⟩
#guard tallyFor? [4,1,5] [(1,false),(4,true)] == some ⟨1,1⟩
#guard tallyFor? [4,1,5] [(1,false),(2,true)] == none
#guard tallyFor? [4,1,4] [] == none
#guard tallyFor? [4,1,5] [(4,true),(4,true)] == none
#guard tallyFor? [4,1,5] [(4,true),(4,false)] == none
#guard (Tally.mk 0 0).meets? 0 == some true
#guard (Tally.mk 0 0).meets? 1 == some false
#guard (Tally.mk 24 30).meets? 54 == none
#guard (Tally.mk 23 30).meets? 54 == some false
#guard (Tally.mk 24 30).meets? 24 == some true

private def brute (t : Tally) (target : Nat) : Option Bool :=
  let outcomes := (List.range (t.unresolved+1)).map fun n => decide (t.confirmed+n ≥ target)
  match outcomes.eraseDups with
  | [b] => some b
  | _ => none

#guard (List.range 9).all fun n =>
  (List.range 9).all fun m =>
    (List.range 18).all fun goal =>
      (Tally.mk n m).meets? goal == brute ⟨n,m⟩ goal

end GamelibTest.MilestoneTally
