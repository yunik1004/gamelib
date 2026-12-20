import Gamelib.Time.Wave

/-! Check a delayed group, a skipped group and two simultaneous groups. -/

namespace GamelibTest.Wave
open Gamelib

private def plan : List (Wave.Group Nat) :=
  [⟨2,3,4,id⟩,⟨80,0,4,id⟩,⟨5,2,0,(10+·)⟩,⟨0,1,9,(20+·)⟩]
#guard Wave.count plan == 6
#guard Wave.schedule 100 plan ==
  [⟨102,0⟩,⟨106,1⟩,⟨110,2⟩,⟨115,10⟩,⟨115,11⟩,⟨115,20⟩]
#guard Wave.event? 100 plan 6 == none
#guard (List.range 7).all fun i => Wave.event? 100 plan i == (Wave.schedule 100 plan)[i]?
#guard Wave.event? 0 [⟨1,10^20,2,id⟩,⟨0,1,0,id⟩] (10^20) == some ⟨2*10^20-1,0⟩
#guard Wave.schedule 10 (List.replicate 100000 (Wave.Group.mk 2 0 1 (id : Nat → Nat))) == []

end GamelibTest.Wave
