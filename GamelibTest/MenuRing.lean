import Gamelib.Interaction.Menu.Screen
import Gamelib.Interaction.Menu.Ring

/-! Test a ring of buttons in the open, at a border, beside a plate and without any place. -/

namespace GamelibTest.MenuRing
open Gamelib Menu

private def four : Ring := {count := 4, side := 100, gap := 10}
#guard four.radius? == some 110 && four.corners 110 == [⟨-50,-160⟩,⟨60,-50⟩,⟨-50,60⟩,⟨-160,-50⟩]
#guard ({four with count := 0} : Ring).radius? == some 0 && ({four with count := 1} : Ring).radius? == some 0 && ({four with count := 2} : Ring).radius? == some 55
-- A hole pushes a single button away. Many buttons need a greater ring.
#guard ({four with count := 1, hole := 60} : Ring).radius? == some 90 && [3,5,6,8,12].all fun n => let r := {four with count := n}; (r.radius?).any fun k => r.fits (r.corners k) && !r.fits (r.corners (k-1))
#guard ({four with count := 40} : Ring).radius? (most := 200) == none
private def room : Rat × Rat × Rat × Rat := (0,0,1000,800)
#guard four.place ⟨500,400⟩ room == some (⟨0,0⟩,[⟨450,240⟩,⟨560,350⟩,⟨450,460⟩,⟨340,350⟩])
-- At the corner the ring moves in by exactly the missing part.
#guard (four.place ⟨20,30⟩ room).map (·.1) == some ⟨140,130⟩ && (four.place ⟨155,400⟩ room).map (·.1) == some ⟨10,0⟩
-- A plate above pushes the ring down. The border of a plate is no overlap only if there is a gap.
#guard let plate := Shape.box 0 0 1000 250; (four.place ⟨500,400⟩ room [plate]).map (·.1) == some ⟨0,20⟩
#guard four.place ⟨500,400⟩ (0,0,300,800) == none && four.place ⟨20,30⟩ room (far := 50) == none && four.place ⟨500,400⟩ room [.box 0 0 1000 800] == none
end GamelibTest.MenuRing
