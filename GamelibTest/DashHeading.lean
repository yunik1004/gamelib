import Gamelib.Space.Passage.Heading

namespace GamelibTest.DashHeading
open Gamelib

private def room : FloorPlan := ⟨⟨0,0,7,7⟩,[]⟩
private def across := room.dashHeading (1,1) (3,3)
#guard (Analog.Heading.compass.map (fun h => across h 5 false)) ==
  [some ((6,3),3),some ((3,0),3),some ((0,3),3),some ((3,6),3),
   some ((6,0),3),some ((0,0),3),some ((0,6),3),some ((6,6),3)]

private def blocked (x y : Nat) : FloorPlan := {room with walls := [⟨x,y,1,1⟩]}
#guard Analog.Heading.compass.all fun h =>
  across h 0 true == some ((3,3),0) &&
  ((blocked 3 3).dashHeading (1,1) (3,3) h 0 false).isNone &&
  (room.dashHeading (0,1) (0,0) h 2 true).isNone

-- Both axial neighbors matter. A blocked landing always stops the actor.
#guard [(4,3),(3,2)].all fun (x,y) =>
  let dash := (blocked x y).dashHeading (1,1) (3,3) .northEast 2
  dash false == some ((3,3),0) && dash true == some ((5,1),2)
#guard [true,false].all fun cut =>
  (blocked 5 1).dashHeading (1,1) (3,3) .northEast 3 cut == some ((4,2),1)
#guard (blocked 4 1).dashHeading (2,1) (2,2) .northEast 2 true == some ((2,2),0)
#guard (blocked 4 2).dashHeading (2,1) (2,2) .northEast 2 false == some ((2,2),0)
#guard (blocked 4 2).dashHeading (2,1) (2,2) .northEast 2 true == some ((4,0),2)
#guard room.dashHeading (1,1) (0,0) .northWest (10^40) true == some ((0,0),0)

private def field : FloorPlan := ⟨⟨10,20,100001,100001⟩,[]⟩
#guard field.dashHeading (1,1) (10,20) .northWest 1 true == some ((10,20),0)
#guard field.dashHeading (1,1) (10,20) .southEast 100001 false == some ((100010,100020),100000)

end GamelibTest.DashHeading
