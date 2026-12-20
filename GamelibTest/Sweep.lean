import Gamelib.Physics.Sweep

namespace GamelibTest.Sweep
open Gamelib.Motion
private def square : Box := ⟨1,1⟩
#guard square.sweepClosed square (-3,2) (1,0) 0 1 == some (1,1)
#guard square.sweepClosed square (-3,-2) (2,0) 0 1 == some (1/2,1)
#guard square.sweepClosed square (-2,0) (-1,0) 0 1 == some (0,0)
#guard square.sweepClosed square (-3,1) (2,2) 0 1 == some (1/2,1/2)
#guard square.sweepClosed square (2,2) (0,0) 3 3 == some (3,3)
#guard square.sweepClosed square (0,3) (0,0) 0 1 == none
#guard square.sweepClosed square (0,0) (1,1) 1 0 == none
#guard square.sweepClosed ⟨0,1⟩ (0,0) (0,0) 0 1 == none
#guard square.sweepEntry square (-5,0) (10,0) 0 1 == some (3/10,.x)
#guard square.sweepEntry square (0,5) (0,-10) 0 1 == some (3/10,.y)
#guard square.sweepEntry square (5,-5) (-10,10) 0 1 == some (3/10,.corner)
#guard square.sweepEntry square (5,-5) (-10,10) (2/5) 1 == some (2/5,.inside)
#guard square.sweepEntry square (-2,0) (1,0) 0 1 == some (0,.x)
#guard square.sweepEntry square (-2,0) (-1,0) 0 1 == none
#guard square.sweepEntry square (0,2) (1,0) 0 1 == none
#guard square.sweepEntry square (3,0) (-1,0) 0 1 == none
#guard square.sweepEntry ⟨0,1⟩ (0,0) (0,0) 0 1 == none
#guard EntryAxis.corner.reflect (3,-4) == (-3,4)
#guard EntryAxis.inside.reflect (3,-4) == (3,-4)
private def body (x y : Int) : Body := ⟨⟨1,1⟩,(x,y)⟩
private def atZero := body 0 0
#guard atZero.sweep (10,0) (body 5 0) (0,0) == some (3/10,7/10)
#guard atZero.sweep (5,0) (body 5 0) (-5,0) == some (3/10,7/10)
#guard atZero.sweep (-10,0) (body (-5) 0) (0,0) == some (3/10,7/10)
#guard (atZero.sweep (10,0) (body 5 2) (0,0)).isNone
#guard (atZero.sweep (3,0) (body 5 0) (0,0)).isNone
#guard atZero.sweep (3,4) atZero (3,4) == some (0,1)
private def walls := [(0,body 5 0),(1,body (-4) 0),(2,body 0 3)]
private def index := SpatialIndex.build 2 walls
#guard (index.region (body 5 0) [] 0).isNone
#guard index.blocked atZero (10,0)
#guard (index.region atZero [(1,0),(-1,0),(10,0)] 3).any fun r =>
  r.complete && r.paths.size == 6 && (r.route (3,0)).map List.length == some 3

#guard [0,1,2,6].all fun size =>
  let grid := SpatialIndex.build (size+1) walls (by omega)
  (List.range 15).all fun i => (List.range 11).all fun j =>
    let q := body (Int.ofNat i - 7) (Int.ofNat j - 5)
    (grid.query q).mergeSort == (walls.filterMap fun (id,w) =>
      if overlaps w.box w.center q.box q.center then some id else none)

private def left : List (MovingPart Nat) :=
  [⟨1,atZero,(10,0)⟩,⟨2,body 0 4,(5,0)⟩]
private def right : List (MovingPart String) :=
  [⟨"A",body 5 4,(-5,0)⟩,⟨"B",body 5 0,(0,0)⟩,⟨"C",body 9 0,(0,0)⟩]

#guard MovingPart.contacts left right ==
  [(1,"B",3/10,7/10),(1,"C",7/10,1),(2,"A",3/10,7/10)]
#guard MovingPart.earliest left right == [(1,"B",3/10,7/10),(2,"A",3/10,7/10)]
#guard MovingPart.earliest right left == [("A",2,3/10,7/10),("B",1,3/10,7/10)]
#guard (MovingPart.earliest left [⟨0,body 5 2,(0,0)⟩]).isEmpty
#guard (MovingPart.earliest left [⟨0,body 12 0,(0,0)⟩]).isEmpty
#guard MovingPart.earliest left [⟨0,atZero,(10,0)⟩] == [(1,0,0,1)]

end GamelibTest.Sweep
