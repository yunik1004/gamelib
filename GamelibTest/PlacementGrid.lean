import Gamelib.Space.Placement

namespace GamelibTest.PlacementGrid
open Gamelib Gamelib.Placement

/-! A small workshop with pipes, and a bedroom with other rules on the same tool. -/

inductive Part where | pump | tank | pipe | bend deriving Repr, DecidableEq
/-- A pump of two by one cells, a tank of two by two, a straight pipe and a bend. Water goes from an output into an input. -/
def pipes : Rules Part Unit where
  form
    | .pump => {cells := box 2 1,ports := [{name := (),cell := (1,0),side := 0}]}
    | .tank => {cells := box 2 2,ports := [{name := (),cell := (0,0),side := 2,gives := false}]}
    | .pipe => {cells := [(0,0)],ports := [{name := (),side := 0},{name := (),side := 2,gives := false}]}
    | .bend => {cells := [(0,0)],ports := [{name := (),side := 1},{name := (),side := 2,gives := false}]}
  inside := (box 8 6).contains
  stands k c := k != .pump || c.2 == 0
  open_ _ := false
def line : List (Piece Part) := [⟨.pump,(0,0),0⟩,⟨.pipe,(2,0),0⟩,⟨.tank,(3,0),0⟩]
#guard pipes.faults line == []
-- A bend and a turned pipe lead down into a tank that is turned by one quarter.
#guard pipes.faults [⟨.pump,(0,0),0⟩,⟨.bend,(2,0),0⟩,⟨.pipe,(2,1),1⟩,⟨.tank,(2,2),1⟩] == []
#guard pipes.faults [⟨.pump,(0,0),0⟩,⟨.pipe,(1,0),0⟩,⟨.tank,(3,0),0⟩] == [.overlap 0 1 (1,0),.loose 0 (1,0) 0,.loose 1 (1,0) 0,.loose 1 (1,0) 2,.loose 2 (3,0) 2]
-- Two outputs that face each other do not join.
#guard pipes.faults [⟨.pump,(0,0),0⟩,⟨.pump,(3,0),2⟩] == [.loose 0 (1,0) 0,.loose 1 (2,0) 2]
#guard pipes.faults [⟨.pump,(0,1),0⟩] == [.ground 0 (0,1),.ground 0 (1,1),.loose 0 (1,1) 0]
#guard pipes.faults [⟨.pipe,(8,0),0⟩] == [.outside 0 (8,0),.loose 0 (8,0) 0,.loose 0 (8,0) 2]

inductive Thing where | bed | rug | lamp | desk deriving Repr, DecidableEq
def room : Rules Thing Unit where
  form
    | .bed => {cells := box 2 3,clear := [(2,1)]}
    | .rug => {cells := box 3 2,layer := 1,solid := false}
    | .lamp => {cells := [(0,0)]}
    | .desk => {cells := box 2 1,clear := [(0,1)]}
  inside := (box 6 5).contains
def door : Cell := (5,4)
def good : List (Piece Thing) := [⟨.bed,(0,0),0⟩,⟨.rug,(1,1),0⟩,⟨.desk,(4,0),0⟩,⟨.lamp,(3,0),0⟩]
#guard room.faults good == [] && room.unreached good door == []
-- Lamps in a row close the bed and the first lamp off, but nothing overlaps.
def closed : List (Piece Thing) := good ++ [⟨.lamp,(3,1),0⟩,⟨.lamp,(3,2),0⟩,⟨.lamp,(3,3),0⟩,⟨.lamp,(3,4),0⟩]
#guard room.faults closed == [] && room.unreached closed door == [0,3]
#guard room.faults [⟨.bed,(0,0),0⟩,⟨.lamp,(2,1),0⟩] == [.blocked 0 (some 1) (2,1)]
#guard room.faults [⟨.bed,(4,0),0⟩] == [.blocked 0 none (6,1)]
#guard room.cutOff closed door [(2,1),(4,4)] == [(2,1)]
#guard uncovered (box 6 5) [(1,2),(4,2)] 1 == [(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(0,4),(1,4),(2,4),(3,4),(4,4),(5,4)]
#guard uncovered [(1,1)] [(0,0)] 1 == [] && uncovered [(1,1)] [(0,0)] 1 steps == [(1,1)] && unlinked [(0,0),(3,0),(9,0)] 3 == [(9,0)] && unlinked [] 3 == []

#guard (room.arrange? [.bed,.desk,.lamp,.lamp] (box 6 5) (ok := fun l => (room.unreached l door).isEmpty)).any fun l => l.length == 4 && count l .lamp == 2
-- Six beds need more cells than the room has.
#guard (room.arrange? (List.replicate 6 .bed) (box 6 5) (tries := 3000)).isNone
#guard (room.arrange? [.desk] [(5,0),(0,0)] good).isNone && (room.arrange? [.desk] [(5,0),(0,3)] good).isSome

#guard trail [(0,0),(2,0),(2,2)] 0 == [((0,0),0),((1,0),0),((2,0),1),((2,1),1),((2,2),0)] && trail [(1,1)] 3 == [((1,1),3)] && trail [] 0 == []
#guard (List.range 8).all fun t => turned (turned (2,1) t) (8-t) == (2,1) && ahead (turned (1,0) t) (t+2) == (0,0)
-- A way around a wall, a closed target and a search that ends too early.
def wall (c : Cell) : Bool := (box 5 5).contains c && !(c.1 == 2 && c.2 < 4)
#guard (route? wall (0,0) (4,0) 1).any fun l => l.length == 13 && l.getLast? == some ((4,0),1) && l.head?.any (·.1 == (0,0))
#guard route? wall (0,0) (9,9) == none && route? wall (0,0) (2,0) == none && route? wall (0,0) (4,0) 1 5 == none && route? wall (0,0) (0,0) 3 == some [((0,0),3)]
end GamelibTest.PlacementGrid
