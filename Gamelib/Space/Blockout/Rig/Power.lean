import Gamelib.Core.Decimal
import Gamelib.Space.Blockout.Rig.Act

/-! Measure what a body can do in an empty room: the highest ledge, the widest gap and the heaviest thing that it pushes, lifts or tips. The answers
come from the acts of this library. Another way to move can do more, so they are no upper limits. Leave a margin on both sides. -/

namespace Gamelib.Blockout.Rig

/-- A room for the tests. Use the gravity, the tick and the short steps of your level. -/
structure Room where
  puppet : Puppet := {}
  gravity : Float := 10
  tick : Float := 0.02
  parts : Nat := 5
  deriving Repr, BEq, Inhabited

namespace Room

private def rig (m : Room) (solids : List Solid) (start : Vec := {}) (floor : Float := -5) : Rig :=
  {level := {solids := solids.toArray, gravity := m.gravity, tick := m.tick, floor}, start, puppet := m.puppet, parts := m.parts}

/-- A floor and a wall with a ledge at this height, with the acts that climb it. -/
def ledge (m : Room) (height : Float) (jump : Bool := true) : Rig × List Act :=
  (m.rig [.box "floor" ⟨0,0,-0.5⟩ ⟨20,20,1⟩,.box "wall" ⟨3,0,height/2⟩ ⟨4,6,height⟩] ⟨-0.6,0,0⟩,mount {at_ := ⟨1,0,height⟩} ⟨1,0,0⟩ jump)

/-- Two platforms with a gap between them. The player runs and jumps. With `hold` the hands take the far edge and the player pulls up. -/
def gap (m : Room) (width : Float) (hold : Bool := false) : Rig × List Act :=
  let u : Vec := ⟨1,0,0⟩
  let run (hands : Grip) (ends : Until) : Act := {name := "run and jump",toward := some {at_ := ⟨width+1.5,0,0⟩},face := some u,hands,edge := some ({at_ := {}},0.25),ends,limit := 4}
  let rim (y : Float) : Option Spot := some {at_ := ⟨width+0.06,y,0.06⟩}
  (m.rig [.box "near" ⟨-3,0,-1⟩ ⟨6,4,2⟩,.box "far" ⟨width+3,0,-1⟩ ⟨6,4,2⟩] ⟨-2.5,0,0⟩ (-3),
    if hold then run (.take (rim 0.2) (rim (-0.2))) (.held 2) :: (mount {at_ := ⟨width,0,0⟩} u).drop 3
    else [run .free (.passed ⟨width+0.2,0,0⟩ u),{name := "stand",toward := some {at_ := ⟨width+1,0,0⟩},ends := .above 0,limit := 2}])

/-- A crate of this mass and size that the body pushes over two meters of floor. -/
def crate (m : Room) (mass : Float) (size : Float := 0.8) (grip : Float := 1) : Rig × List Act :=
  (m.rig [.box "floor" ⟨0,0,-0.5⟩ ⟨20,20,1⟩,{Solid.box "crate" ⟨1,0,size/2⟩ ⟨size,size,size⟩ with drive := .free mass 1e9,grip}],
    [{name := "push",toward := some {at_ := ⟨9,0,0⟩},ends := .passed ⟨3-size/2-0.4,0,0⟩ ⟨1,0,0⟩,limit := 6}])

/-- A block of this mass that the body lifts with both hands and holds for a second. Its center must rise by half a meter and stay 0.4 meters up. -/
def load (m : Room) (mass : Float) (hands : Nat := 2) : Rig × List Act :=
  let side (y : Float) : Option Spot := some {at_ := ⟨0.85,y,0.55⟩, on := some "load"}
  let up : Grip := .keep ⟨0.6,0,0.25⟩
  (m.rig [.box "floor" ⟨0,0,-0.5⟩ ⟨20,20,1⟩,{Solid.box "load" ⟨1,0,0.35⟩ ⟨0.3,0.5,0.7⟩ with drive := .free mass 1e9}],
    [{name := "take",toward := some {at_ := ⟨0.5,0,0⟩},face := some ⟨1,0,0⟩,
      hands := .take (if hands < 2 then none else side 0.2) (side (if hands < 2 then 0 else -0.2)),ends := .held hands,limit := 3},
     {name := "lift",face := some ⟨1,0,0⟩,hands := up,ends := .moved "load" ⟨⟨1,0,1.85⟩,⟨4,4,2⟩⟩,limit := 3},
     {name := "hold",face := some ⟨1,0,0⟩,hands := up,ends := .after 1},
     {name := "still up",face := some ⟨1,0,0⟩,hands := up,ends := .moved "load" ⟨⟨1,0,1.75⟩,⟨4,4,2⟩⟩,limit := 0.1}])

/-- A tall block that the body tips over. The hands push near its top. -/
def tower (m : Room) (mass : Float) (width height : Float) : Rig × List Act :=
  (m.rig [.box "floor" ⟨0,0,-0.5⟩ ⟨20,20,1⟩,{Solid.box "tower" ⟨1,0,height/2⟩ ⟨width,width,height⟩ with drive := .free mass 1e9}] ⟨-0.5,0,0⟩,
    [{name := "push",toward := some {at_ := ⟨4,0,0⟩},face := some ⟨1,0,0⟩,hands := .take (some {at_ := ⟨3,0.2,1.5⟩}) (some {at_ := ⟨3,-0.2,1.5⟩})
      ends := .moved "tower" ⟨⟨5,0,0⟩,⟨10,10,1.5*width⟩⟩,limit := 5}])

end Room

/-- The last entry of an increasing list that the body masters without noise, before the first failure. Use `Rig.tally` for clumsy players. -/
def most (l : List Float) (test : Float → Rig × List Act) : Option Float :=
  (l.takeWhile fun x => let (r,acts) := test x; (r.play r.ground acts).done).getLast?

end Gamelib.Blockout.Rig
