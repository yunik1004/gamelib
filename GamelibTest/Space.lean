import Gamelib.Space.Basic
import Gamelib.Space.Space3

namespace GamelibTest.Space
open Gamelib

private def viewport : Rect := ⟨0,0,5,2⟩
private def zones : Zones Nat :=
  .indexed [0,1] { first := ⟨0,0,2,2⟩, columns := 2, gap := (1,0) } (1,1)
#guard zones.valid viewport
#guard zones.hit (2,0) == none && zones.snap (3,0) == some (4,1)
#guard !zones.valid {viewport with width := 4}
#guard !({zones with ids := [0,0]} : Zones Nat).valid viewport

-- Check zero width, edge contact and one shared pixel in both placement orders.
#guard
  let cases : List Rect := [⟨1,1,0,1⟩,⟨5,0,1,1⟩,⟨4,1,2,2⟩]
  cases.map viewport.overlaps == [false,false,true] &&
    cases.map (·.overlaps viewport) == [false,false,true]

example (a b : Rect) (h : a.overlaps b) : b.overlaps a := by
  rwa [Rect.overlaps_comm]

#guard viewport.intersection ⟨5,0,1,1⟩ == ⟨5,0,0,1⟩
#guard viewport.intersection ⟨8,5,2,2⟩ == ⟨8,5,0,0⟩
#guard viewport.intersection ⟨4,1,10^40,10^40⟩ == ⟨4,1,1,1⟩

-- Compare clipping with enumeration on small frames, including empty axes.
private def frames := (List.range (3^4)).map fun n =>
  Rect.mk (n%3) (n/3%3) (n/9%3) (n/27%3)

private def checkOverlap (a b : Rect) : Bool :=
  let common := a.points.filter b.contains
  let clipped := a.intersection b
  clipped.points == common && a.overlaps b == !common.isEmpty &&
    (common.isEmpty || common.head? == some clipped.origin)

example : (frames.all fun a => frames.all (checkOverlap a)) = true := by native_decide

private def anchor : Vec3 := ⟨-7,-11,-2⟩
#guard anchor.within anchor 0
#guard !anchor.within ⟨-7,-11,-1⟩ 0
#guard anchor.distanceSq ⟨-4,-15,-2⟩ == 25
#guard anchor.within ⟨-4,-15,-2⟩ 5 && !anchor.within ⟨-4,-15,-2⟩ 4

example (a b : Vec3) :
    ((a - b) + b).x = a.x ∧ ((a - b) + b).y = a.y ∧ ((a - b) + b).z = a.z := by
  simp

example (p : Vec3) (r : Nat) : p.distanceSq p = 0 ∧ p.within p r := by
  simp

example (a b : Vec3) : a.within b 0 ↔ a.distanceSq b = 0 := by
  simp

example (a b : Vec3) (h : a ≠ b) : a.distanceSq b ≠ 0 := by
  simpa using h

private def cube : Box3 := ⟨⟨-1,-1,-1⟩, ⟨1,1,1⟩⟩
private def other := cube.shift ⟨2,0,0⟩
#guard cube.touches other && !cube.penetrates other
#guard cube.penetrates (cube.shift ⟨1,0,0⟩)
#guard !cube.touches (cube.shift ⟨3,0,0⟩)
#guard (cube.merge other).encloses other
#guard cube.lo.within cube.hi 4 && !cube.lo.within cube.hi 3
private def joint : Attachment3 := ⟨cube.lo, ⟨7,8,9⟩⟩
#guard (joint.place cube).lo == joint.socket

end GamelibTest.Space
