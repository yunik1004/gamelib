import Gamelib.Core.Foundation.Types
import Gamelib.Physics.Frame

/-! Build rectangular boards and generate translated, rotated item footprints. -/
namespace Gamelib.Cover

/-- A rectangular board or item with its first cell at the origin.
List each row from left to right, starting at row zero. A zero dimension
gives no cells. The list uses space proportional to the area. -/
def rectangle (width height : Nat) : List Motion.Point :=
  if width == 0 then [] else
  (List.range height).flatMap fun (y : Nat) =>
    (List.range width).map fun (x : Nat) => (x,y)

theorem mem_rectangle_iff (width height : Nat) (p : Motion.Point) :
    p ∈ rectangle width height ↔
      0 ≤ p.1 ∧ p.1 < width ∧ 0 ≤ p.2 ∧ p.2 < height := by
  obtain ⟨x,y⟩ := p
  unfold rectangle
  split
  · simp_all
    omega
  simp [List.mem_flatMap]
  constructor
  · rintro ⟨j,hj,i,hi,rfl,rfl⟩
    omega
  · intro h
    exact ⟨y.toNat,by omega,x.toNat,by omega,by omega,by omega⟩

theorem length_rectangle (width height : Nat) :
    (rectangle width height).length = width * height := by
  unfold rectangle
  split
  · simp_all
  induction height with
  | zero => simp
  | succ h ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,ih]
    simp [Nat.mul_succ]

theorem nodup_rectangle (width height : Nat) : (rectangle width height).Nodup := by
  unfold rectangle
  split
  · simp
  rw [List.Nodup,List.pairwise_flatMap]
  constructor
  · intro y _
    rw [List.pairwise_map]
    exact List.Pairwise.imp (by simp; intros; omega) List.nodup_range
  · apply List.Pairwise.imp _ List.nodup_range
    intro y z ne a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    simp
    omega

open Motion in
/-- Translate a shape at each supplied pivot after a quarter-turn rotation. -/
def placements (board pivots : List Point) (turns : List Rotation) (shape : List Point) :=
  let before := fun (a b : Point) => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)
  let candidates := pivots.flatMap fun p => turns.map fun r =>
    (shape.map (Frame.world ⟨p,r⟩)).mergeSort before
  (candidates.filter fun cells =>
    !cells.isEmpty && cells.Nodup && cells.all board.contains).eraseDups

end Gamelib.Cover
