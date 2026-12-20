import Gamelib.Verification.Reachability.Explore
import Gamelib.Physics.Frame
import Gamelib.Physics.Sweep.Basic
import Std.Data.HashMap

namespace Gamelib.Motion

structure SpatialIndex (I : Type) where
  size : Nat
  positive : size > 0
  buckets : Std.HashMap Point (List (I × Body))

private def axisCells (size : Nat) (center : Int) (half : Nat) :=
  let lo := (center - half) / size
  let hi := (center + half - 1) / size
  (List.range (hi-lo+1).toNat).map fun (i : Nat) => lo+i

private def cells (size : Nat) (b : Body) :=
  if !b.box.hasArea then [] else
    (axisCells size b.center.1 b.box.halfX).flatMap fun x =>
      (axisCells size b.center.2 b.box.halfY).map fun y => (x,y)

namespace SpatialIndex
variable {I : Type}

def build (size : Nat) (objects : List (I × Body)) (positive : size > 0 := by decide) :
    SpatialIndex I := Id.run do
  let mut buckets : Std.HashMap Point (List (I × Body)) := ∅
  for obj in objects do
    for cell in cells size obj.2 do
      buckets := buckets.insert cell (obj :: buckets.getD cell [])
  return ⟨size,positive,buckets⟩

def query [DecidableEq I] (index : SpatialIndex I) (area : Body) :=
  ((cells index.size area).flatMap fun cell =>
    (index.buckets.getD cell []).filterMap fun (i,b) =>
      if overlaps b.box b.center area.box area.center then some i else none).eraseDups

/-- Cover both endpoints and the full path between them. -/
private def envelope (b : Body) (d : Point) : Body :=
  ⟨⟨b.box.halfX + d.1.natAbs, b.box.halfY + d.2.natAbs⟩, b.center⟩

def blocked (index : SpatialIndex I) (b : Body) (delta : Point) : Bool :=
  (cells index.size (envelope b delta)).any fun cell =>
    (index.buckets.getD cell []).any fun (_,wall) =>
      (b.sweep delta wall (0,0)).isSome

/-- Explore translations against static obstacles. Reject invalid starting placements. -/
def region (index : SpatialIndex I) (start : Body) (moves : List Point) (limit : Nat) :
    Option (Reachability Point Point) := do
  guard (start.box.hasArea && !index.blocked start (0,0))
  let movement : Gamelib.System Point Point Unit := ⟨start.center, fun p d =>
    if index.blocked ⟨start.box,p⟩ d then none else some ⟨(p.1+d.1,p.2+d.2),[]⟩⟩
  return movement.explore moves limit
end SpatialIndex
/-- One hitbox in world coordinates and its linear displacement over a frame.
Parts of an articulated body may move by different amounts. -/
structure MovingPart (K : Type) where
  key : K
  body : Body
  delta : Point

namespace MovingPart
variable {A B : Type}

/-- Sweep two groups of hitboxes. Keep all positive-duration overlaps in
left then right declaration order, including simultaneous contacts. -/
def contacts (left : List (MovingPart A)) (right : List (MovingPart B)) :
    List (A × B × Rat × Rat) :=
  left.flatMap fun a => right.filterMap fun b =>
    (a.body.sweep a.delta b.body b.delta).map fun bounds => (a.key,b.key,bounds)

theorem contacts_iff (left : List (MovingPart A)) (right : List (MovingPart B))
    (i : A) (j : B) (bounds : Rat × Rat) :
    (i,j,bounds) ∈ contacts left right ↔
    ∃ a ∈ left, ∃ b ∈ right, a.key = i ∧ b.key = j ∧
      a.body.sweep a.delta b.body b.delta = some bounds := by
  simp [contacts,List.mem_flatMap,List.mem_filterMap,Option.map_eq_some_iff]
  grind

/-- A time strictly inside a recorded interval witnesses overlap, and every
positive-area overlap inside the frame belongs to a recorded interval. -/
theorem overlap_iff (left : List (MovingPart A)) (right : List (MovingPart B))
    (i : A) (j : B) {t : Rat} (lo : 0 < t) (hi : t < 1) :
    (∃ bounds : Rat × Rat, (i,j,bounds) ∈ contacts left right ∧ bounds.1 < t ∧ t < bounds.2) ↔
    ∃ a ∈ left, ∃ b ∈ right, a.key = i ∧ b.key = j ∧
      a.body.overlapAt a.delta b.body b.delta t := by
  simp only [contacts_iff,← Body.sweep_interior _ _ _ _ lo hi]
  grind

/-- Return the first group of contacts by entry time. Preserve declaration
order among ties, including boxes that overlap at the beginning. -/
def earliest (left : List (MovingPart A)) (right : List (MovingPart B)) :
    List (A × B × Rat × Rat) :=
  let hits := contacts left right
  let first := hits.foldl (fun t h => min t h.2.2.1) 1
  hits.filter fun h => h.2.2.1 == first

private theorem min_iff (xs : List (A × B × Rat × Rat)) (t start : Rat) :
    t ≤ xs.foldl (fun u h => min u h.2.2.1) start ↔
    t ≤ start ∧ ∀ h ∈ xs, t ≤ h.2.2.1 := by
  induction xs generalizing start with
  | nil => simp
  | cons h tail ih =>
    rw [List.foldl_cons,ih]
    simp only [List.mem_cons]
    grind

/-- Keep a contact exactly when no other contact starts earlier. -/
theorem earliest_iff (left : List (MovingPart A)) (right : List (MovingPart B))
    (h : A × B × Rat × Rat) :
    h ∈ earliest left right ↔
    h ∈ contacts left right ∧ ∀ k ∈ contacts left right, h.2.2.1 ≤ k.2.2.1 := by
  simp only [earliest,List.mem_filter,beq_iff_eq]
  refine and_congr_right fun mem => ?_
  let first := (contacts left right).foldl (fun t h => min t h.2.2.1) 1
  have lower := ((min_iff (contacts left right) first 1).mp Rat.le_refl).2 h mem
  obtain ⟨i,j,bounds⟩ := h
  obtain ⟨_,_,_,_,_,_,hit⟩ := (contacts_iff _ _ _ _ _).mp mem
  have boundsOK := Body.sweep_bounds hit
  have upper : bounds.1 ≤ 1 := by grind
  rw [Rat.le_antisymm_iff,min_iff]
  simp only [upper,true_and]
  exact and_iff_left lower

end MovingPart
end Gamelib.Motion
