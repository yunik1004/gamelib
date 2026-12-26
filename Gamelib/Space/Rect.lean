namespace Gamelib

abbrev Point2 := Nat × Nat

/-- Include the top and left edges and exclude the bottom and right edges. -/
structure Rect where
  x : Nat
  y : Nat
  width : Nat
  height : Nat
  deriving Repr, DecidableEq, Inhabited

namespace Rect
def contains (r : Rect) (p : Point2) : Bool :=
  decide (r.x ≤ p.1 ∧ p.1 < r.x + r.width ∧ r.y ≤ p.2 ∧ p.2 < r.y + r.height)

def fits (outer inner : Rect) : Bool :=
  inner.width > 0 && inner.height > 0 &&
  outer.x ≤ inner.x && inner.x + inner.width ≤ outer.x + outer.width &&
  outer.y ≤ inner.y && inner.y + inner.height ≤ outer.y + outer.height

def overlaps (a b : Rect) : Bool :=
  max a.x b.x < min (a.x+a.width) (b.x+b.width) &&
  max a.y b.y < min (a.y+a.height) (b.y+b.height)

/-- Placement order does not affect overlap, including for empty rectangles. -/
theorem overlaps_comm (a b : Rect) : a.overlaps b = b.overlaps a := by
  simp [overlaps,Nat.max_comm,Nat.min_comm]

def offset (r : Rect) (p : Point2) : Point2 := (r.x+p.1,r.y+p.2)
def center (r : Rect) := r.offset (r.width/2,r.height/2)

/-- Map the top-left corner of a source pixel into a destination rectangle.
Scale each axis independently. Round down before adding the destination origin.
Reject points outside the half-open source and destinations with zero area.
Different source pixels can map to the same result. -/
def mapPoint? (src dst : Rect) (p : Point2) : Option Point2 :=
  if src.contains p ∧ 0 < dst.width ∧ 0 < dst.height then
    some (dst.offset ((p.1 - src.x) * dst.width / src.width,
      (p.2 - src.y) * dst.height / src.height))
  else none

theorem mapPoint?_isSome (src dst : Rect) (p : Point2) :
    (src.mapPoint? dst p).isSome ↔ src.contains p ∧ 0 < dst.width ∧ 0 < dst.height := by
  simp [mapPoint?]

private theorem scaled_lt {start point width target : Nat}
    (lo : start ≤ point) (hi : point < start + width) (pos : 0 < target) :
    (point - start) * target / width < target := by
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < width), Nat.mul_comm target]
  exact Nat.mul_lt_mul_of_pos_right (by omega) pos

theorem mapPoint?_contains {src dst : Rect} {p q : Point2}
    (mapped : src.mapPoint? dst p = some q) : dst.contains q := by
  unfold mapPoint? at mapped
  split at mapped
  · rename_i test
    obtain ⟨inside,hw,hh⟩ := test
    simp only [contains,decide_eq_true_eq] at inside
    obtain ⟨x₀,x₁,y₀,y₁⟩ := inside
    cases mapped
    exact decide_eq_true ⟨Nat.le_add_right .., Nat.add_lt_add_left (scaled_lt x₀ x₁ hw) _,
      Nat.le_add_right .., Nat.add_lt_add_left (scaled_lt y₀ y₁ hh) _⟩
  · contradiction

theorem mapPoint?_self {r : Rect} {p : Point2} (inside : r.contains p) :
    r.mapPoint? r p = some p := by
  have bounds := inside
  simp only [contains,decide_eq_true_eq] at bounds
  have hw : 0 < r.width := by omega
  have hh : 0 < r.height := by omega
  simp [mapPoint?,inside,hw,hh,offset,Nat.mul_div_cancel _ hw,Nat.mul_div_cancel _ hh,
    Prod.ext_iff]
  omega

theorem shared {a b : Rect} {p : Point2} (ha : a.contains p) (hb : b.contains p) :
    a.overlaps b := by
  simp [contains,overlaps] at *
  omega

/-- Top-left corner. An empty rectangle does not contain its origin. -/
@[inline] def origin (r : Rect) : Point2 := (r.x,r.y)

/-- Clip two half-open rectangles. A separated or touching axis has length zero. -/
@[inline] def intersection (a b : Rect) : Rect :=
  let x := max a.x b.x
  let y := max a.y b.y
  ⟨x,y,min (a.x+a.width) (b.x+b.width) - x,min (a.y+a.height) (b.y+b.height) - y⟩

theorem intersection_contains (a b : Rect) (p : Point2) :
    (a.intersection b).contains p ↔ a.contains p ∧ b.contains p := by
  simp only [contains,decide_eq_true_eq]
  simp only [intersection]
  omega

theorem intersection_comm (a b : Rect) : a.intersection b = b.intersection a := by
  simp [intersection,Nat.max_comm,Nat.min_comm]

theorem intersection_origin {a b : Rect} (h : a.overlaps b) :
    a.contains (a.intersection b).origin ∧ b.contains (a.intersection b).origin := by
  simp only [contains,overlaps,Bool.and_eq_true,decide_eq_true_eq] at *
  simp only [intersection,origin]
  omega

theorem intersection_origin_le {a b : Rect} {p : Point2}
    (ha : a.contains p) (hb : b.contains p) :
    (a.intersection b).origin.1 ≤ p.1 ∧ (a.intersection b).origin.2 ≤ p.2 := by
  simp [intersection,origin,contains] at *
  omega

theorem overlaps_iff (a b : Rect) :
    a.overlaps b ↔ ∃ p, a.contains p ∧ b.contains p :=
  ⟨fun h => ⟨_,intersection_origin h⟩,fun ⟨_,ha,hb⟩ => shared ha hb⟩

theorem contained {a b : Rect} {p : Point2} (h : a.fits b) (hp : b.contains p) :
    a.contains p := by
  simp [fits,contains] at *
  omega

/-- Split around the intersection, retaining only positive-area pieces. -/
def subtract (r b : Rect) : List Rect :=
  let pieces := if r.overlaps b then
    let x := max r.x b.x
    let y := max r.y b.y
    let u := min (r.x+r.width) (b.x+b.width)
    let v := min (r.y+r.height) (b.y+b.height)
    [Rect.mk r.x r.y r.width (y-r.y),⟨r.x,v,r.width,r.y+r.height-v⟩,
      ⟨r.x,y,x-r.x,v-y⟩,⟨u,y,r.x+r.width-u,v-y⟩]
  else [r]
  pieces.filter fun a => 0 < a.width && 0 < a.height

theorem subtract_iff (r b : Rect) (p : Point2) :
    (∃ a ∈ r.subtract b, a.contains p) ↔ r.contains p ∧ ¬b.contains p := by
  have keep (xs : List Rect) :
      (∃ a ∈ xs.filter (fun a => 0 < a.width && 0 < a.height), a.contains p) ↔
      ∃ a ∈ xs, a.contains p := by
    simp only [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨a,⟨m,_⟩,h⟩
      exact ⟨a,m,h⟩
    · rintro ⟨a,m,h⟩
      exact ⟨a,⟨m,by simp [contains] at h; omega⟩,h⟩
  unfold subtract
  rw [keep]
  split
  · simp [contains,overlaps] at *
    omega
  · rename_i disjoint
    simp only [List.mem_singleton,exists_eq_left]
    exact ⟨fun h => ⟨h,fun hb => disjoint (shared h hb)⟩,And.left⟩

/-- Remove a union of rectangles before expanding any remaining grid points. -/
def uncovered (r : Rect) (blocks : List Rect) :=
  blocks.foldr (fun b pieces => pieces.flatMap (·.subtract b))
    (if r.width = 0 ∨ r.height = 0 then [] else [r])

theorem uncovered_iff (r : Rect) (blocks : List Rect) (p : Point2) :
    (∃ a ∈ r.uncovered blocks, a.contains p) ↔
      r.contains p ∧ ∀ b ∈ blocks, ¬b.contains p := by
  induction blocks with
  | nil => unfold uncovered; split <;> simp [contains] <;> omega
  | cons b bs ih =>
    rw [uncovered,List.foldr_cons]
    change (∃ a ∈ (r.uncovered bs).flatMap (·.subtract b), a.contains p) ↔ _
    simp only [List.mem_flatMap,List.forall_mem_cons]
    constructor
    · rintro ⟨a,⟨c,m,inC⟩,hit⟩
      obtain ⟨hc,hb⟩ := (subtract_iff c b p).mp ⟨a,inC,hit⟩
      exact ⟨(ih.mp ⟨c,m,hc⟩).1,hb,(ih.mp ⟨c,m,hc⟩).2⟩
    · rintro ⟨h,hb,hs⟩
      obtain ⟨c,m,hc⟩ := ih.mpr ⟨h,hs⟩
      obtain ⟨a,inC,hit⟩ := (subtract_iff c b p).mpr ⟨hc,hb⟩
      exact ⟨a,⟨c,m,inC⟩,hit⟩

def points (r : Rect) : List Point2 :=
  (List.range' r.y r.height).flatMap fun y => (List.range' r.x r.width).map (·,y)

theorem mem_points (r : Rect) (p : Point2) : p ∈ r.points ↔ r.contains p := by
  obtain ⟨x,y⟩ := p
  simp [points,List.mem_flatMap,contains,and_assoc,and_left_comm,and_comm]
end Rect

end Gamelib
