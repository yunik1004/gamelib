import Gamelib.Core.Decimal
import Gamelib.Core.Angle
import Gamelib.Core.Foundation

/-! Slanted, cut and torn shapes for a game interface, with exact hit areas and tilted text areas.

The first axis points to the right and the second one down, as on a screen. The caller chooses the unit, for example a pixel of a picture that is 1080 high.
All numbers are fractions, so each answer is exact for the given corners. The corners of a convex piece run with the clock as the player sees them. -/

namespace Gamelib.Menu

structure P where
  x : Rat
  y : Rat
  deriving Repr, DecidableEq, Inhabited

namespace P
instance : Add P := ⟨fun a b => ⟨a.x+b.x,a.y+b.y⟩⟩
instance : Sub P := ⟨fun a b => ⟨a.x-b.x,a.y-b.y⟩⟩
def scale (k : Rat) (a : P) : P := ⟨k*a.x,k*a.y⟩
def cross (a b : P) : Rat := a.x*b.y - a.y*b.x
/-- The square of the length. -/
def sq (a : P) : Rat := a.x*a.x + a.y*a.y
/-- The point at share `t` of the way from `a` to `b`. -/
def mix (t : Rat) (a b : P) : P := ⟨(1-t)*a.x+t*b.x,(1-t)*a.y+t*b.y⟩
/-- An exact turn. `h` is the tangent of half of the angle, so cosine and sine are fractions. A positive number turns with the clock. For a small angle,
`h` is about the angle in degrees divided by 115. -/
def turn (h : Rat) (a : P) : P :=
  let d := 1+h*h
  let (c,s) := ((1-h*h)/d,2*h/d)
  ⟨c*a.x-s*a.y,s*a.x+c*a.y⟩
end P

/-- A rounded value for reports and for limits that need roots. -/
def real (r : Rat) : Float := r.num.real/r.den.real
/-- The angle in degrees of a turn with half tangent `h`. -/
def turnDegrees (h : Rat) : Float := 2*Angle.degrees (real h).atan

/-- Positive for a point on the inner side of the edge from `a` to `b`. The number is the distance times the length of the edge. -/
def side (a b p : P) : Rat := (b-a).cross (p-a)

theorem side_mix (a b p q : P) (t : Rat) : side a b (.mix t p q) = (1-t)*side a b p + t*side a b q := by
  show (b.x-a.x)*((1-t)*p.y+t*q.y-a.y) - (b.y-a.y)*((1-t)*p.x+t*q.x-a.x) =
    (1-t)*((b.x-a.x)*(p.y-a.y)-(b.y-a.y)*(p.x-a.x)) + t*((b.x-a.x)*(q.y-a.y)-(b.y-a.y)*(q.x-a.x))
  grind

theorem side_shift (a b p d : P) : side (a+d) (b+d) (p+d) = side a b p := by
  show (b.x+d.x-(a.x+d.x))*(p.y+d.y-(a.y+d.y)) - (b.y+d.y-(a.y+d.y))*(p.x+d.x-(a.x+d.x)) = (b.x-a.x)*(p.y-a.y)-(b.y-a.y)*(p.x-a.x)
  grind

/-- A convex piece. -/
abbrev Convex := List P

namespace Convex
def edges (c : Convex) : List (P × P) := c.zip (c.drop 1 ++ c.take 1)
/-- The exact hit test. Points on the border belong to the piece. -/
def holds (c : Convex) (p : P) : Bool := c.edges.all fun e => 0 ≤ side e.1 e.2 p
/-- Twice the area. -/
def area2 (c : Convex) : Rat := (c.edges.map fun (a,b) => a.cross b).sum
/-- At least three corners, a positive area, and no corner outside of an edge. -/
def valid (c : Convex) : Bool := 3 ≤ c.length && 0 < c.area2 && c.all c.holds
def shift (c : Convex) (d : P) : Convex := c.map (· + d)
/-- The point lies in the piece and at least `pad` away from the line of each edge. -/
def deep (c : Convex) (pad : Rat) (p : P) : Bool :=
  c.edges.all fun (a,b) => let s := side a b p; 0 ≤ s && pad*pad*(b-a).sq ≤ s*s
/-- An edge of one of the pieces has the whole other piece on its outer side. For two valid pieces this finds each gap. -/
def apart (c d : Convex) : Bool :=
  let cuts (c d : Convex) := c.edges.any fun e => d.all fun p => side e.1 e.2 p < 0
  cuts c d || cuts d c
/-- The smallest upright box as left, top, right and bottom. -/
def bounds (c : Convex) : Rat × Rat × Rat × Rat :=
  match c with
  | [] => (0,0,0,0)
  | p :: l => l.foldl (fun (a,b,x,y) q => (min a q.x,min b q.y,max x q.x,max y q.y)) (p.x,p.y,p.x,p.y)

theorem holds_mix {c : Convex} {p q : P} (hp : c.holds p) (hq : c.holds q) {t : Rat} (lo : 0 ≤ t) (hi : t ≤ 1) : c.holds (.mix t p q) := by
  simp only [holds,List.all_eq_true,decide_eq_true_eq] at *
  intro e m
  rw [side_mix]
  have a := Rat.mul_nonneg (show 0 ≤ 1-t by grind) (hp e m)
  have b := Rat.mul_nonneg lo (hq e m)
  grind

theorem edges_shift (c : Convex) (d : P) : (c.shift d).edges = c.edges.map fun e => (e.1+d,e.2+d) := by
  unfold edges shift
  rw [← List.map_drop,← List.map_take,← List.map_append,List.zip_map]
  rfl

/-- A piece and a point that move together stay together. A text in its own plate keeps its ground during a slide. -/
theorem holds_shift (c : Convex) (d p : P) : (c.shift d).holds (p+d) = c.holds p := by
  simp [holds,edges_shift,List.all_map,Function.comp_def,side_shift]

/-- If the check finds an edge of `c`, no triangle of corners of `d` has a point in `c`. A convex piece consists of such triangles. -/
theorem outside_edge {c d : Convex} {e : P × P} (he : e ∈ c.edges) (out : ∀ p ∈ d, side e.1 e.2 p < 0) {p q r : P} (hp : p ∈ d) (hq : q ∈ d) (hr : r ∈ d)
    {s t : Rat} (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) : c.holds (.mix t (.mix s p q) r) = false := by
  have blend {x y k : Rat} (hx : x < 0) (hy : y < 0) (k0 : 0 ≤ k) (k1 : k ≤ 1) : (1-k)*x+k*y < 0 := by
    by_cases z : k = 0
    · subst z; grind
    · have a := Rat.mul_nonneg (show 0 ≤ 1-k by grind) (show 0 ≤ -x by grind)
      have b := Rat.mul_pos (show 0 < k by grind) (show 0 < -y by grind)
      grind
  have neg : side e.1 e.2 (.mix t (.mix s p q) r) < 0 := by
    rw [side_mix,side_mix]
    exact blend (blend (out p hp) (out q hq) s0 s1) (out r hr) t0 t1
  cases h : c.holds (.mix t (.mix s p q) r)
  · rfl
  · simp only [holds,List.all_eq_true,decide_eq_true_eq] at h
    have := h e he
    grind
end Convex

/-- A tilted rectangle for text. `at_` is the corner at the start of the first line, and `turn` is the half tangent of its angle. -/
structure Quad where
  at_ : P
  width : Rat
  height : Rat
  turn : Rat := 0
  deriving Repr, DecidableEq, Inhabited

namespace Quad
/-- The point at share `u` along the line and at share `v` down the block. -/
def spot (q : Quad) (u v : Rat) : P := .mix v (.mix u q.at_ (q.at_+.turn q.turn ⟨q.width,0⟩)) (.mix u (q.at_+.turn q.turn ⟨0,q.height⟩) (q.at_+.turn q.turn ⟨q.width,q.height⟩))
def corners (q : Quad) : Convex := [q.at_,q.at_+.turn q.turn ⟨q.width,0⟩,q.at_+.turn q.turn ⟨q.width,q.height⟩,q.at_+.turn q.turn ⟨0,q.height⟩]

/-- If a convex piece holds the four corners, it holds each point of the text area. -/
theorem inside {q : Quad} {c : Convex} (h : q.corners.all c.holds) {u v : Rat} (u0 : 0 ≤ u) (u1 : u ≤ 1) (v0 : 0 ≤ v) (v1 : v ≤ 1) : c.holds (q.spot u v) := by
  simp only [corners,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at h
  exact Convex.holds_mix (Convex.holds_mix h.1 h.2.1 u0 u1) (Convex.holds_mix h.2.2.2 h.2.2.1 u0 u1) v0 v1
end Quad

/-- A shape from convex pieces that can overlap. Build a torn edge or a star from several pieces. -/
abbrev Shape := List Convex

namespace Shape
def valid (s : Shape) : Bool := !s.isEmpty && s.all Convex.valid
def holds (s : Shape) (p : P) : Bool := s.any (·.holds p)
def shift (s : Shape) (d : P) : Shape := s.map (·.shift d)
/-- One piece holds the whole text area with `pad` around it. A text over the seam of two pieces fails, so give the shape a body that carries the text. -/
def carries (s : Shape) (q : Quad) (pad : Rat := 0) : Bool := s.any fun c => q.corners.all (c.deep pad)
def apart (s t : Shape) : Bool := s.all fun c => t.all c.apart
/-- Left, top, right and bottom of the smallest upright box. -/
def bounds (s : Shape) : Rat × Rat × Rat × Rat := Convex.bounds s.flatten
/-- The sum of the areas. Overlapping pieces count twice, so the number is never too small. -/
def area (s : Shape) : Rat := (s.map Convex.area2).sum/2

theorem shift_holds (s : Shape) (d p : P) : (s.shift d).holds (p+d) = s.holds p := by
  simp [holds,shift,List.any_map,Function.comp_def,Convex.holds_shift]

def box (x y w h : Rat) : Shape := [[⟨x,y⟩,⟨x+w,y⟩,⟨x+w,y+h⟩,⟨x,y+h⟩]]
/-- A plate with slanted ends. The top lies `lean` farther to the right than the bottom. -/
def slant (x y w h lean : Rat) : Shape := [[⟨x+lean,y⟩,⟨x+w+lean,y⟩,⟨x+w,y+h⟩,⟨x,y+h⟩]]
/-- A tilted plate around a text area, larger by `pad` on each side. -/
def plate (q : Quad) (pad : Rat) : Shape :=
  [({q with at_ := q.at_+.turn q.turn ⟨-pad,-pad⟩, width := q.width+2*pad, height := q.height+2*pad} : Quad).corners]
/-- A torn lower edge: teeth of `w` times `h` that hang from the line at `y`, from `x` on. Add them to the body of the plate. The teeth reach one unit into the body. -/
def teeth (x y w h : Rat) (n : Nat) : Shape := (List.range n).map fun i : Nat => [⟨x+w*i,y-1⟩,⟨x+w*(i+1),y-1⟩,⟨x+w*(i+1/3),y+h⟩]
end Shape
end Gamelib.Menu
