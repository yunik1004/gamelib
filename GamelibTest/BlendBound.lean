import Gamelib.Core.BlendBound

/-! A polynomial of two blend shares over the whole unit square. -/
namespace GamelibTest.BlendBound
open Gamelib BlendBound

private def flat (x : Rat) : Corners := ⟨x,x,x,x⟩
private def point (x y : Corners) : Point := ⟨x,y⟩

/-! ## Along one share -/
-- One corner of the triangle turns by half a circle. Each end has a good size, but the triangle has no area in the middle.
private def a := point (flat 0) (flat 0)
private def b := point ⟨1,-1,1,-1⟩ (flat 0)
private def c := point (flat 0) ⟨1,-1,1,-1⟩
#guard (area a b c).eval 0 0 == 1 && (area a b c).eval 1 0 == 1 && (area a b c).eval (1/2) 0 == 0
#guard (area a b c).judge (1/10) 6 matches .broken ..
#guard (area a b c).judge 0 6 == .proved
-- Halving never meets the share one third exactly, so the answer at the limit itself stays open.
private def third := point ⟨1,-2,1,-2⟩ (flat 0)
private def third' := point (flat 0) ⟨1,-2,1,-2⟩
#guard (area a third third').eval (1/3) 0 == 0 && (area a third third').judge 0 6 == .undecided && (area a third third').judge (-1/100) 8 == .proved
#guard (area a b c).judge (-1/100) 6 == .proved
-- A mesh that only moves keeps its area, and depth zero is enough.
#guard (area (point ⟨0,5,0,5⟩ (flat 0)) (point ⟨1,6,1,6⟩ (flat 0)) (point ⟨0,5,0,5⟩ (flat 1))).judge 1 0 == .proved
#guard (area (point (flat 0) (flat 0)) (point (flat 1) (flat 0)) (point (flat 0) (flat 1))).judge (1+1/1000) 0 == .broken 0 0

/-! ## A corner of two shares -/
-- Each share alone keeps the area positive. Both together do not.
private def e := point ⟨2,3/4,3/4,-1/2⟩ (flat 0)
private def f := point (flat 0) (flat 1)
#guard (area a e f).eval 1 0 == 3/4 && (area a e f).eval 0 1 == 3/4
#guard (area a e f).judge (1/10) 6 == .broken 1 1
-- The value at the broken shares is below the limit.
#guard match (area a b c).judge (1/10) 6 with | .broken s t => (area a b c).eval s t < 1/10 | _ => false

/-! ## Edges -/
#guard (shortness a b).eval 0 0 == -1 && (shortness a b).judge (-1) 4 == .proved && (shortness a b).judge (-1/2) 4 matches .broken ..

/-- The statement covers every pair of shares. -/
example {s t : Rat} (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) : -1/100 ≤ (area a b c).eval s t :=
  Patch.judge_proved (depth := 6) (by decide +kernel) s0 s1 t0 t1
end GamelibTest.BlendBound
