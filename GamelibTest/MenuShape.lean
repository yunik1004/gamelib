import Gamelib.Interaction.Menu.Shape

/-! Slanted and torn plates, exact turns and tilted text areas. -/
namespace GamelibTest.MenuShape
open Gamelib Menu

private def bar : Shape := .slant 100 100 300 60 30
#guard bar.valid && bar.area == 18000 && bar.bounds == (100,100,430,160)
-- The empty corner of the upright box does not react. The border does.
#guard !bar.holds ⟨105,105⟩ && bar.holds ⟨105,158⟩ && bar.holds ⟨130,100⟩ && bar.holds ⟨425,105⟩ && !bar.holds ⟨425,158⟩
-- Corners against the clock, two corners or a dent make no valid piece.
#guard !(Shape.valid [[⟨0,0⟩,⟨0,5⟩,⟨5,5⟩]]) && !(Shape.valid [[⟨0,0⟩,⟨5,5⟩]]) && !Shape.valid [] && !(Shape.valid [[⟨0,0⟩,⟨9,0⟩,⟨3,3⟩,⟨0,9⟩]])

private def text (x : Rat) : Quad := {at_ := ⟨x,110⟩, width := 240, height := 40}
#guard bar.carries (text 135) 4 && !bar.carries (text 120) && !bar.carries (text 175) && bar.carries (text 130) && !bar.carries (text 135) 20
-- The pad is a distance from the slanted edge. At 130 the text has 5 units to the left at its first line, which are 4.47 units across the edge.
#guard bar.carries (text 130) (447/100) && !bar.carries (text 130) (448/100)

/-! A turn keeps each length exactly. -/
#guard (P.turn (1/20) ⟨300,40⟩).sq == P.sq ⟨300,40⟩ && P.turn 1 ⟨5,0⟩ == ⟨0,5⟩ && P.turn 0 ⟨5,2⟩ == ⟨5,2⟩
#guard (turnDegrees (1/20)-5.725).abs < 0.001 && (turnDegrees 1-90).abs < 0.000001 && (turnDegrees (-1/20)+5.725).abs < 0.001
private def tilted : Quad := {at_ := ⟨200,200⟩, width := 300, height := 50, turn := -1/20}
#guard (Shape.plate tilted 10).valid && (Shape.plate tilted 10).carries tilted 10 && !(Shape.plate tilted 10).carries tilted 11
-- An upright plate of the same size does not carry the tilted text.
#guard !(Shape.box 190 190 320 70).carries tilted
example (c : Convex) (h : tilted.corners.all c.holds) : c.holds (tilted.spot (1/3) (2/7)) :=
  Quad.inside h (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! Gaps. Two upright boxes overlap here, but the slanted plates do not. -/
private def next : Shape := bar.shift ⟨305,0⟩
#guard bar.apart next && next.apart bar && !bar.apart (bar.shift ⟨300,0⟩) && !bar.apart bar && !(Shape.box 100 100 330 60).apart (.box 405 100 330 60)
#guard (Shape.slant 0 0 10 10 0) == .box 0 0 10 10 && Shape.apart [] bar && !Shape.holds [] ⟨0,0⟩
/-! A torn plate is a body with teeth. A text must lie in the body. -/
private def torn : Shape := .box 0 0 300 60 ++ .teeth 0 60 60 20 5
#guard torn.valid && torn.holds ⟨20,78⟩ && !torn.holds ⟨55,78⟩ && torn.carries {at_ := ⟨10,10⟩, width := 280, height := 48} && !torn.carries {at_ := ⟨10,10⟩, width := 280, height := 60}
end GamelibTest.MenuShape
