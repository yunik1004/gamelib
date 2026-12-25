import Gamelib.Presentation.SpellEffect

/-! The picture of a skill against its rules. -/
namespace GamelibTest.SpellEffect
open Gamelib SpellEffect

private def near (a b : Float) : Bool := (a-b).abs < 1e-6

/-! ## Areas -/
#guard near ((Area.disc 1 0 2).gap (4,0)) 1 && near ((Area.disc 1 0 2).gap (1,0)) (-2)
#guard near ((Area.strip 0 0 10 2).gap (5,2)) 1 && near ((Area.strip 0 0 10 2).gap (13,5)) 5 && near ((Area.strip 0 0 10 2).gap (5,0)) (-1)
-- A strip that turns left by a right angle runs along the second axis.
#guard near ((Area.strip 0 0 10 2 90).gap (0,9)) (-1) && near ((Area.strip 0 0 10 2 90).gap (9,5)) 8
-- A quarter of a disc looks along the first axis. A point beside it is as far as the next edge.
#guard (Area.fan 5 90).gap (4,0) < 0 && near ((Area.fan 5 90).gap (0,4)) (4*(0.5 : Float).sqrt) && near ((Area.fan 5 90).gap (-4,0)) 4
#guard (Area.fan 5 90 180).gap (-4,0.5) < 0 && 0 < (Area.fan 5 90 180).gap (4,0) && near ((Area.fan 5 360).gap (-4,0)) (-1)
-- The count of grid points agrees with the size.
#guard [Area.disc 0 0 4,.strip 0 (-1) 8 3 30,.fan 6 80 20].all fun a =>
  let step := a.reach/40; ((a.points.length.toFloat*step*step)/a.size - 1).abs < 0.05

/-! ## One skill -/
private def grass : RGB := ⟨60,84,48⟩
private def stone : RGB := ⟨92,90,96⟩
private def demands : Demands := {grounds := [grass,stone]}
private def gold : RGB := ⟨250,205,80⟩
private def ember : RGB := ⟨150,110,60⟩
private def ring : Layer := {name := "ring", area := .disc 6 0 3, color := gold, opacity := 0.9, start := 0, full := 0.1, fade := 1, stop := 1.2}
private def blast : Layer := {name := "blast", area := .disc 6 0 3, color := gold, opacity := 1, start := 1, full := 1, fade := 1.1, stop := 1.5}
private def smoke : Layer := {name := "smoke", role := .detail, area := .disc 6 0 2, color := ember, opacity := 0.4, start := 1, full := 1.1, fade := 1.2, stop := 2}
private def bomb (layers : List Layer := [ring,blast,smoke]) : Skill := {name := "bomb", rank := 2, strikes := [⟨1,1.1,.disc 6 0 3⟩], layers}
#guard (bomb).issues demands == []
-- The picture shows only a part of the area. The first hidden point lies in the area and outside of the ring.
private def half : Area := .disc 6 0 1.5
#guard match (bomb [{ring with area := half},{blast with area := half},smoke]).issues demands with
  | [.hidden x y t] => (Area.disc 6 0 3).gap (x,y) ≤ 0 && 0.3 < half.gap (x,y) && near t 0.5
  | _ => false
-- The picture is larger than the area.
#guard match (bomb [{ring with area := .disc 6 0 4},blast,smoke]).issues demands with
  | [.overstates "ring" x y] => 0.3 < (Area.disc 6 0 3).gap (x,y)
  | _ => false
-- An error within the tolerance is allowed on both sides.
#guard [2.8,3.2].all fun r => (bomb [{ring with area := .disc 6 0 r},blast,smoke]).issues demands == []
-- A warning that begins late is no warning, and a warning that fades too early leaves a gap.
#guard (bomb [{ring with start := 0.7, full := 0.8},blast,smoke]).issues demands matches [.hidden ..]
#guard (bomb [{ring with fade := 0.5, stop := 0.7},blast,smoke]).issues demands matches [.hidden ..]
#guard (bomb [{ring with start := 0.7, full := 0.8},blast,smoke]).issues {demands with react := 0.2} == []
-- Nothing happens at the hit, or the blast stays on the screen.
#guard (bomb [ring,smoke]).issues demands == [] && (bomb [ring]).issues demands == [.silent 1]
#guard (bomb [ring,{blast with fade := 2, stop := 3},smoke]).issues demands == [.lingers "blast"]
-- A color like the ground, white, and a detail layer that beats the focus.
#guard (bomb [{ring with color := ⟨70,95,58⟩},blast,smoke]).issues demands == [.faint "ring" grass,.faint "ring" stone]
#guard (bomb [ring,{blast with color := ⟨255,255,255⟩},smoke]).issues demands == [.extreme "blast"]
#guard (bomb [ring,{blast with opacity := 0.9},{smoke with area := .disc 6 0 5, color := ⟨255,200,60⟩, opacity := 1, stop := 1.6}]).issues demands == [.distracts "smoke"]
-- Opposite hues compete if both are strong. A weak one is only an accent.
private def violet : RGB := ⟨110,90,250⟩
#guard (bomb [ring,blast,{smoke with color := violet, opacity := 0.9, stop := 1.6}]).issues demands == [.clash "ring" "smoke",.clash "blast" "smoke"]
#guard (bomb [ring,blast,{smoke with color := violet}]).issues demands == []
-- Invalid input is not a clean result.
#guard (bomb).issues {demands with grounds := []} == [.bad "demands"] && (bomb [smoke]).issues demands == [.noFocus]
#guard (bomb [{ring with opacity := 0},blast]).issues demands == [.bad "ring"] && (bomb [{ring with fade := 5},blast]).issues demands == [.bad "ring"]
#guard ({bomb with strikes := [⟨1,1.1,.disc 0 0 (0/0)⟩]}).issues demands == [.bad "strikes"]
#guard [(⟨255,0,0⟩,0),(⟨0,255,0⟩,120),(⟨0,0,255⟩,240),(⟨255,0,255⟩,300)].all fun ((c : RGB),(h : Float)) => (hue? c).any (near h)
#guard hue? stone != none && hue? ⟨9,9,9⟩ == none && saturation ⟨0,0,0⟩ == 0 && value ⟨0,51,0⟩ == 0.2

/-! ## Several skills -/
private def poke (layer : Layer := {smoke with name := "spark", role := .focus, area := .disc 1 0 0.4, color := gold, opacity := 0.6}) : Skill :=
  {name := "poke", rank := 0, strikes := [⟨0.2,0.3,.disc 1 0 0.4⟩], layers := [layer]}
#guard upstaged [poke,bomb] == []
#guard upstaged [poke {blast with area := .disc 1 0 6, color := ⟨255,190,40⟩},bomb] == [("poke","bomb")]
-- A larger but paler picture has no order, and equal ranks never count.
#guard upstaged [poke {blast with area := .disc 1 0 6, opacity := 0.5},bomb] == []
#guard upstaged [{poke {blast with area := .disc 1 0 6, color := ⟨255,190,40⟩} with rank := 2},bomb] == []

private def wall (opacity : Float) : Skill := {name := "wall", rank := 1, strikes := [], layers := [{blast with name := "fire", area := .strip 0 0 6 6, opacity, start := 0, full := 0, fade := 3, stop := 3}]}
-- A strong wall over the ring hides the warning. A thin one, one below, one elsewhere or one after the hit does not.
#guard match covered [{skill := bomb},{skill := wall 0.9, x := 3}] demands with | [("bomb","wall",s)] => near s 1 | _ => false
#guard covered [{skill := bomb},{skill := wall 0.2, x := 3}] demands == []
#guard covered [{skill := wall 0.9, x := 3},{skill := bomb}] demands == []
#guard covered [{skill := bomb},{skill := wall 0.9, x := 3, y := 8}] demands == [] && covered [{skill := bomb},{skill := wall 0.9, x := 3, time := 1.1}] demands == []
-- The places turn with the casts. Both casts move together, so the share stays the same up to points on the edge.
#guard [30,90,200].all fun turn =>
  let c : Cast := {skill := bomb, x := 4, y := -2, turn}
  let (x,y) := c.global (3,0)
  match covered [c,{skill := wall 0.9, x, y, turn}] demands with | [(_,_,s)] => 0.95 < s | _ => false
end GamelibTest.SpellEffect
