import Gamelib.Space.Blockout.Solid
import Gamelib.Space.Board.Solids

open Gamelib Board

/-! A board of five by five cells with a wall, a gap and a swamp. The way back, the budget and the certificate. -/
def field : Board := {width := 5,height := 5}
def wall : List Nat := field.area 2 2 0 3
def swamp : List Nat := field.area 3 3 0 4
def cost (c : Nat) : Nat := if wall.contains c then 0 else if swamp.contains c then 3 else 1
def walk (budget : Nat) : Range := range field.links cost 0 budget
def corner : Nat := field.at_ 4 4

#guard field.size = 25 && corner = 24 && field.x 13 = 3 && field.y 13 = 2
#guard field.near 0 == [1,5] && (field.near 12).length = 4
#guard ({field with shape := .eight}.near 12).length = 8 && ({field with shape := .hex}.near 12).length = 6 && ({field with shape := .hex}.near 0) == [1,5]
-- The way leads around the wall and through one cell of the swamp.
#guard (walk 10).steps? corner = some 10
#guard (walk 9).steps? corner = none && (walk 9).way? corner = none
#guard ((walk 10).way? corner).any fun l => l.length = 8 && (l.map cost).sum = 10 && l.drop 4 == [21,22,23,24]
#guard (walk 0).cells == #[0] && (range field.links cost 99 5).cells == #[]
#guard (walk 10).steps? (field.at_ 2 1) = none
-- A one-way tunnel through the wall.
#guard (range (field.links.with_ [(1,4)]) cost 0 10).steps? 4 = some 2 && (range (field.links.with_ [(1,4)]) cost 4 3).steps? 1 = none
-- The certificate accepts each answer and rejects a changed one.
#guard (List.range 12).all fun n => (walk n).exact field.links cost n
#guard let r := walk 10; !({r with best := r.best.set! corner 10}).exact field.links cost 10 && !({r with best := r.best.set! corner 0}).exact field.links cost 10 && !r.exact field.links cost 11
example (h : (walk 10).exact field.links cost 10 = true) (at_ : (walk 10).steps? corner = some 10) : Way field.links cost 0 corner 10 := (Range.exact_real h at_).1
#guard (ways field.links cost 20).stepsOr 99 0 corner = 10 && (ways field.links cost 20).stepsOr 99 0 7 = 99 && (ways field.links cost 20).nearest 99 [corner,1] 0 = 1

/-! Lines, cover and flanks. -/
#guard field.line 0 4 == [1,2,3] && field.line 4 0 == [1,2,3] && field.line 0 0 == [] && field.line 0 1 == []
#guard !field.clear wall.contains 0 4 && field.clear wall.contains 20 24
def open7 : Board := {width := 7,height := 7}
/-- One wall on the left side of the middle cell. -/
def one (c : Nat) : Nat := if c = open7.at_ 2 3 then 40 else 0
def cover (from_ : Nat) : Nat := open7.shelter open7.links one from_ (open7.at_ 3 3)
#guard cover (open7.at_ 0 3) = 40 && cover (open7.at_ 0 0) = 40 && cover (open7.at_ 1 0) = 0 && cover (open7.at_ 3 0) = 0 && cover (open7.at_ 6 3) = 0
#guard let b := {open7 with shape := .hex}; b.shelter b.links one (b.at_ 0 3) (b.at_ 3 3) = 40 && b.shelter b.links one (b.at_ 6 3) (b.at_ 3 3) = 0
def look : Sight := field.sight field.links (!wall.contains ·) (field.clear wall.contains) (fun c => if wall.contains c then 40 else 0) 9
#guard field.cells.all fun a => field.cells.all fun b => look.sees a b == look.sees b a
#guard look.cover? 21 (field.at_ 3 4) = some 0 && !look.sees 0 4 && look.cover? 0 99 = none

/-! Threatened cells and the review of a map. -/
def guardian : Danger := ⟨[0,1],fun s t => field.far s t ≤ 1⟩
#guard field.threatened [guardian] == [0,1,2,5,6] && threats [guardian,⟨[24],fun s t => s = t⟩] 24 == [1] && field.threatened [] == []
#guard chokepoints field.links cost 0 [corner] == [21,22,23]
#guard chokepoints field.links (fun _ => 1) 0 [corner] == [] && cutOff field.links (fun c => if field.x c = 2 then 0 else 1) 0 [corner,1] == [corner]
#guard exposed (ways field.links (fun _ => 1) 30) field.cells [0] 7 == [corner] && exposed (ways field.links (fun _ => 1) 30) [corner] [] 7 == [corner]
#guard crowdedView [(1,(· ≤ 3)),(1,(· ≤ 4)),(2,(3 ≤ ·))] (List.range 6) == [3,4]

/-! Cells from solids in meters. The pillar closes one cell and the crate gives half cover. -/
open Blockout (Solid.box)
def yard : World := {things := #[Solid.box "ground" ⟨5,5,-0.5⟩ ⟨12,12,1⟩,Solid.box "pillar" ⟨5,5,2⟩ ⟨2,2,4⟩,Solid.box "crate" ⟨5,3,0.5⟩ ⟨2,2,1⟩]
                     areas := #[{name := "pond",kind := "water",at_ := ⟨1,1,0⟩,size := ⟨2,2,1⟩}]}
def plan : Layout := {board := field,cover := fun h => if h < 1.5 then 20 else 40}
def ground : Ground := plan.ground yard [("water",2)]
#guard !ground.open_ 12 && !ground.open_ 7 && ground.cost 0 = 2 && ground.cost 1 = 1 && (ground.cover.getD 12 0,ground.cover.getD 7 0) = (40,20)
#guard !ground.sight.sees 10 14 && ground.sight.cover? 5 8 = some 20 && ground.sight.cover? 0 1 = some 0
-- A unit walks under a beam at 2.2 meters. A beam at 1.5 meters stops it, and a crate under a beam keeps its own height.
def beamed (low : Float) : World := {things := yard.things.push (Solid.box "beam" ⟨5,1,low+0.4⟩ ⟨12,2,0.8⟩) |>.push (Solid.box "box" ⟨1,1,0.5⟩ ⟨2,2,1⟩)}
#guard (plan.ground (beamed 2.2)).open_ 2 && !(plan.ground (beamed 1.5)).open_ 2 && !(({plan with body := 3} : Layout).ground (beamed 2.2)).open_ 2
#guard plan.rises (beamed 2.2) 0 == 1 && plan.rises yard 12 == 4 && plan.rises yard 0 == 0
#guard plan.cellAt (plan.spot 13) = 13 && ground.copy.steps == ground.steps && (ground.range 0 1 [1]).cells == #[0,5]
