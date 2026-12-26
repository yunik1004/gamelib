import Gamelib.Presentation.Puppet.Picture

/-! Meshes that lie over each other: flips, holes, rules about layers, hidden paint and costs. -/
namespace GamelibTest.PuppetPicture
open Gamelib Puppet

private def near (a b : Float) (by_ : Float := 1e-6) : Bool := (a-b).abs < by_
private def box (name : String) (x0 y0 x1 y1 : Float) (drawn : Bool := true) : Piece := {name, shape := .grid ⟨x0,y0⟩ ⟨x1,y1⟩, drawn}

/-! ## Shapes -/
#guard near ((⟨1,0⟩ : Pt).turn 90).y 1 && near (shortTurn 270) (-90) && near (shortTurn (-190)) 170
#guard [Shape.grid ⟨0,0⟩ ⟨4,2⟩ 3 2,.oval ⟨0,0⟩ 3 2,.oval ⟨0,0⟩ 3 2 7 3,.fan [⟨0,0⟩,⟨2,0⟩,⟨2,2⟩,⟨0,2⟩],.band [(⟨0,0⟩,1),(⟨0,-5⟩,1),(⟨2,-9⟩,0.5)]].all (·.issues == [])
#guard (Shape.grid ⟨0,0⟩ ⟨4,2⟩ 3 2).points.size == 12 && (Shape.grid ⟨0,0⟩ ⟨4,2⟩ 3 2).border.size == 10
#guard ({points := #[], tris := #[]} : Shape).issues == [.empty]
#guard ({points := #[⟨0,0⟩,⟨0,1⟩,⟨1,0⟩,⟨5,5⟩], tris := #[(0,1,2),(0,1,9)]} : Shape).issues == [.turned 0,.index 1,.loose 3]
#guard ({points := #[⟨0/0,0⟩,⟨1,0⟩,⟨0,1⟩], tris := #[(0,1,2)]} : Shape).issues matches .point 0 :: _
-- A turn keeps the area. A mirror image turns it over.
private def unit : Shape := .grid ⟨0,0⟩ ⟨1,1⟩
#guard let s := unit.strain (unit.map (·.turn 77)); near s.area 1 && near s.stretch 1
#guard let s := unit.strain (unit.map fun p => ⟨-2*p.x,p.y⟩); near s.area (-2) && near s.stretch 2

/-! ## The grid over a picture -/
private def cover (p : Picture) : Cover := p.cover 5
private def scene : Picture := #[box "back" 0 0 100 100,box "front" 40 40 60 60]
#guard near ((scene.cover 5).cells.countP (· == 3)).toFloat 16 && (scene.cover 5).cells.size == 441
-- A place inside of a triangle that runs with the clock counts too.
#guard (cover #[{name := "x", shape := {points := #[⟨0,0⟩,⟨0,50⟩,⟨50,0⟩], tris := #[(0,1,2)]}}]).at_ ⟨10,10⟩ == 1
#guard (cover #[]).cells.size == 0
-- A clipped layer ends at its clip layer, and a missing clip layer hides it.
private def iris (clip : String) : Picture := #[box "white" 0 0 50 50,{box "iris" 30 0 90 50 with clip := [clip]}]
#guard ((iris "white").cover 5).at_ ⟨70,20⟩ == 0 && ((iris "white").cover 5).at_ ⟨42,22⟩ == 3 && ((iris "lost").cover 5).at_ ⟨42,22⟩ == 1

/-! ## Rules -/
private def broken (r : Rule) (p : Picture) : Bool := (r.broken? p (p.cover 5)).isSome
private def joint (gap : Float) : Picture := #[box "upper" 0 0 50 20,box "lower" (50+gap) 0 100 20,box "elbow" 40 0 (60+gap) 20 false]
#guard !broken (.covered "elbow") (joint 0) && broken (.covered "elbow") (joint 10)
-- Another layer behind the gap closes it, unless the rule names the limb.
private def body : Picture := #[box "body" 0 (-50) 100 50] ++ joint 10
#guard !broken (.covered "elbow") body && broken (.covered "elbow" ["upper","lower"]) body
#guard !broken (.shown "front" ["front"]) scene && broken (.shown "back" ["back"]) scene
#guard !broken (.within "front" "back") scene && broken (.within "back" "front") scene
#guard broken (.apart "front" "back") scene && !broken (.apart "upper" "lower") (joint 10)
#guard !broken (.before "front" "back") scene && broken (.before "back" "front") scene
#guard !broken (.before "back" "front") (scene.map fun q => if q.name == "front" then {q with shown := 0} else q)

/-! ## Openings -/
private def ring (w : Float) : Picture := #[box "a" 0 0 100 20,box "b" 0 80 100 100,box "c" 0 0 20 100,box "d" (100-w) 0 100 100]
#guard ((ring 20).cover 5).holes.map (·.2) == [144] && (cover ((ring 20).map fun q => if q.name == "d" then {q with shown := 0.2} else q)).holes == []

/-! ## Audit -/
private def demands : Demands := {step := 5, rules := [.covered "elbow"]}
#guard Picture.audit (joint 0) [("bent",joint 1)] demands == []
#guard Picture.audit (joint 0) [("bent",joint 1),("open",joint 10),("wide",joint 20)] demands matches [("open",.breaks (.covered "elbow" []) _)]
#guard Picture.audit scene [] {demands with rules := [.before "front" "hat"]} == [("rest",.unknown (.before "front" "hat") "hat")]
private def flipped : Picture := scene.map fun q => if q.name == "front" then {q with shape := q.shape.map fun p => ⟨p.x,80-p.y⟩} else q
#guard match Picture.audit scene [("flip",flipped)] {step := 5} with | [("flip",.shrinks "front" _ s)] => near s (-1) | _ => false
#guard Picture.audit scene [("nan",scene.map fun q => {q with shape := q.shape.map fun _ => ⟨0/0,0⟩})] {step := 5} matches ("nan",.shrinks "back" ..) :: _
#guard Picture.audit scene [("less",scene.map fun q => {q with shape := .grid ⟨0,0⟩ ⟨1,1⟩ 2 1})] {step := 5} matches [("less",.differs "back"),("less",.differs "front")]
#guard Picture.audit ((ring 20).map fun q => if q.name == "d" then {q with shape := .grid ⟨20,20⟩ ⟨80,80⟩} else q) [("open",ring 20)] {step := 5, least := 0.01, most := 9} matches [("open",.hole _ 144)]

/-! ## Work order -/
-- The front layer moves by 20 pixels, so the back layer needs 20 pixels of paint under it. It has 50.
private def cards (x : Float) : Picture := #[box "face" 0 0 100 100,box "hair" (50+x) 0 150 100]
private def margin (poses : List Picture) (name : String) : Margin := ((margins (cards 0) poses 5).find? (·.layer == name)).getD default
#guard let m := margin [cards 20] "face"; near m.need 20 && near m.painted 50 && m.ends == [] && !m.inside
#guard near (margin [] "face").need 0 && (margin [cards 40] "face").ends == [] && (margin [cards 65] "face").ends.length == 3 && (margin [cards 65] "face").ends.all (·.x == 100)
#guard (margins #[box "tongue" 40 40 60 60,box "lips" 0 0 100 100] [] 5).head?.any (·.inside)
-- A layer that never moves against its neighbor can be one picture with it.
private def three (x : Float) : Picture := #[box "face" 0 0 100 100,box "nose" 40 40 60 60,box "brow" (20+x) 70 60 80]
#guard joinable (three 0) [three 10] 5 1 == [("face","nose")] && joinable (three 0) [three 0.5] 5 1 == [("face","nose"),("face","brow")]

/-! ## Cost -/
private def parts : Picture := #[box "a" 0 0 10 10,{box "b" 0 0 10 10 with clip := ["a"]},{box "c" 0 0 10 10 with clip := ["a"]},box "d" 0 0 10 10,box "mark" 0 0 9 9 false]
#guard parts.cost 0 == {layers := 4, points := 16, tris := 8, draws := 3, masks := 1, pages := 1, texture := 400}
private def budget : Budget := {points := 16, draws := 3, masks := 1, side := 20, fill := 1}
#guard budget.over (parts.cost 0) == [] && budget.over (parts.cost 1) == ["texture"] && {budget with points := 15, draws := 2, masks := 0}.over (parts.cost 0) == ["points","draws","masks"]
#guard near ((scene.cover 5).change (scene.cover 5)) 0 && near ((cover #[box "a" 0 0 100 100]).change (cover #[box "a" 0 0 100 150])) 0.5
end GamelibTest.PuppetPicture
