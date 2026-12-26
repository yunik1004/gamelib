import Gamelib.Presentation.Puppet.Model

/-! Key forms, deformers and a small puppet with parameters. -/
namespace GamelibTest.PuppetModel
open Gamelib Puppet

private def near (a b : Float) (by_ : Float := 1e-6) : Bool := (a-b).abs < by_
#guard exact 0.75 == 3/4 && exact (-6) == -6 && exact 0 == 0 && exact (2^60) == 2^60 && exact (1/3) != 1/3 && 0 < exact 5e-324

/-! ## Forms -/
private def square : Shape := .grid ⟨0,0⟩ ⟨10,10⟩
private def wide (x y : Float) : Array Pt := square.points.map fun (p : Pt) => ⟨p.x*(1+x),p.y*(1+y)⟩
private def both : Keyed := .across "a" [-1,0,1] "b" [0,1] fun a b => wide (a/2) b
private def read (a b : Float) (n : String) : Float := if n == "a" then a else b
#guard near ((both.at_ (read 0.5 0.5)).getD 3 default).x 12.5 && near ((both.at_ (read 0.5 0.5)).getD 3 default).y 15
-- The last form holds beyond the last key.
#guard both.at_ (read 7 9) == both.at_ (read 1 1) && both.at_ (read (-1) 0) == wide (-0.5) 0
#guard both.issues square 0.5 2 == []
#guard both.issues square 0.6 2 matches [.shrinks 0 _ _ _]
#guard both.issues square 0.5 1.9 matches [.stretches ..,.stretches ..]
-- A missing corner is an issue. Without it the point takes the sum of the two single changes.
#guard (both.without 2 1).issues square 0.5 2 == [.corner 1 1] && (both.without 2 1).at_ (read 1 1) == wide 0.5 1
#guard (Keyed.along "a" [0,0] fun _ => square.points).broken == [.axes] && {both with forms := both.forms.pop}.broken == [.size 5]
#guard (Keyed.along "a" [0,1] fun a => if a == 1 then #[⟨0,0⟩] else square.points).broken == [.size 1]

/-! Half a turn between two keys. Both forms are good, but every blend in the middle collapses. -/
private def spin (keys : List Float) : Keyed := .along "a" keys fun a => square.points.map (·.turn (180*a))
#guard (spin [0,1]).issues square 0.5 2 matches [.shrinks 0 _ _ _]
#guard match (spin [0,1]).issues square 0.5 2 with | [.shrinks _ x _ s] => s < 0.5 && 0 < x && x < 1 | _ => false
#guard (spin [0,0.25,0.5,0.75,1]).issues square 0.45 2 == []
-- The corner of two turns flips, although each axis alone is good.
private def fold : Keyed := .across "a" [0,1] "b" [0,1] fun a b => square.points.map fun (p : Pt) => ⟨p.x*(1-0.6*(a+b)),p.y⟩
#guard match fold.issues square 0.3 2 with | [.shrinks _ x y s] => x+y > 1 && s < 0.3 | _ => false

/-! ## A puppet -/
private def head : Deformer := {name := "head", bend := .turn ⟨5,0⟩ (.along "roll" [-1,1] fun r => #[⟨0,0⟩,⟨20*r,0⟩])}
private def swell : Deformer := {name := "swell", parent := some "head", bend := .warp ⟨-5,-5⟩ ⟨15,15⟩ 2 2 (.along "breath" [0,1] fun b => (Bend.net ⟨-5,-5⟩ ⟨15,15⟩ 2 2).map fun p => ⟨p.x,p.y*(1+0.2*b)⟩)}
private def cheek : Layer := .of "cheek" (some "swell") square
private def lid : Layer := {name := "lid", parent := some "head", tris := square.tris, form := .along "eye" [0,1] fun e => square.points.map fun (p : Pt) => ⟨p.x,p.y*(0.5+0.5*e)⟩, look := some (.along "eye" [0,1] fun e => #[⟨1-e/2,0⟩])}
private def params : List Param := [{name := "roll"},{name := "breath", low := 0},{name := "eye", low := 0, rest := 1}]
private def model : Model := {params, deformers := [head,swell], layers := [cheek,lid]}
private def demands : Demands := {step := 1}
#guard model.issues demands == []
-- The child takes its own bend first. Then the head turns the result around its pivot.
#guard let p := ((model.pose [("roll",1),("breath",1)])[0]!).shape.corner 3
  let q := (⟨5,0⟩ : Pt) + (⟨5,12⟩ : Pt).turn 20
  near p.x q.x && near p.y q.y
#guard near ((model.pose [("eye",0.5)])[1]!).shown 0.75 && (model.pose []).map (·.shape) == #[square,square]
#guard near (model.effect (params.getD 1 default)) 2 && model.cost.2 == (3,7)
#guard model.audit demands 50 == []
#guard model.audit {demands with least := 0.55} 50 matches [(_,.shrinks "lid" _ _)]

/-! ## Issues of the data -/
private def one (l : List Model.Issue) (f : Model.Issue) : Bool := l == [f]
#guard one ({model with params := params ++ [({name := "ear"} : Param)]}.issues demands) (.idle "ear")
#guard one ({model with params := params ++ [({name := "ear"} : Param)], layers := [cheek,lid,{cheek with name := "ear", form := .along "ear" [-1,1] fun e => square.points.map fun (p : Pt) => ⟨p.x+e/10,p.y⟩}]}.issues demands) (.weak "ear")
#guard one ({model with layers := [cheek,{lid with parent := some "hat"}]}.issues demands) (.unknown "lid" "hat")
#guard one ({model with layers := [cheek,{lid with clip := ["hat"]}]}.issues demands) (.unknown "lid" "hat")
#guard one ({model with layers := [cheek,lid,lid]}.issues demands) (.twice "lid")
#guard one ({model with deformers := [head,swell,{head with name := "jaw"}]}.issues demands) (.empty "jaw")
-- A parent after its child counts as missing.
#guard ({model with deformers := [swell,head]}.issues demands) == [.unknown "swell" "head"]
#guard one ({model with layers := [{cheek with form := .still (square.points.map fun (p : Pt) => ⟨p.x+9,p.y⟩)},lid]}.issues demands) (.outside "cheek" "swell")
-- The range of the parameter and the keys do not agree.
private def ranged (low high : Float) (cyclic : Bool := false) : Model := {model with params := [{name := "roll", low, high, cyclic},{name := "breath", low := 0},{name := "eye", low := 0, rest := 1}]}
#guard (ranged (-2) 1).issues demands == [.frozen "head" "roll" (-2)] && (ranged (-0.5) 1).issues demands == [.unreached "head" "roll" (-1)]
#guard (ranged (-1) 1 true).issues demands matches [.seam "head" "roll" _]
#guard ((ranged 1 1).issues demands).take 1 == [.range "roll"]
-- A grid that folds.
private def folded : Deformer := {swell with bend := .warp ⟨-5,-5⟩ ⟨15,15⟩ 2 2 (.along "breath" [0,1] fun b => (Bend.net ⟨-5,-5⟩ ⟨15,15⟩ 2 2).map fun p => if p.x == 5 then ⟨5+14*b,p.y⟩ else p)}
#guard ({model with deformers := [head,folded]}.issues demands).any (· matches .form "swell" (.shrinks ..))
-- The order at some value of a parameter.
private def turned : Model := {model with layers := [{cheek with look := some (.along "roll" [-1,0,1] fun r => #[⟨1,if r == 1 then 1.5 else 0⟩])},lid]}
#guard (turned.pose []).map (·.name) == #["cheek","lid"] && (turned.pose [("roll",1)]).map (·.name) == #["lid","cheek"]
#guard turned.audit {demands with rules := [.before "lid" "cheek"]} 0 matches [(_,.breaks (.before "lid" "cheek") _)]
-- A lid that rests nearly closed fails against the pose at rest and passes against its drawing.
private def closed (paper : Option (Array Pt)) : Model := {model with params := [{name := "roll"},{name := "breath", low := 0},{name := "eye", low := 0}], layers := [cheek,{lid with form := .along "eye" [0,1] fun e => square.points.map fun p => ⟨p.x,p.y*(0.4+0.6*e)⟩, paper}]}
#guard ((closed none).issues demands).any (· matches .form "lid" (.stretches ..)) && ((closed none).audit demands 0).any (·.2 matches .stretches "lid" _)
#guard (closed (some square.points)).issues demands == [] && (closed (some square.points)).audit demands 20 == []
-- Each parameter alone, each pair at four corners and the mixed poses.
#guard (model.samples 7).length == 3*3 + 3*4 + 7
-- The first parameter of the first mixed pose depends on the seed. Seeds next to each other also give its low end, its high end and its rest.
#guard (let all := (List.range 200).map fun s => ((model.samples 1 s).getLastD default).2.headD default
  let p := model.params.headD default
  [p.low,p.high,p.rest].all fun x => all.any fun (q : String × Float) => q.2 == x)
end GamelibTest.PuppetModel
