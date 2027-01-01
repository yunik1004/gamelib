import Gamelib.World.Basic

/-! Describe solids in meters. Each function gives a `World.Thing` without mass, so a list of them is a part of a world. Give a thing a `drive` if it moves on its own, a `mass` if forces move it, and
stats and facts for the rules, for example `{Solid.box "gate" at_ size with stats := [("door",1)]}`. -/

namespace Gamelib.Blockout.Solid
open World (Thing Part)

/-- A solid around its middle point. `turns` lists rotations in degrees around the axes of the world through the middle, in order. `grip` is one on normal ground and near zero on ice. `bounce` is the
part of the speed that it gives back. `belt` is the speed of a conveyor along the axes of the solid. -/
def of (name : String) (shape : Shape) (at_ : Vec) (turns : List (Vec × Float) := []) (grip : Float := 1) (bounce : Float := 0) (belt : Vec := {}) : Thing :=
  {name, parts := #[{shape,grip,bounce,belt}], frame := turns.foldl (fun f (axis,angle) => f.turn at_ axis angle) {at_}}

/-- A box around its middle point. -/
def box (name : String) (at_ size : Vec) : Thing := of name (.box size) at_

/-- A box from its ends along the three axes. Without heights it is a floor of one meter whose top lies at zero. -/
def slab (name : String) (x0 x1 y0 y1 : Float) (z0 : Float := -1) (z1 : Float := 0) : Thing :=
  box name ⟨(x0+x1)/2,(y0+y1)/2,(z0+z1)/2⟩ ⟨x1-x0,y1-y0,z1-z0⟩

/-- Many boxes that never move apart, as one thing with one name. Give each box its middle and its size. One thing is faster for the rules than many. -/
def group (name : String) (boxes : List (Vec × Vec)) : Thing :=
  let low := boxes.foldl (fun (m : Vec) (p,s) => ⟨min m.x (p.x-s.x/2),min m.y (p.y-s.y/2),min m.z (p.z-s.z/2)⟩) ⟨1e18,1e18,1e18⟩
  let high := boxes.foldl (fun (m : Vec) (p,s) => ⟨max m.x (p.x+s.x/2),max m.y (p.y+s.y/2),max m.z (p.z+s.z/2)⟩) ⟨-1e18,-1e18,-1e18⟩
  let at_ : Vec := if boxes.isEmpty then {} else (low + high).scale 0.5
  {name, parts := (boxes.map fun (p,s) => ({shape := .box s,frame := {at_ := p - at_}} : Part)).toArray, frame := {at_}}

/-- Problems in the numbers of the solids. -/
inductive Issue where
  /-- A size is not positive, or a number of the size or the place is not finite. -/
  | badShape (name : String)
  /-- An axis has no length, a period is not positive, a path has no stops, or a number is not finite. A thing with a mass cannot have a drive. -/
  | badDrive (name : String)
  | sameName (name : String)
  deriving Repr, BEq

private def pos (x : Float) : Bool := 0 < x && x.isFinite
private def real (v : Vec) : Bool := (v.x + v.y + v.z).isFinite

private def sound : Shape → Bool
  | .box s => pos s.x && pos s.y && pos s.z
  | .cylinder r h => pos r && pos h
  | .capsule r h => pos r && 2*r ≤ h && h.isFinite
  | .ball r => pos r
  | .hills c h => pos c && 2 ≤ h.size && h.all fun row => row.size == (h[0]?.map (·.size)).getD 0 && 2 ≤ row.size

private def drives (t : Thing) : Bool := match t.drive with
  | .still => true
  | .turn a rate p f => t.mass ≤ 0 && real a && 1e-6 < a.length && real p && (rate + f).isFinite
  | .swing a x time p f => t.mass ≤ 0 && real a && 1e-6 < a.length && pos time && real p && (x + f).isFinite
  | .path stops time f => t.mass ≤ 0 && 0 < stops.size && pos time && stops.all real && f.isFinite

def issues (l : List Thing) : List Issue :=
  (l.flatMap fun t => (if t.parts.all (fun p => sound p.shape && real p.frame.at_ && real p.belt && (p.grip + p.bounce + p.damp).isFinite) && real t.frame.at_ && t.mass.isFinite then [] else
    [.badShape t.name]) ++ if drives t then [] else [.badDrive t.name]) ++
  let names := l.map (·.name)
  (names.eraseDups.filter fun n => 1 < names.count n).map .sameName

end Gamelib.Blockout.Solid
