import Gamelib.World.Rule

/-! Water and air lift, slow down and carry every body, from a swimmer to a ship. The rule needs only the areas of the world and the shapes of the bodies.

Each part of a body counts at nine columns, so a tilted hull rights itself or turns over. The body is as heavy as its mass says: a hollow hull with a small mass swims. Goods do not count.
Stats: `swim` is the speed of a swimmer, in meters per second. The orders `go` and `rise` swim. The stat `hull` is the part of the volume that keeps water out, one without it.
`drag` is a factor on the drag, one without it, and `sleek` is a further factor for the motion along the first axis of the body, for example 0.05 for a ship. -/

namespace Gamelib.World.Rules
open Blockout (Vec Shape Frame)

/-- The half sizes of a box around a shape. -/
private def halves : Shape → Vec
  | .box s => s.scale 0.5
  | .cylinder r h | .capsule r h => ⟨r,r,h/2⟩
  | .ball r => ⟨r,r,r⟩
  | .hills .. => {}

namespace Vehicles

/-- The part of a body that lies in an area, from 0 to 1. -/
def soaked (w : World) (a : Area) (t : Thing) : Float :=
  let h := (halves ((t.parts[0]?.map (·.shape)).getD (.ball 0.01))).z + t.legs/2
  let z := a.surface w.gravity w.time t.at_
  if (t.at_.x - a.at_.x).abs ≤ a.size.x/2 && (t.at_.y - a.at_.y).abs ≤ a.size.y/2 && a.at_.z - a.size.z/2 ≤ t.at_.z + h then
    max 0 (min 1 ((z - (t.at_.z - h))/(2*h))) else 0

end Vehicles

def fluid : Rule Unit := .each "fluid" (fun t => 0 < t.mass && t.on.isNone && !t.parts.isEmpty) fun w i t => Id.run do
  let mut out := #[]
  let (rough,sleek) := (w.stat i "drag" 1,w.stat i "sleek" 1)
  for a in w.areas do
    if a.density ≤ 0 && a.drag ≤ 0 then continue
    if (t.at_.x - a.at_.x).abs > a.size.x/2 + t.reach || (t.at_.y - a.at_.y).abs > a.size.y/2 + t.reach || t.at_.z + t.reach < a.at_.z - a.size.z/2 then continue
    for p in t.parts do
      let f := p.place t
      let h := halves p.shape
      let part := volume p.shape*w.stat i "hull" 1/9
      -- The half height of the part along the up axis.
      let tall := (f.ex.z*h.x).abs + (f.ey.z*h.y).abs + (f.ez.z*h.z).abs
      for x in [-1,0,1] do
        for y in [-1,0,1] do
          let c := f.toWorld ⟨x*h.x*0.67,y*h.y*0.67,0⟩
          if (c.x - a.at_.x).abs > a.size.x/2 || (c.y - a.at_.y).abs > a.size.y/2 then continue
          let low := max (c.z - tall) (a.at_.z - a.size.z/2)
          let deep := max 0 (min 1 ((a.surface w.gravity w.time c - low)/max 1e-6 (2*tall)))
          if deep ≤ 0 then continue
          let wet := part*deep*a.density
          let lift := (w.pull c).scale (-wet)
          let slip := a.flow - t.speedAt c
          let slip := if sleek == 1 then slip else slip - t.frame.ex.scale ((1 - sleek)*slip.dot t.frame.ex)
          -- The drag cannot turn a speed around within one tick.
          let k := min (rough*a.drag*(1 + slip.length)*wet) (0.5*t.mass/w.tick/9)
          out := out.push (.push i (lift + slip.scale k) (some {c with z := low + deep*tall}))
    let wet := Vehicles.soaked w a t
    if 0.3 < wet && 0 < w.stat i "swim" then
      let go : Vec := ((w.order? i "go").map (·.aim)).getD ({} : Vec)
      let rise : Float := ((w.order? i "rise").map (·.amount)).getD 0
      let want : Vec := (⟨go.x,go.y,rise⟩ : Vec)
      let n := want.length
      if 0.01 < n then
        -- At the surface a swimmer does not rise any more.
        let want := (want.scale ((w.stat i "swim")/max 1 n) + a.flow) - t.velocity
        let want := if wet < 0.8 && 0 < want.z then want.flat else want
        out := out.push (.push i (want.scale (min 8 (1/w.tick)*t.mass)))
  return out

end Gamelib.World.Rules
