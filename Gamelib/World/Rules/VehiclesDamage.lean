import Gamelib.World.Rules.VehiclesTools

/-! Crashes, loads and parts that break. Each thing can take part: a car, a wing, a door or a person.

* `impacts` hits both bodies of a hard touch. The harm comes from the side of the touch, so a guard toward it helps. The stat `brittle` is the points for each m/s above the stat `tough`. The hit has
  the kind `crash`.
* `strain` hits a body that bears too much: an acceleration above the stat `gees`, in multiples of 9.8 m/s², or air at a speed above the stat `never` in m/s, counted for air at sea level. The mark
  `load` tells the present acceleration.
* `breakage` gives a thing parts with a meter `part:NAME` from 1 to 0. A touch or a hit near a part harms it, and a broken part lowers a stat or opens a hole in a room. The order `mend` with the
  name of the part repairs it by the stat `mending` in a second. -/

namespace Gamelib.World.Rules.Vehicles
open Blockout (Vec)

/-- Harm by hard touches. A touch counts once, at the tick in which it begins. -/
def impacts : Rule Unit := .of "impacts" fun w =>
  w.touches.flatMap fun c =>
    let harm (i o : Id) : Array Change :=
      let k := w.stat i "brittle"
      let over := c.speed - w.stat i "tough"
      if k ≤ 0 || over ≤ 0 || !((w.things[i]?).any (·.solid)) || !((w.things[o]?).any (·.solid)) then #[]
          else #[.hit {source := some o,target := i,amount := k*over,kind := "crash",at_ := c.at_,origin := some ((w.things[o]?).elim c.at_ (fun t => if 0 < t.mass then t.at_ else c.at_))}]
    harm c.a c.b ++ harm c.b c.a

/-- Harm by acceleration and by the pressure of the air. `harm` is the points for each second and each part above the limit. The memory holds the last velocities. -/
def strain (harm : Float := 100) : Rule (List (Id × Vec)) := .keep "strain" (fun _ => []) fun w old => Id.run do
  let mut out := #[]
  let mut next := []
  let air := media w
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone then continue
    let (gees,never) := (t.base "gees",t.base "never")
    if gees ≤ 0 && never ≤ 0 then continue
    next := (i,t.velocity) :: next
    let some (_,v) := old.find? (·.1 == i) | continue
    let load := ((t.velocity - v).scale (1/w.tick) + (-(w.pull t.at_))).length/9.8
    out := out.push (.mark {who := i,stat := "load",plus := load})
    if 0 < gees && gees < load then out := out.push (.hit {target := i,amount := harm*(load/gees - 1)*w.tick,kind := "strain",at_ := t.at_})
    if 0 < never then
      let m := air t.at_
      let speed := (t.velocity - m.flow).length*(m.density/1.225).sqrt
      if never < speed then out := out.push (.hit {target := i,amount := harm*(speed/never - 1)*w.tick,kind := "strain",at_ := t.at_})
  return (out,next)

/-- A part that can break. All things whose stat `stat` is above zero have it. `at_` is its place in the axes of the body, and harm within `reach` meters counts. A touch takes `crash` for each m/s
above `soft`, and a hit takes `hurt` for each point. `slows` lists stats with the factor that is left when the part is broken. `room` names a room of a hull, and each harm of one tears `tears`
square meters into it. -/
structure Piece where
  stat : String
  name : String
  at_ : Vec := {}
  reach : Float := 1
  soft : Float := 3
  crash : Float := 0.1
  hurt : Float := 0.02
  slows : List (String × Float) := []
  room : String := ""
  tears : Float := 0
  deriving Repr, BEq, Inhabited

def breakage (pieces : List Piece) : Rule Unit := .of "breakage" fun w => Id.run do
  let mut out := #[]
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone then continue
    for p in pieces do
      if t.base p.stat ≤ 0 then continue
      let name := "part:" ++ p.name
      let some m := t.meter? name | out := out.push (.meter i name (some ⟨1,1,0⟩)); continue
      for (stat,least) in p.slows do if m.value < 1 then out := out.push (.mark {who := i,stat,times := least + (1-least)*m.value})
      let at_ := t.frame.toWorld p.at_
      let near (q : Vec) : Bool := (q - at_).length ≤ p.reach
      let mut harm := 0
      for c in w.touches do
        if (c.a == i || c.b == i) && p.soft < c.speed && near c.at_ then harm := harm + p.crash*(c.speed - p.soft)
      for k in w.hits do if k.target == i && k.kind != "crash" && near k.at_ then harm := harm + p.hurt*k.amount
      if 0 < harm then
        out := out.push (.fill i name (-harm))
        if p.room != "" then out := out.push (.fill i ("hole:" ++ p.room) (harm*p.tears))
      else if m.value < 1 && (w.order? i "mend").any (·.what == p.name) then out := out.push (.fill i name (w.stat i "mending" 0.02*w.tick))
  return out

end Gamelib.World.Rules.Vehicles
