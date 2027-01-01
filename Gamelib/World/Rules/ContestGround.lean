import Gamelib.World.Rule

/-! Play on ground that moves, turns, or lies on the side of a planet. `upon mark r` runs the rules `r` as if the thing `mark` were at rest at the origin with its
up direction along the third axis, and
carries their changes back into the world. So a judge, its zones and its computer players need to know nothing of ships and planets, and the forecast of a ball stays right on a ship that turns slowly.

Put `mark` on the ground with `on`, for example the middle of the field, and the zones too, as things that are not solid. The laws and the rule `walk` already know planets and stay outside.

Limits: in the frame of the mark the ground is flat and the pull has the same direction everywhere. So the field must be small beside the planet: at `d` meters from the mark the real ground lies about
`d*d/(2*radius)` meters lower. The frame feels no centrifugal force. Areas become upright boxes around their turned boxes, so use them for air and water, and not for lines on a planet. -/

namespace Gamelib.World.Rules.Contest
open Blockout (Vec Frame)

/-- The frame of a mark: its place, its first axis along the ground, and up. -/
def groundOf (w : World) (t : Thing) : Frame :=
  let up := w.up t.at_
  let along := level up t.frame.ex
  let ex := (if along.length < 0.1 then level up t.frame.ey else along).unit
  ⟨t.at_,ex,up.cross ex,up⟩

private def into (f g : Frame) : Frame := ⟨f.toLocal g.at_,f.dirLocal g.ex,f.dirLocal g.ey,f.dirLocal g.ez⟩
private def outOf (f g : Frame) : Frame := ⟨f.toWorld g.at_,f.dir g.ex,f.dir g.ey,f.dir g.ez⟩

/-- The world as somebody sees it who stands at the mark `t`. -/
def seenFrom (w : World) (t : Thing) : World :=
  let f := groundOf w t
  let size (s : Vec) : Vec :=
    let g (k : Vec) : Float := k.x.abs*s.x + k.y.abs*s.y + k.z.abs*s.z
    ⟨g f.ex,g f.ey,g f.ez⟩
  {w with
    gravity := (w.pull t.at_).length,wells := []
    things := w.things.map fun u => {u with
      frame := into f u.frame,start := into f u.start,velocity := f.dirLocal (u.velocity - t.speedAt u.at_),spin := f.dirLocal (u.spin - t.spin)
      support := u.support.map fun s => {s with normal := f.dirLocal s.normal,velocity := f.dirLocal (s.velocity - t.speedAt u.at_)}}
    areas := w.areas.map fun a => {a with at_ := f.toLocal a.at_,size := size a.size,flow := f.dirLocal (a.flow - t.speedAt t.at_)}
    orders := w.orders.map fun o => {o with aim := f.dirLocal o.aim}
    events := w.events.map fun e => {e with at_ := f.toLocal e.at_}
    touches := w.touches.map fun c => {c with at_ := f.toLocal c.at_,normal := f.dirLocal c.normal}
    hits := w.hits.map fun h => {h with at_ := f.toLocal h.at_,push := f.dirLocal h.push,origin := h.origin.map f.toLocal}
    threats := w.threats.map fun h => {h with at_ := f.toLocal h.at_,velocity := f.dirLocal (h.velocity - t.speedAt h.at_)}}

/-- A change of somebody at the mark, in the axes of the world. -/
partial def carriedBack (w : World) (t : Thing) (c : Change) : Array Change :=
  let f := groundOf w t
  match c with
  | .push i v p => #[.push i (f.dir v) (p.map f.toWorld)]
  | .kick i v => #[.kick i (f.dir v)]
  | .place i g =>
    let g := outOf f g
    let v := t.speedAt g.at_
    -- A thing that somebody puts on moving ground moves with it.
    if v.length < 1e-6 then #[.place i g] else #[.place i g,.kick i v]
  | .face i a => let up := f.ez; #[.face i (heading up (f.dir (Vec.heading a)))]
  | .order o => #[.order {o with aim := f.dir o.aim}]
  | .hit h => #[.hit {h with at_ := f.toWorld h.at_,push := f.dir h.push,origin := h.origin.map f.toWorld}]
  | .threat h => let p := f.toWorld h.at_; #[.threat {h with at_ := p,velocity := f.dir h.velocity + t.speedAt p}]
  | .event e => #[.event {e with at_ := f.toWorld e.at_}]
  | .spawn u => let g := outOf f u.frame; #[.spawn {u with frame := g,velocity := f.dir u.velocity + t.speedAt g.at_,spin := f.dir u.spin + t.spin}]
  | .pay l after => #[.pay l (after.flatMap (carriedBack w t))]
  | .later s c => (carriedBack w t c).map (.later s)
  | c => #[c]

/-- Run rules on the ground of the thing with the name `mark`. Without this thing they see the world as it is. -/
def upon (mark : String) (r : Rule σ) : Rule σ :=
  let see (w : World) : World := match (w.find? mark).bind w.thing? with | some t => seenFrom w t | none => w
  ⟨fun w => r.start (see w),fun w s => match (w.find? mark).bind w.thing? with
    | none => r.act w s
    | some t => let (l,s) := r.act (seenFrom w t) s; (l.map fun (n,c) => (n,c.flatMap (carriedBack w t)),s)⟩

end Gamelib.World.Rules.Contest
