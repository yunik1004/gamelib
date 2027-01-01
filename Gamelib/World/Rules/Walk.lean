import Gamelib.World.Rule

/-! Walk, jump and climb by orders.

* `go` walks in the direction `aim`. Its length, up to one, is the part of the full speed.
* `jump` jumps from a support. `climb` goes up or down at a thing with the stat `ladder`.

Stats: `walk` in meters per second, `haste` in meters per second squared (40 without it), `air` as the part of `haste` in the air (0.2), `jump` as the speed upward, `grip` as a factor.
A rider moves with what carries them. Without a `go` order a walking body stops. -/

namespace Gamelib.World.Rules
open Blockout (Vec)

/-- The wanted direction of an order along the ground, at most one meter long. -/
def want (w : World) (i : Id) (up : Vec) : Vec := match w.order? i "go" with
  | some o => let a := level up o.aim; let n := a.length; if 1 < n then a.scale (1/n) else a
  | none => {}

private def pace_ (w : World) (i : Id) (t : Thing) (up want ground : Vec) : Array Change :=
  let most : Float := w.stat i "haste" 40*(w.tick*w.pace i)*(if t.support.isSome then w.stat i "grip" 1 else w.stat i "air" 0.2)
  let way : Vec := want.scale (w.stat i "walk") + level up (ground - t.velocity)
  let n := way.length
  -- In the air nobody brakes without an order.
  if n < 1e-9 || t.support.isNone && want.length < 0.01 then #[] else #[.kick i (if n ≤ most then way else way.scale (most/n))]

private def jump_ (w : World) (i : Id) (t : Thing) (up ground : Vec) : Array Change :=
  let v := w.stat i "jump"
  if t.support.isSome && 0 < v && (w.order? i "jump").isSome then
    #[.kick i (up.scale (v + (ground - t.velocity).dot up)),.event {kind := "jump",who := some i,at_ := t.at_}] else #[]

private def climb_ (w : World) (i : Id) (t : Thing) (up : Vec) : Array Change := match w.order? i "climb" with
  | none => #[]
  | some o =>
    let at_ := w.touches.any fun c => c.a == i && 0 < w.stat c.b "ladder" || c.b == i && 0 < w.stat c.a "ladder"
    if at_ then #[.kick i (up.scale (o.aim.z*w.stat i "climb" 2 - t.velocity.dot up + (w.pull t.at_).length*w.tick*w.pace i))] ++ (if 0 < o.aim.z then #[.mark {who := i,stat := "loose",plus := 1}] else #[]) else #[]

def walk : Rule Unit := .each "walk" (fun t => 0 < t.legs && 0 < t.mass && t.on.isNone) fun w i t =>
  let up := w.up t.at_
  let want := want w i up
  let ground : Vec := match t.support with | some s => s.velocity | none => {}
  let turn : Array Change := if want.length < 0.01 then #[] else #[.face i (World.heading up want)]
  pace_ w i t up want ground ++ turn ++ jump_ w i t up ground ++ climb_ w i t up

end Gamelib.World.Rules
