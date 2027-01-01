import Gamelib.Interaction.BodyPlay.Comfort
import Gamelib.Space.Viewpoint
import Gamelib.World.Show.Watch

/-! The discomfort of a player with a headset, from the camera movement of a recorded run. Other engines ask the designer for the speeds of each scene. Here the camera itself gives them: its speed,
the changes of the speed, its turns, its shaking and its jumps. `BodyPlay.Comfort` then follows a person through these scenes.

What the body of the player does counts nothing. Give the movement of the real head, in meters from its place at the start and in degrees of its real heading, so that only the rest stays.

Limits: the numbers of `BodyPlay.Comfort` are estimates, and no result shows that a person feels well. -/

namespace Gamelib.World.Show
open Blockout (Vec)

/-- The real head of the player at a time: its place and its heading. -/
structure Head where
  at_ : Vec := {}
  heading : Float := 0
  deriving Repr, BEq, Inhabited

private def whole (x : Float) : Nat := if x.isFinite && 0 < x then x.round.toUInt64.toNat else 0

/-- Cut a run into scenes of `every` seconds. `hop` is a way in meters within one tick that counts as a jump of the view and not as a speed, and `snap` is the same for a turn in degrees. A jump
counts as one jump and gives no speed. `base` holds what the camera does not know: the field, the time of one picture, a cabin and the time for reading. -/
def scenes (views : Array (Float × Viewpoint)) (base : BodyPlay.Scene := {name := "scene",seconds := 0}) (head : Float → Head := fun _ => {}) (every : Float := 10) (hop : Float := 0.5)
    (snap : Float := 10) : List BodyPlay.Scene := Id.run do
  let wrap (x : Float) : Float := x - 360*((x + 180)/360).floor
  let heading (v : Viewpoint) : Float := let d := v.aim - v.at_; Angle.degrees (d.y.atan2 d.x)
  let mut out := #[]
  -- Time, time with movement, way, change of the speed, turn, change of the speed upward, jumps.
  let mut s : Float × Float × Float × Float × Float × Float × Nat := (0,0,0,0,0,0,0)
  let mut old : Vec := {}
  let close (s : Float × Float × Float × Float × Float × Float × Nat) (k : Nat) : BodyPlay.Scene :=
    let (t,busy,way,push,turn,sway,jumps) := s
    let b := max 1e-6 busy
    {base with
      name := s!"{base.name} {k}"
      seconds := whole t
      speed := whole (1000*way/b)
      push := whole (1000*push/b)
      turn := whole (turn/b)
      sway := whole (1000*sway/b)
      moves := min 1000 (whole (1000*busy/max 1e-6 t))
      snaps := whole (60*jumps.real/max 1e-6 t)
      rest := busy < 1e-6 && jumps == 0 && base.reads == 0}
  for k in [1:views.size] do
    let some (t0,a) := views[k-1]? | continue
    let some (t1,b) := views[k]? | continue
    let dt := max 1e-6 (t1 - t0)
    let (h0,h1) := (head t0,head t1)
    let go := (b.at_ - a.at_) - (h1.at_ - h0.at_)
    let veer := (wrap (heading b - heading a - (h1.heading - h0.heading))).abs
    let jump := hop < go.length || snap < veer
    let v := if jump then old else go.scale (1/dt)
    let turn := if jump then 0 else veer
    let moves := 0.02 < v.length && !jump || 0.5 < turn/dt
    let d := v - old
    let (t,busy,way,push,all,sway,jumps) := s
    s := (t + dt,busy + (if moves then dt else 0),way + (if jump then 0 else v.length*dt),push + d.flat.length,all + turn,sway + d.z.abs,jumps + if jump then 1 else 0)
    old := v
    if every ≤ s.1 + 1e-6 then
      out := out.push (close s out.size)
      s := (0,0,0,0,0,0,0)
  if 0.5 ≤ s.1 then out := out.push (close s out.size)
  return out.toList

/-- Texts and things of the world that are too near for the eyes, too small to read or that bend the neck. `letter` gives the height of the letters on a thing in meters, or nothing for a thing that
nobody must read. -/
def signs (w : World) (v : Viewpoint) (letter : Id → Thing → Option Float) (o : BodyPlay.Optics := {}) : List BodyPlay.Sign.Issue :=
  let mm (x : Float) : Int := if x < 0 then -(whole (-1000*x) : Int) else whole (1000*x)
  let f := (v.aim - v.at_).flat.unitOr ⟨1,0,0⟩
  o.issues <| w.all.toList.filterMap fun (i,t) => (letter i t).map fun h =>
    let d := t.at_ - v.at_
    {name := t.name,at_ := ⟨mm (d.x*f.y - d.y*f.x),mm d.z,mm (d.dot f)⟩,letter := whole (1000*h)}

end Gamelib.World.Show
