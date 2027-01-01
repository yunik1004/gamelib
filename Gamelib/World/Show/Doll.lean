import Gamelib.Presentation.Puppet.Acting
import Gamelib.Presentation.Puppet.Moves
import Gamelib.Space.Viewpoint
import Gamelib.World.Show.Figure

/-! Draw the bodies of the world as flat puppets. `Presentation.Puppet` knows bones, meshes and hanging parts, but no world. This module gives it what it needs: the clips of a `Pose`, the values of
the body for the parameters of the face, and the place, the size and the side in the picture of a camera.

Limits: a puppet has no depth, so it shows only the left and the right side. A clip without a motion in the list counts as the rest pose. -/

namespace Gamelib.World.Show
open Blockout (Vec)

/-- The frame of a figure with bones for a pose: all clips of `Pose.weights` mixed. Parts and the draw order come from the clip with the greatest part. -/
def Pose.frame (p : Pose) (motions : List (String × Puppet.Motion)) (way : Puppet.Way := .short) : Puppet.Frame :=
  let l := p.weights.map fun (n,t,k) => (((motions.lookup n).map (·.at_ t)).getD {},k)
  let main := l.foldl (fun (m : Puppet.Frame × Float) x => if m.2 < x.2 then x else m) ({},0)
  let (f,_) := l.foldl (init := (({} : Puppet.Frame),(0 : Float))) fun (f,sum) (g,k) => if sum ≤ 0 then (g,k) else (Puppet.Motion.mix f g (k/(sum + k)) way,sum + k)
  {f with shows := main.1.shows,order := main.1.order}

/-- What moves a parameter of a puppet.
* `meter` is the part of a meter from 0 to 1. `speed` and `climb` are meters per second. `ahead` and `aside` are the change of the speed along the nose and to the left, in meters per second squared.
* `place` is the place along a heading of the world in meters. Use it as a channel of a hanging part, which then swings when the body starts, stops and turns. It need not be a parameter of the model.
* `holds` is one while the state holds, for example while somebody talks or is hurt.
* `look` is the angle from the nose to the order `look`, to the left and up, in degrees. -/
inductive Source where
  | meter (name : String) | speed | climb | ahead | aside | holds (s : State) | lookAside | lookUp | place (heading : Float)
  deriving Repr, BEq, Inhabited

/-- One link from the body to a parameter: `base + gain*source`. The parameter takes about two thirds of a change in `lag` seconds. -/
structure Channel where
  param : String
  source : Source
  gain : Float := 1
  base : Float := 0
  lag : Float := 0
  deriving Repr, BEq, Inhabited

/-- The value of a source for a body. -/
def Source.read (w : World) (i : Id) (t : Thing) (p : Pose) : Source → Float
  | .meter n => ((t.meter? n).map fun m => (m.value - m.least)/max 1e-9 (m.most - m.least)).getD 0
  | .speed => (motion t).length
  | .climb => (motion t).dot (w.up t.at_)
  | .ahead => p.lean.1
  | .aside => p.lean.2
  | .place h => t.at_.dot (Blockout.Vec.heading h)
  | .holds s => if s.holds w i t then 1 else 0
  | .lookAside => let d := ((w.order? i "look").map (·.aim)).getD t.frame.ex; Angle.degrees ((d.dot t.frame.ey).atan2 (d.dot t.frame.ex))
  | .lookUp => let d := (((w.order? i "look").map (·.aim)).getD t.frame.ex).unitOr t.frame.ex; Angle.degrees (max (-1) (min 1 (d.dot (w.up t.at_)))).asin

/-- The parameters of the puppet of one body in each tick, with its hanging parts. Give the values to `Puppet.Model.pose`. The model limits them and moves hair and cloth with its own physics. -/
def doll (m : Puppet.Model) (links : List Channel) (table : List Clip) (who : Id) (solver : Puppet.Hang.Solver := .split (1/240)) :
    View (Array (Option Pose) × Puppet.Values × Option (List Puppet.Hang.State)) Puppet.Values :=
  let poses := figures table (.stat "walk" (-1e18))
  ⟨fun w => (poses.start w,m.rest,none),fun w (l,old,hangs) =>
    let (l,next) := poses.look w l
    match w.thing? who,l.getD who none with
    | some t,some p =>
      let dt := w.tick*w.pace who
      let links_ := links.map fun k =>
        let x := k.base + k.gain*k.source.read w who t p
        let before := ((old.find? (·.1 == k.param)).map (·.2)).getD x
        (k.param,if k.lag ≤ 0 || hangs.isNone then x else before + (x - before)*(1 - (-dt/k.lag).exp))
      let values := m.clamp (m.rest.map fun (n,x) => (n,((links_.find? (·.1 == n)).map (·.2)).getD x))
      let read (n : String) : Float := (((values ++ links_).find? (·.1 == n)).map (·.2)).getD 0
      let states := match hangs with
        | none => m.hangs.map (·.still read)
        | some s => (m.hangs.zip s).map fun (h,s) => h.step solver s read dt
      let swing := (m.hangs.zip states).flatMap fun (h,s) => h.out s read
      let all := m.clamp (values.map fun (n,x) => (n,((swing.find? (·.1 == n)).map (·.2)).getD x))
      (all,(next,values ++ links_.filter (fun (n,_) => !values.any (·.1 == n)),some states))
    | _,_ => (old,(next,old,hangs))⟩

/-- Where the picture of a body stands: the place of its feet from -1 to 1, the part of the height of the picture that one meter fills there, and whether it looks to the left. Nothing for a body that
the camera does not see. -/
def stands (w : World) (v : Viewpoint) (i : Id) : Option (Float × Float × Float × Bool) := do
  let t ← w.thing? i
  let (x,y) ← v.place? t.foot
  guard (shown x y && clear w v.at_ t.at_ fun j => j == i || root w.things j == i)
  some (x,y,v.fills t.foot 1,t.frame.ex.dot v.axes.1 < 0)
where shown (x y : Float) : Bool := x.abs ≤ 1.2 && y.abs ≤ 1.2

end Gamelib.World.Show
