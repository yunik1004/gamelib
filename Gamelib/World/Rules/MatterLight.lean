import Gamelib.World.Rules.MatterGoods

/-! How bright a place is, and the way of a beam over mirrors. This file has no rule. The rules for light, for creatures that come in the dark and for sensors read it, and so can a screen.

Limits: a mirror is the flat face of a body along its first axis. Light from a lamp or the sun uses one mirror on its way, and a beam uses up to sixteen. Light has no color. -/

namespace Gamelib.World.Matter
open Blockout (Vec Frame)

/-- The height of the sun as a part from 0 to 1 and the way to it, for an hour of the day. It rises in the east, along the first axis, at six and sets at eighteen. -/
def sunAt (hour : Float) : Float × Vec :=
  let a := Angle.radians ((hour - 6)*15)
  (max 0 a.sin,Vec.unit ⟨a.cos,0.3*a.sin,a.sin⟩)

/-- The upper end of a body, where the head of a person is. -/
def topOf (w : World) (t : Thing) : Vec := let up := w.up t.at_; t.at_ + up.scale (edge t up)

/-- What shines now: the lamps with their reach, the mirrors with the part that they give back, and the light of the sky with the way to the sun. -/
structure Lights where
  lamps : Array (Id × Vec × Float) := #[]
  mirrors : Array (Id × Float) := #[]
  sky : Float := 1
  way : Vec := Vec.up
  deriving Inhabited

/-- The hour of the thing with the stat `day`. Without such a clock it is noon. -/
def hourOf (w : World) : Float := (w.things.findSome? fun t => if !t.gone && 0 < t.base "day" then (t.meter? "hour").map (·.value) else none).getD 12

def lightsOf (w : World) : Lights :=
  let (high,way) := sunAt (hourOf w)
  {sky := high.sqrt,way
   mirrors := w.things.zipIdx.filterMap fun (t,i) => if !t.gone && 0 < t.base "mirror" then some (i,min 1 (w.stat i "mirror")) else none
   lamps := w.things.zipIdx.filterMap fun (t,i) => if t.gone || t.fact? "on" == some "no" then none else
    let r := if t.fact? "burning" == some "yes" then max 4 (w.stat i "glow") else if 0 < t.base "glow" then w.stat i "glow" else 0
    if 0 < r then some (i,t.at_,r) else none}

/-- The direction after a mirror with the normal `n`. -/
def bounce (d n : Vec) : Vec := d - n.scale (2*d.dot n)

/-- The light at a place, from 0 to 1. Bodies throw shadows. In the shade the part `shade` of the sky is left where the whole sky is open, and nothing under a closed roof.
`moon` is the light of the night, and it needs the open sky too. `own` are the bodies that throw no shadow here. -/
def Lights.at_ (l : Lights) (w : World) (p : Vec) (shade : Float := 0.4) (moon : Float := 0.05) (own : Id → Bool := fun _ => false) : Float := Id.run do
  let free (p d : Vec) (far : Float) (skip : Id → Bool) : Bool := (w.ray p d far fun k => own k || skip k).isNone
  let mut best : Float := 0
  if 0 < l.sky && free p l.way 1000 (fun _ => false) then best := l.sky
  else if 0 < max moon (l.sky*shade) then
    -- The part of the sky that one sees from here.
    let up := w.up p
    let (e,f) := (up.across,up.cross up.across)
    let ways : List Vec := up :: ([0,45,90,135,180,225,270,315] : List Float).map fun a =>
      let a := Angle.radians a
      up.scale 0.5 + (e.scale a.cos + f.scale a.sin).scale 0.866
    let seen := ways.countP fun d => free p d 1000 fun _ => false
    best := max moon (l.sky*shade)*seen.real/9
  for (j,q,r) in l.lamps do
    let d := (q - p).length
    if r ≤ d || 1 - d/r ≤ best then continue
    if d < 1e-6 || free p ((q-p).scale (1/d)) d (· == j) then best := 1 - d/r
  for (j,part) in l.mirrors do
    let some t := w.thing? j | continue
    if own j then continue
    let n := t.frame.ex
    let c := t.at_ + n.scale (edge t n)
    let high := (p - c).dot n
    if high ≤ 0 then continue
    let meets (d : Vec) (far : Float) : Option Vec := do
      let s ← w.ray p d far own
      guard (s.id == j && 0.99 < s.normal.dot n)
      return s.at_
    if best < l.sky*part && 0 < l.way.dot n then
      if let some h := meets (bounce l.way n) 1000 then if free h l.way 1000 (· == j) then best := l.sky*part
    for (k,q,r) in l.lamps do
      let side := (q - c).dot n
      if side ≤ 0 || k == j then continue
      let image := q - n.scale (2*side)
      let d := (image - p).length
      let x := part*(1 - d/r)
      if d < 1e-6 || x ≤ best then continue
      if let some h := meets ((image - p).scale (1/d)) d then
        let back := q - h
        if free h back.unit back.length (fun i => i == j || i == k) then best := x
  return min 1 best

/-- The way of a beam of the thing `i` along its first axis, up to `far` meters: the corners of the way, and the body at its end. Bodies with the stat `mirror` send it on from the face along their
first axis. -/
def beamOf (w : World) (i : Id) (far : Float) : Array Vec × Option Id := Id.run do
  let some t := w.thing? i | return (#[],none)
  let mut d := t.frame.ex
  let mut p := t.at_ + d.scale (edge t d)
  let mut last := i
  let mut left := far
  let mut out := #[p]
  for _ in [0:17] do
    let from_ := last
    let some s := w.ray p d left (· == from_) | return (out.push (p + d.scale left),none)
    out := out.push s.at_
    left := left - s.way
    let flat := (w.thing? s.id).any fun u => 0.99 < s.normal.dot u.frame.ex
    if w.stat s.id "mirror" ≤ 0 || !flat || left ≤ 0 then return (out,some s.id)
    (d,p,last) := (bounce d s.normal,s.at_,s.id)
  return (out,some last)

end Gamelib.World.Matter
