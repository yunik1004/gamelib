import Gamelib.World.Rule

/-! Bones that reach a place: an arm or a leg with one bend, a longer chain such as a tail, and a foot that stands on the ground. Use it after `figures`: the clip gives the pose, and this moves the
hand
to the handle or the foot to the step.

Limits: `bend` and `chain` know no limits of the joints except the side of the bend. `Limb.strains` checks them for two bones. All lengths stay. -/

namespace Gamelib.World.Show
open Blockout (Vec)

/-- An arm or a leg with the lengths `a` and `b`: the places of the elbow and of the hand. The elbow bends toward `pole`. A goal that is too far or too near gives the nearest place. -/
def bend (root goal : Vec) (a b : Float) (pole : Vec) : Vec × Vec :=
  let d := goal - root
  let way := d.unitOr (-pole.unitOr Vec.up)
  let far := max (a - b).abs (min (a + b) d.length)
  let along := if far < 1e-9 then 0 else (a*a + far*far - b*b)/(2*far)
  let along := max (-a) (min a along)
  let out := pole - way.scale (pole.dot way)
  -- A pole in line with the limb chooses no side, so any side will do.
  let out := if out.length < 1e-6 then (let x := way.cross ⟨1,0,0⟩; if x.length < 1e-3 then way.cross ⟨0,1,0⟩ else x).unit else out.unit
  (root + way.scale along + out.scale (max 0 (a*a - along*along)).sqrt,root + way.scale far)

/-- Limits of a limb. `least` and `most` are the angles between its two bones in degrees: 180 is straight. The goal must lie within `half` degrees of the direction `way` from the root. -/
structure Limb where
  a : Float
  b : Float
  least : Float := 30
  most : Float := 175
  way : Vec := {}
  half : Float := 180
  deriving Repr, BEq, Inhabited

/-- The distance from the root to the hand for an angle between the two bones in degrees. -/
def Limb.span (l : Limb) (angle : Float) : Float := (max 0 (l.a*l.a + l.b*l.b - 2*l.a*l.b*(Angle.radians angle).cos)).sqrt

/-- Why a limb cannot reach a goal: meters too far or too near, or degrees too far to the side. -/
inductive Strain where | far (by_ : Float) | near (by_ : Float) | side (by_ : Float) deriving Repr, BEq, Inhabited

/-- What is wrong with a goal. An empty list means that the limb reaches it within its limits. Use it for a handle, a step or a pose of a puppet. -/
def Limb.strains (l : Limb) (root goal : Vec) : List Strain :=
  let way := goal - root
  let d := way.length
  let (low,high) := (l.span l.least,l.span l.most)
  let off := if d < 1e-9 || l.way.length < 1e-9 then 0 else Angle.degrees (max (-1) (min 1 ((way.dot l.way)/(d*l.way.length)))).acos
  (if high + 1e-6 < d then [.far (d - high)] else if d < low - 1e-6 then [.near (low - d)] else []) ++ if l.half + 1e-4 < off then [.side (off - l.half)] else []

/-- A chain of joints whose last one goes to the goal. It pulls the chain from both ends by turns, at most `tries` times. The first joint stays. The result has the same lengths between the joints. -/
def chain (joints : List Vec) (goal : Vec) (tries : Nat := 20) (near : Float := 0.001) : List Vec := Id.run do
  let root :: _ := joints | return []
  let long := (joints.zip (joints.drop 1)).map fun (a,b) => (b - a).length
  let pull (l : List Vec) (long : List Float) (from_ : Vec) : List Vec :=
    (((l.drop 1).zip long).foldl (init := [from_]) fun out (p,n) => (let q := out.headD from_; q + ((p - q).unitOr Vec.up).scale n) :: out).reverse
  let mut l := joints
  for _ in [0:tries] do
    if (l.getLastD root - goal).length ≤ near then break
    l := pull (pull l.reverse long.reverse goal).reverse long root
  return l

/-- Where a foot stands: the nearest ground under it, from `lift` meters above the foot of the clip to `drop` meters below it, and the way off the ground. Nothing if there is no ground. `skip` leaves
out the own body. -/
def plant (w : World) (foot : Vec) (skip : Id → Bool) (lift : Float := 0.5) (drop : Float := 0.5) : Option (Vec × Vec) :=
  let up := w.up foot
  (w.ray (foot + up.scale lift) (-up) (lift + drop) skip).map fun h => (h.at_,h.normal)

end Gamelib.World.Show
