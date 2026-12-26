import Gamelib.Space.Rigid

namespace Gamelib.Motion

/-- Centerline endpoints may coincide. Coordinates and radius share one fixed-point unit. -/
structure Capsule where
  start : Vec3
  finish : Vec3
  radius : Nat
  deriving Repr, DecidableEq

namespace Capsule

private def reject (a axis : Vector3) := a + axis.scale (-(a.dot axis)/axis.normSq)

private def evaluate (p : Vector3) (axes : List Vector3) (params : List Rat) : Vector3 :=
  (axes.zip params).foldl (fun v (axis,t) => v + axis.scale t) p

private structure Minimum where
  distanceSq : Rat
  params : List Rat

/-- Minimize squared distance on a box of parameters. Check both faces and the
stationary point along the free axis. Parallel directions need only the faces. -/
private def minimize (p : Vector3) (axes : List Vector3) : Minimum :=
  match axes with
  | [] => ⟨p.normSq,[]⟩
  | axis::tail => Id.run do
    let lo := minimize p tail
    let hi := minimize (p + axis) tail
    let best : Minimum := if lo.distanceSq ≤ hi.distanceSq then
      ⟨lo.distanceSq,0::lo.params⟩ else ⟨hi.distanceSq,1::hi.params⟩
    if axis.normSq == 0 then return best
    let free := minimize (reject p axis) (tail.map (reject · axis))
    let t := -((evaluate p tail free.params).dot axis) / axis.normSq
    if 0 ≤ t && t ≤ 1 && free.distanceSq < best.distanceSq then
      return ⟨free.distanceSq,t::free.params⟩
    return best
termination_by axes.length
decreasing_by all_goals simp

private def axes (a b : Capsule) :=
  [Vec3.toVector (a.finish - a.start),Vec3.toVector (b.start - b.finish)]

private def gap (a b : Capsule) (offset : Vector3) :=
  let p := (a.start - b.start).toVector + offset
  let directions := axes a b
  evaluate p directions (minimize p directions).params

private def limit (a b : Capsule) : Rat := ((a.radius + b.radius : Nat) : Rat)^2

/-- Closed contact includes tangency. -/
def touches (a b : Capsule) : Bool :=
  (gap a b ⟨0,0,0⟩).normSq ≤ limit a b

/-- An unnormalized direction from b to a at the closest points on the axes. -/
def normal (a b : Capsule) : Option (Rat × Rat × Rat) :=
  let v := gap a b ⟨0,0,0⟩
  if v.normSq == 0 then none else some (v.x,v.y,v.z)

/-- Normal points from b to a. Intersecting centerlines have no unique direction. -/
def inward (a b : Capsule) (relative : Vec3) : Bool :=
  (gap a b ⟨0,0,0⟩).dot relative.toVector < 0

/-- Test the entire relative translation exactly, then bracket first contact
by bisection. The two orientations remain fixed during the step. -/
def sweep (a : Capsule) (da : Vec3) (b : Capsule) (db : Vec3) (bits : Nat := 16) :
    Option (Rat × Rat) := Id.run do
  if a.touches b then return some (0,0)
  let d := Vec3.toVector (da - db)
  let closest := minimize (Vec3.toVector (a.start - b.start)) (d :: axes a b)
  if closest.distanceSq > limit a b then return none
  let mut lo : Rat := 0
  let mut hi := closest.params.headD 1
  for _ in [:bits] do
    let mid := (lo+hi)/2
    if (gap a b (d.scale mid)).normSq ≤ limit a b then hi := mid else lo := mid
  return some (lo,hi)

/-- Exclude tangential contacts. The sum of the radii must be positive, because two segments without a radius have
no inside to enter. Use `sweep` for them. At an existing contact use the initial direction.
An exact endpoint contact uses the direction at the end of the step. -/
def enters (a : Capsule) (da : Vec3) (b : Capsule) (db : Vec3) : Bool :=
  let relative := da - db
  if a.touches b then a.inward b relative else
    let d := relative.toVector
    let closest := minimize (Vec3.toVector (a.start - b.start)) (d :: axes a b)
    let final := gap a b d
    closest.distanceSq < limit a b || (final.normSq == limit a b && final.dot d < 0)

theorem sweep_initial (a b : Capsule) (da db : Vec3) (bits : Nat) (h : a.touches b) :
    a.sweep da b db bits = some (0,0) := by simp [sweep,h]

end Capsule
end Gamelib.Motion
