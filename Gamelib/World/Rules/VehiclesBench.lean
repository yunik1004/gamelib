import Gamelib.World.Rules.VehiclesTools

/-! Measures of a vehicle: its top speed, its brake way, its turning circle, its climb and its speeds under sail. Each tool plays the rules of the caller in the world of the caller, so the numbers
are those of the game and no formula can differ from it.

Limits: each measure is one run from one state. Give the vehicle enough room. -/

namespace Gamelib.World.Rules.Vehicles
open Blockout (Vec)

/-- Give the same orders in each tick for some seconds. Each run begins with an empty memory of the rules. -/
def holding {σ} (r : Rule σ) (w : World) (orders : List Order) (seconds : Float) (stop : World → Bool := fun _ => false) : World :=
  run (r ++ Rule.of "bench" fun _ => orders.toArray.map (.order ·)) w (seconds/w.tick).ceil.toUInt64.toNat stop

private def body (w : World) (i : Id) : Thing := w.things.getD i default

/-- The speed of a thing after some seconds of the same orders, and its climb in m/s. -/
def speedOf {σ} (r : Rule σ) (w : World) (i : Id) (orders : List Order) (seconds : Float := 60) : Float × Float :=
  let v := (body (holding r w orders seconds) i).velocity
  (v.length,v.z)

/-- The meters and the seconds until a thing stands, from its present speed. -/
def stopOf {σ} (r : Rule σ) (w : World) (i : Id) (orders : List Order) (least : Float := 0.1) (most : Float := 600) : Option (Float × Float) :=
  let u := holding r w orders most fun w => (body w i).velocity.length < least
  if least ≤ (body u i).velocity.length then none else some (((body u i).at_ - (body w i).at_).length,u.time - w.time)

/-- The speed in m/s, the radius in meters and the roll in degrees of a steady turn after some seconds. -/
def turnOf {σ} (r : Rule σ) (w : World) (i : Id) (orders : List Order) (seconds : Float := 60) : Float × Float × Float :=
  let t := body (holding r w orders seconds) i
  let v := t.velocity.length
  (v,v/max 1e-6 t.spin.length,Angle.degrees (t.frame.ey.z.atan2 t.frame.ez.z))

/-- The speed of a thing for some headings in degrees, for example a ship against the wind. `orders` gives the orders for a heading. The thing starts with its nose there. -/
def polarOf {σ} (r : Rule σ) (w : World) (i : Id) (headings : List Float) (orders : Float → List Order) (seconds : Float := 120) : List (Float × Float) := headings.map fun a =>
  let w := {w with things := w.things.modify i fun t => {t with frame := World.upright t.at_ a,velocity := {}}}
  let u := holding r w (orders a) seconds
  (a,max 0 ((body u i).velocity.dot (Vec.heading a)))

end Gamelib.World.Rules.Vehicles
