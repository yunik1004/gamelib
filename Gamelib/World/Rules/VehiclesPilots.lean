import Gamelib.World.Rules.VehiclesTools

/-! Autopilots. They turn the simple orders `go`, `land` and `depth` of a player or of a computer driver into the levers of a vehicle. A vehicle that gets `stick` or `steer` from its player is free
of them. The length of `aim` in `go` is the part of the greatest speed.

* `fly` holds a wing aircraft on a heading and a climb, starts from the ground, and does not let it stall. The order `land` with a strip as its target flies the approach, the flare and the stop. The
  strip is a thing whose first axis points the way of the landing.
* `hover` holds a body with rotors or jets below it. Without an order it stands still in the air.
* `helm` steers a ship. Near the wind a sailing ship sails to and fro. The order `depth` in meters moves a submarine by its planes and its tanks.

`fly` reads the meter `gauge:speed` if the aircraft has one. With the stat `doubts` the pilot notices a gauge that is wrong by more than this part.

Limits: the autopilots feel the true attitude of the body, so a cloud does not trouble them. `fly` does not look for hills: the driver does, for example the rule `airmen`. -/

namespace Gamelib.World.Rules.Vehicles
open Blockout (Vec)

/-- An aircraft: `slow` is its stall speed and `top` its greatest speed in m/s. `bank` and `climb` are the greatest angles in degrees. `hand` is the part of the stick for each degree, and a heavy
aircraft needs more. `guard` is the greatest angle between the nose and the air. `path` is the angle of the approach and `flare` its last height in meters. -/
structure Wing where
  stat : String
  slow : Float := 25
  top : Float := 60
  bank : Float := 40
  climb : Float := 10
  hand : Float := 0.06
  path : Float := 4
  guard : Float := 11
  flare : Float := 8
  deriving Repr, BEq, Inhabited

/-- The memory holds the learned trim of each aircraft. -/
def fly (list : List Wing) : Rule (List (Id × Float)) := .keep "fly" (fun _ => []) fun w old => Id.run do
  let air := media w
  let mut out := #[]
  let mut next := []
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.on.isSome then continue
    let some c := list.find? fun c => 0 < t.base c.stat | continue
    let strip := (w.order? i "land").bind fun o => o.target.bind w.thing?
    let o := w.order? i "go"
    if strip.isNone && o.isNone then continue
    let f := t.frame
    let up := w.up t.at_
    -- The pilot believes the gauge, unless the stat `doubts` lets them feel that it is wrong.
    let feels := t.velocity.length
    let v := match t.meter? "gauge:speed" with | some m => if 0 < w.stat i "doubts" && w.stat i "doubts"*feels < (m.value - feels).abs then feels else m.value | none => feels
    let ground := 0 < w.stat i "wheels" || t.support.isSome
    let aim := (o.map (·.aim)).getD f.ex
    let mut way := aim
    let mut speed := max (1.35*c.slow) (c.top*min 1 aim.length)
    let mut climb := rising aim up
    let mut flaps : Float := if ground || v < 1.5*c.slow then 0.4 else 0
    let mut stop := false
    let mut sink := false
    if let some s := strip then
      let (half,top) : Float × Float := match (s.parts.getD 0 default).shape with | .box b => (b.x/2,b.z/2) | _ => (0,0)
      let a := s.frame.ex
      let r := t.at_ - s.at_
      let along := -half - r.dot a
      let side := level up (r - a.scale (r.dot a))
      let high := r.dot up - top - t.reach*0.3
      -- From a wrong side the aircraft first flies to a place before the strip.
      let before := 12*c.flare/(Angle.radians c.path).tan
      if 0 < along && side.length < 0.25*along + 20 && (0.8*before < along || 0.3 < f.ex.dot a) || ground || high < c.flare then
        way := a.scale (max 60 (4*v)) - side
        let want := max 0 (along + 0.15*half)*(Angle.radians c.path).tan
        climb := bound (-2.5*c.path) 0 (Angle.degrees ((want - high)/max 30 (3*v)).atan - c.path)
        if high < c.flare then
          climb := -0.6 - 1.5*max 0 high/c.flare
          sink := true
      else
        way := s.at_ - a.scale (half + before + 400) - t.at_
        climb := bound (-c.climb/2) c.climb (Angle.degrees ((top + 10*c.flare - r.dot up)/max 200 (level up way).length).atan)
      speed := 1.35*c.slow
      flaps := 1
      stop := ground && along < 0
    let turn := turnTo t way up
    -- Too slow, so the nose goes down.
    climb := if v < 1.2*c.slow && !ground && !sink then min climb (-4) else bound (-20) c.climb climb
    let bank := Angle.degrees ((f.ey.dot up).atan2 (f.ez.dot up))
    let most := if sink then 5 else c.bank*bound 0.3 1 ((v/c.slow - 1)/0.5)
    let want := bound (-most) most (-1.5*turn)
    let spin := f.dirLocal t.spin
    let trim := ((old.find? (·.1 == i)).map (·.2)).getD 0
    let error := if ground then (if 1.25*c.slow < v && !stop then 8 else 0) - rising f.ex up else climb - rising t.velocity up
    let trim := if ground then trim else bound (-0.6) 0.6 (trim + 0.25*c.hand*error*w.tick)
    next := (i,trim) :: next
    let push := c.hand*57.3
    -- The angle of the air at the wings. The pilot never pulls it above `guard`.
    let wind := f.dirLocal (t.velocity - (air t.at_).flow)
    let angle := Angle.degrees ((-wind.z).atan2 wind.x)
    let stick : Vec := ⟨bound (-1) 1 (if ground then -0.5*c.hand*bank else c.hand*(want - bank)/2 - 0.3*push*spin.x),
      bound (-1) 1 (min (trim + c.hand*error + 0.6*push*spin.y + 1/max 0.5 (f.ez.dot up) - 1) (if ground then 1 else trim + 4*c.hand*(c.guard - angle) + 0.6*push*spin.y)),bound (-1) 1 (if ground
          then 0.05*turn - 0.3*spin.z else 0)⟩
    let gas := if stop || sink then 0 else if ground then 1 else bound 0 1 (0.45 + 0.08*(speed - v) + 0.04*climb)
    out := out ++ #[.order {who := i,verb := "stick",aim := stick},.order {who := i,verb := "gas",amount := gas},.order {who := i,verb := "flaps",amount := flaps},
      .order {who := i,verb := "brake",amount := if stop then 1 else 0}]
    if (t.meter? "gear").isSome then out := out.push (.order {who := i,verb := "gear",amount := if strip.isSome || ground then 1 else 0})
  return (out,next)

/-- A body that hangs on rotors or jets. `top` is its greatest speed in m/s, `rise` the speed up and down, `tilt` the greatest lean in degrees, and `gas` the lever at which it hangs. -/
structure Rotor where
  stat : String
  top : Float := 20
  rise : Float := 5
  tilt : Float := 30
  gas : Float := 0.5
  hand : Float := 1.5
  deriving Repr, BEq, Inhabited

/-- The memory holds the learned lever of each body. -/
def hover (list : List Rotor) : Rule (List (Id × Float)) := .keep "hover" (fun _ => []) fun w old => Id.run do
  let mut out := #[]
  let mut next := []
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.on.isSome then continue
    let some c := list.find? fun c => 0 < t.base c.stat | continue
    let aim := ((w.order? i "go").map (·.aim)).getD {}
    let down := (w.order? i "land").isSome
    let up := w.up t.at_
    let rise := if !down then c.rise*bound (-1) 1 (aim.dot up) else match w.ray t.at_ (-up) 60 fun k => k == i || root w.things k == i with
      | some s => -(bound 0.3 c.rise (0.5*(s.way - t.reach*0.5)))
      | none => -c.rise
    let a := (level up (aim.scale c.top - t.velocity)).scale 0.8
    let weight := max 0.1 (w.pull t.at_).length
    let most := weight*(Angle.radians c.tilt).tan
    let a := if most < a.length then a.unit.scale most else a
    let e := t.frame.dirLocal (t.frame.ez.cross (a + up.scale weight).unit)
    let spin := t.frame.dirLocal t.spin
    let turn := if (level up aim).length < 0.1 then 0 else Angle.radians (turnTo t aim up)
    let error := rise - t.velocity.dot up
    let trim := bound (-c.gas) c.gas ((((old.find? (·.1 == i)).map (·.2)).getD 0) + 0.08*error*w.tick)
    next := (i,trim) :: next
    let gas := bound 0 1 ((c.gas + trim + 0.15*error)/max 0.5 (t.frame.ez.dot up))
    out := out ++ #[.order {who := i,verb := "stick",aim := ⟨bound (-1) 1 (c.hand*e.x - 0.4*c.hand*spin.x),bound (-1) 1 (-c.hand*e.y + 0.4*c.hand*spin.y),bound (-1) 1 (turn - spin.z)⟩},
      .order {who := i,verb := "gas",amount := if down && t.support.isSome then 0 else gas}]
  return (out,next)

/-- A ship. `close` is the least angle to the wind in degrees at which its sails pull, and zero stands for a ship without sails. `hand` is the part of the rudder for each degree. `tack` is the
seconds between two turns through the wind. A submarine reaches a depth with a pitch of at most `dive` degrees. -/
structure Helm where
  stat : String
  hand : Float := 0.04
  close : Float := 0
  tack : Float := 60
  dive : Float := 15
  deriving Repr, BEq, Inhabited

/-- The heading that leads fastest to a place against the wind: `aim` itself, or the side `left` or right of the wind. `from_` is the direction the wind comes from. -/
def beat (aim from_ : Vec) (close : Float) (left : Bool) : Vec :=
  if (Angle.radians close).cos ≤ aim.flat.unit.dot from_.flat.unit then Blockout.Frame.spin Vec.up (if left then close else -close) from_.flat.unit else aim

/-- The memory holds the side of the wind on which a ship sails, with the time of its last turn. -/
def helm (list : List Helm) : Rule (List (Id × Bool × Float)) := .keep "helm" (fun _ => []) fun w old => Id.run do
  let mut out := #[]
  let mut next := []
  let air := media w
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.on.isSome then continue
    let some c := list.find? fun c => 0 < t.base c.stat | continue
    let steer (aim : Vec) : Float := bound (-1) 1 (c.hand*turnTo t aim - 20*c.hand*t.spin.z)
    let go := w.order? i "go"
    if let some o := go then
      let power := min 1 o.aim.length
      let mut aim := o.aim
      if 0 < c.close && 0.01 < power then
        let wind := (air (t.at_ + Vec.up.scale (t.reach + 1))).flow
        if 0.5 < wind.length then
          let from_ := (-wind).unit
          let (left,since) := ((old.find? (·.1 == i)).map (·.2)).getD (decide (0 ≤ (from_.cross o.aim).z),w.time)
          -- Turn through the wind after some time, if the other side leads nearer to the goal.
          let gain := ((beat o.aim from_ c.close (!left)) - beat o.aim from_ c.close left).dot o.aim.unit
          let (left,since) := if c.tack < w.time - since && -0.05 < gain || 0.35 < gain && 10 < w.time - since then (!left,w.time) else (left,since)
          next := (i,left,since) :: next
          aim := beat o.aim from_ c.close left
      if (w.order? i "depth").isNone then out := out.push (.order {who := i,verb := "steer",amount := steer aim})
      if 0 < c.close then out := out.push (.order {who := i,verb := "canvas",amount := power})
      else out := out.push (.order {who := i,verb := "gas",amount := power*bound 0.3 1 (1.3 - (turnTo t aim).abs/90)})
    if let some d := w.order? i "depth" then
      let top := w.areas.foldl (fun m a => if 100 < a.density && a.holds w.gravity w.time t.at_ then max m (a.at_.z + a.size.z/2) else m) t.at_.z
      -- Water can lie in layers, so look on above this one.
      let top := w.areas.foldl (fun m a => if 100 < a.density && (a.at_.z - a.size.z/2 - m).abs < 0.01 then a.at_.z + a.size.z/2 else m) top
      let error := (top - t.at_.z) - d.amount
      let want := bound (-c.dive) c.dive (1.5*error - 6*t.velocity.z)
      let yaw := ((w.order? i "steer").map (·.amount)).getD ((go.map fun o => steer o.aim).getD 0)
      out := out ++ #[.order {who := i,verb := "stick",aim := ⟨0,bound (-1) 1 (0.06*(want - rising t.frame.ex) + 2*(t.frame.dirLocal t.spin).y),yaw⟩},
        .order {who := i,verb := "ballast",amount := bound 0 1 (0.5 - 0.1*error + 1.5*t.velocity.z)}]
  return (out,next)

end Gamelib.World.Rules.Vehicles
