import Gamelib.World.Rule

/-! Get on anything and steer it: a horse, a car, a ship or a gun on a ship.

* `seats` carries out the orders `board` and `leave`. A vehicle has as many seats as its stat `seats`. The tie `seat` of a rider holds the number of the seat, and the lowest one steers.
* The steering rider does not move the vehicle. `seats` hands the orders on, so the vehicle itself gets the order `go` or `gas`. Each rule for a kind of vehicle reads only the orders of the
  vehicle. So a horse walks with the rule `walk`, and a drone without a rider gives the same orders to itself. The other riders can work at the verbs in `crew`, for example at the pumps.
* `engine` is the simplest vehicle. Stats: `engine` is the force in newtons, `rudder` the torque in newton meters, and `draft` is above zero if the engine works only in water. An `upright`
  vehicle turns `turn` degrees in a second instead.
* `unseat` throws riders off. The stat `hold` of a rider is the speed of a touch in m/s that the rider can bear.

A rider can still use their hands, so other rules, such as those for blows and trade, work for riders as for everybody. Nobody needs a seat to stand or walk on a vehicle.

Limits: a rider stays at the place where they got on. An order of a rider reaches the vehicle one tick later. -/

namespace Gamelib.World.Rules.Vehicles
open Blockout (Vec)

/-- The riders of a vehicle in the order of their seats. Somebody with legs who is fastened without a seat comes first. -/
def riders (w : World) (v : Id) : Array Id :=
  let l := w.things.zipIdx.filterMap fun (t,i) => match t.on with
    | some (j,_) => if j == v && !t.gone && (0 < t.legs || 0 < t.tie v "seat") then some (t.tie v "seat",i) else none
    | none => none
  (l.qsort fun a b => a.1 < b.1 || a.1 == b.1 && a.2 < b.2).map (·.2)

/-- The verbs that the steering rider hands on. The name of each meter of the vehicle is a verb too, for example `flaps`. -/
def handles : List String := ["go","jump","climb","rise","gas","brake","steer","slide","clutch","gear","start","berth","pit","fit","manual","pose","hasten","stick","push","grind","crouch","depth",
    "orbit","land",
    "dock","sheet","canvas","join","cut"]

/-- Get on and off, and hand the orders of the riders on to the vehicle. -/
def seats (verbs : List String := handles) (crew : List String := ["pump","mend","ping","reel","share"]) : Rule Unit := .of "seats" fun w => Id.run do
  let mut out := #[]
  let mut taken : List (Id × Float) := []
  for o in w.orders do
    let some t := w.thing? o.who | continue
    if o.verb == "board" then
      if t.on.isSome then continue
      let some v := o.target | continue
      let some u := w.thing? v | continue
      if v == o.who then continue
      let used := ((riders w v).filterMap fun i => (w.thing? i).map fun t => max 1 (t.tie v "seat")).toList ++ (taken.filter (·.1 == v)).map (·.2)
      let count := w.stat v "seats"
      let some n := (List.range used.length.succ).find? fun (n : Nat) => !used.contains (n+1).real | continue
      let n := (n+1).real
      if used.length.real < count && n ≤ count && u.parts.any (fun p => (p.shape.gap ((p.place u).toLocal t.at_)).1 < t.reach + 1) then
        taken := (v,n) :: taken
        out := out ++ #[.fix o.who v,.tie o.who v "seat" (n - t.tie v "seat"),.event {kind := "boarded",who := some o.who,whom := some v,at_ := t.at_}]
    else if let some (v,_) := t.on then
      if o.verb == "leave" then
        out := out ++ #[.free o.who,.tie o.who v "seat" (-(t.tie v "seat")),.event {kind := "left",who := some o.who,whom := some v,at_ := t.at_}]
      else if 0 < w.stat v "seats" then
        let works := crew.contains o.verb
        if works || verbs.contains o.verb || ((w.thing? v).any fun u => (u.meter? o.verb).isSome) then
          let l := riders w v
          -- At a verb of the crew, the order of the lowest seat counts.
          let first := if works then l.find? fun i => w.orders.any fun p => p.who == i && p.verb == o.verb else l[0]?
          if first == some o.who then out := out.push (.order {o with who := v})
  return out

/-- A force ahead and a torque that turn the nose toward the order `go`. -/
def engine : Rule Unit := .each "engine" (fun t => 0 < t.base "engine" && t.on.isNone) fun w v u => Id.run do
  let some o := (w.order? v "go") | return #[]
  if 0 < w.stat v "draft" && (w.areasAt "water" u.foot).isEmpty && (w.areasAt "water" (u.at_ - (w.up u.at_).scale (u.reach/2))).isEmpty then return #[]
  let up := w.up u.at_
  let aim := level up o.aim
  if aim.length < 0.01 then return #[]
  let nose := (level up u.frame.ex).unit
  let ahead := max 0 (aim.unit.dot nose)
  let push : Change := .push v (u.frame.ex.scale (w.stat v "engine"*ahead*min 1 aim.length))
  let angle := (up.dot (nose.cross aim.unit)).atan2 (nose.dot aim.unit)
  if u.upright then
    let most := w.stat v "turn" 90*w.tick*w.pace v
    return #[push,.face v (heading up nose + max (-most) (min most (Angle.degrees angle)))]
  -- Turn the nose toward the aim, and brake the turn before it gets there.
  let turn := w.stat v "rudder"*max (-1) (min 1 (2*angle - 2*u.spin.dot up))
  let side := up.cross nose
  return #[push,.push v (side.scale (turn/2)) (some (u.at_ + nose)),.push v (side.scale (-turn/2)) (some (u.at_ - nose))]

/-- A hard touch of the vehicle, or a vehicle that lies on its side, throws off the riders that have the stat `hold`. -/
def unseat : Rule Unit := .each "unseat" (fun t => t.on.isSome && 0 < t.base "hold") fun w i t => Id.run do
  let some (v,_) := t.on | return #[]
  let some u := w.thing? v | return #[]
  if t.tie v "seat" ≤ 0 && t.legs ≤ 0 then return #[]
  let hold := w.stat i "hold"
  let speed := w.touches.foldl (fun m c => if (c.a == v && c.b != i || c.b == v && c.a != i) then max m c.speed else m) 0
  if speed < hold && (0.2 < u.frame.ez.dot (w.up u.at_) || u.upright || u.support.isNone) then return #[]
  return #[.free i,.tie i v "seat" (-(t.tie v "seat")),.event {kind := "unseated",who := some i,whom := some v,at_ := t.at_,amount := speed}]

end Gamelib.World.Rules.Vehicles

namespace Gamelib.World.Rules

/-- Seats and the simplest engine. -/
def ride : Rule (Unit × Unit) := Vehicles.seats ++ Vehicles.engine

end Gamelib.World.Rules
