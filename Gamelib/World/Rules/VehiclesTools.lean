import Gamelib.World.Rule

/-! Tools for the rules of vehicles. This file holds no rule but `levers`. It answers which water or air is at a place and where a lever stands.

Limits: where two areas lie over each other, the denser one counts. -/

namespace Gamelib.World.Rules.Vehicles
open Blockout (Vec)

/-- The number of the range that is nearest to `x`. -/
@[inline] def bound (low high x : Float) : Float := if x < low then low else if high < x then high else x

/-- Water or air at a place. `density` is kilograms per cubic meter, `flow` its velocity and `name` the name of the area or of the planet. -/
structure Medium where
  density : Float := 0
  flow : Vec := {}
  name : String := ""
  deriving Repr, Inhabited

/-- What fills a place. The areas count, and the air around each thing with the stat `air`, which is its density at the ground. This air falls by the factor e on each `airscale` meters over the stat
`radius`, ends at the height `airtop` and turns with the thing. Apply this function once in each tick, and use the answer for many places. -/
def media (w : World) : Vec → Medium :=
  let areas := w.areas.filter (0 < ·.density)
  let balls := w.things.filterMap fun t => let d := t.base "air"; if t.gone || d ≤ 0 then none else some (t,d,t.base "radius",t.base "airscale" 8000,t.base "airtop" 1e9)
  fun p =>
    let best : Medium := areas.foldl (init := {}) fun m a => if m.density < a.density && a.holds w.gravity w.time p then ⟨a.density,a.flow,a.name⟩ else m
    balls.foldl (init := best) fun m (t,d,r,scale,top) =>
      let h := (p - t.at_).length - r
      if top < h then m else let d := d*(-(max 0 h)/scale).exp; if m.density < d then ⟨d,t.speedAt p,t.name⟩ else m

/-- Where a lever stands: the meter of this name, or the order of this tick if the thing has no such meter. `roll`, `pitch` and `yaw` are the parts of the order `stick`, and `steer` also gives the
yaw. `x`, `y` and `z` are the parts of the order `push`. -/
def lever (w : World) (i : Id) (t : Thing) (name : String) : Float :=
  let order (verb : String) : Float := ((w.order? i verb).map (·.amount)).getD 0
  let part (verb : String) (f : Vec → Float) : Option Float := (w.order? i verb).map fun o => max (-1) (min 1 (f o.aim))
  match name with
  | "roll" => (part "stick" (·.x)).getD 0
  | "pitch" => (part "stick" (·.y)).getD 0
  | "yaw" => (part "stick" (·.z)).getD (order "steer")
  | "x" => (part "push" (·.x)).getD 0
  | "y" => (part "push" (·.y)).getD 0
  | "z" => (part "push" (·.z)).getD 0
  -- A machine with switches and logic sets its engines by the stat `throttle`.
  | _ => match t.meter? name with | some m => m.value | none => if name == "gas" then order name + w.stat i "throttle" else order name

/-- A body that pulls: its middle, its velocity, the pull in m³/s², the radius of its ground and its axis. -/
structure Planet where
  at_ : Vec
  velocity : Vec := {}
  mu : Float
  radius : Float := 0
  axis : Vec := Vec.up
  who : Option Id := none
  deriving Repr, Inhabited

/-- All that pulls from far: the wells of the world, and the things with the stat `mu`. -/
def planetsOf (w : World) : Array Planet :=
  (w.wells.toArray.map fun p => {at_ := p.at_,mu := p.gravity*p.radius*p.radius,radius := p.radius}) ++
    w.things.zipIdx.filterMap fun (t,i) => let mu := t.base "mu"; if t.gone || mu ≤ 0 then none
        else some {at_ := t.at_,velocity := t.velocity,mu,radius := t.base "radius",axis := t.frame.ez,who := some i}

/-- The planet that pulls most at a place. -/
def strongest (l : Array Planet) (p : Vec) : Option Planet :=
  let pull (b : Planet) : Float := let d := b.at_ - p; b.mu/max 1 (d.dot d)
  l.foldl (init := none) fun m b => if m.all (pull · < pull b) then some b else m

/-- The angle from the nose to a direction on the ground in degrees, positive to the left. -/
def turnTo (t : Thing) (d : Vec) (up : Vec := Vec.up) : Float :=
  let n := (level up t.frame.ex).unit
  let d := level up d
  Angle.degrees ((up.dot (n.cross d)).atan2 (n.dot d))

/-- The angle of a direction above the horizon in degrees. -/
def rising (d : Vec) (up : Vec := Vec.up) : Float := Angle.degrees (bound (-1) 1 (d.dot up/max 1e-6 d.length)).asin

/-- Two forces that turn a thing and do not move it. The torque is in newton meters. -/
def torque (i : Id) (t : Thing) (m : Vec) : Array Change :=
  let n := m.length
  if n < 1e-9 then #[] else
  let d := (m.scale (1/n)).across
  let f := (m.cross d).scale 0.5
  #[.push i f (some (t.at_ + d)),.push i (-f) (some (t.at_ - d))]

/-- Read a table of pairs in rising order. Between two pairs the value changes evenly. -/
def table : List (Float × Float) → Float → Float
  | [],_ => 0
  | [(_,y)],_ => y
  | (a,y) :: (b,z) :: l,x => if x ≤ a then y else if x ≤ b then y + (z-y)*(x-a)/max 1e-9 (b-a) else table ((b,z) :: l) x

/-- Some dice that stay the same for one second. Use them for the errors of a hand. -/
def moment (w : World) (i : Id) (beat : Float := 1) : Lab.Dice := .ofSeed (w.seed*1000003 + i*7919 + (w.time/beat).floor.toUInt64.toNat)

/-- A number from -1 to 1. -/
def shaky (d : Lab.Dice) : Float × Lab.Dice := let (n,d) := d.roll 2001; (n.real/1000 - 1,d)

/-- The thing that a driver moves: itself, or the vehicle if the driver has the first seat. -/
def driven (w : World) (i : Id) (t : Thing) : Option Id := match t.on with
  | none => some i
  | some (v,_) => if 0 < t.tie v "seat" && w.things.zipIdx.all (fun (u,j) => j == i || u.gone || !(u.on.any (·.1 == v)) || u.tie v "seat" ≤ 0 || t.tie v "seat" < u.tie v "seat") then some v else none

/-- The direction in which a shot with a speed in m/s meets something that moves evenly, and the seconds until then. `gap` and `drift` are the place and the velocity of the target against the
shooter. -/
def leadShot (gap drift : Vec) (speed : Float) : Option (Vec × Float) :=
  let a := drift.dot drift - speed*speed
  let b := 2*gap.dot drift
  let c := gap.dot gap
  let time : Option Float := if a.abs < 1e-6 then (if b < 0 then some (-c/b) else none) else
    let d := b*b - 4*a*c
    if d < 0 then none else
    let (x,y) := ((-b - d.sqrt)/(2*a),(-b + d.sqrt)/(2*a))
    let (x,y) := if x < y then (x,y) else (y,x)
    if 0 < x then some x else if 0 < y then some y else none
  time.map fun s => ((gap + drift.scale s).unit,s)

/-- The velocity that a shot of a thing starts with, besides its own speed: the one of what the thing stands on. -/
def carried (t : Thing) : Vec := (t.support.map (·.velocity)).getD {}

/-- The direction for a gun at `p` that hits something at the distance `gap` with the velocity `drift` against the start of the shot, as `carried` tells it. It holds over the target for the fall of
the shot, and it misses by chance with errors up to `error` degrees that stay for half a second. -/
def gunAim (w : World) (i : Id) (p gap drift : Vec) (speed error : Float) : Vec :=
  let (way,time) := (leadShot gap drift speed).getD (gap.unit,gap.length/max 1 speed)
  let (a,d) := shaky (moment w i 0.5)
  let high := (Angle.radians (error*(shaky d).1)).tan + 0.5*(w.pull p).length*time/max 1 speed
  (way + way.across.scale ((Angle.radians (error*a)).tan) + (w.up p).scale high).unit

/-- The gates of a course in their order. A gate has the fact `course` with the name of the course and the stat `gate` with its number from one. Its first axis points the way through it. Gates with
the same number stand on different ways, and one of them is enough. -/
def gatesOf (w : World) (course : String) : Array (Array (Id × Thing)) :=
  ((w.things.zipIdx.filterMap fun (t,i) => if !t.gone && 0 < t.base "gate" && t.fact? "course" == some course then some (i,t) else none).qsort fun a b => a.2.base "gate" < b.2.base "gate").foldl
    (init := #[]) fun l g => if (l.back?.bind (·[0]?)).any fun b => b.2.base "gate" == g.2.base "gate" then l.modify (l.size-1) (·.push g) else l.push #[g]

/-- The gate of a group that is nearest to a place. -/
def nearestGate (l : Array (Id × Thing)) (p : Vec) : Id × Thing := l.foldl (fun m g => if (g.2.at_ - p).length < (m.2.at_ - p).length then g else m) (l.getD 0 default)

/-- Levers that need time. The order with the name of a meter moves this meter toward `amount`, by the stat `rate:NAME` in a second, for example flaps, sails, wheels or an engine that runs up. The
rule keeps the goal, so one order is enough. Without the stat a lever moves by one in a second. -/
def levers (names : List String := ["gas","flaps","gear","canvas","chute","ballast"]) : Rule (List (Id × String × Float)) := .keep "levers" (fun _ => []) fun w goals => Id.run do
  let mut goals := goals
  for o in w.orders do
    if names.contains o.verb && (w.thing? o.who).any (fun t => (t.meter? o.verb).isSome) then
      goals := (o.who,o.verb,o.amount) :: goals.filter fun (i,n,_) => !(i == o.who && n == o.verb)
  let mut out := #[]
  let mut left := []
  for (i,n,x) in goals do
    let some m := (w.thing? i).bind (·.meter? n) | continue
    let x := bound m.least m.most x
    let most := w.stat i ("rate:" ++ n) 1*w.tick*w.pace i
    let way := bound (-most) most (x - m.value)
    if way != 0 then
      out := out.push (.fill i n way)
      left := (i,n,x) :: left
  return (out,left)

end Gamelib.World.Rules.Vehicles
