import Gamelib.World.Rules.VehiclesTools

/-! Computer drivers for anything that moves. They give the same orders as a player: `go` and `fire`. So one driver runs on legs, drives a car, steers a ship or flies, and the vehicle or its
autopilot turns `go` into its levers.

A driver has the fact `mind` with the name of an entry in the list. It can be the vehicle itself or the rider in its first seat.

* `racers` takes the gates of the fact `course` in their order. It looks at the next gates, brakes before a corner, cuts it within the gates, goes around walls, others and edges, drives back when it
  is stuck, and stops in an area of the kind `pit` when a meter gets low. The order `pit` with a tire and an amount of the first meter in `cares` also calls it in, for example by the rule `stops`.
* `hunters` seeks the nearest enemy that it sees or remembers, by the facts `seen:ID`. It leads its aim, holds a distance and an angle to the enemy, fires, and flees when it is weak.

Limits: a racer knows the gates, and it sees the land only some seconds ahead. It does not read the speed that the vehicle can reach: its settings tell it. -/

namespace Gamelib.World.Rules.Vehicles
open Blockout (Vec)

/-- A driver of a course. `top` in m/s is the speed of the order `go` with the length one, `corner` and `slow` are the accelerations in m/s² that the vehicle bears in a turn and under the brake, and
`trust` is the part of them that the driver uses, times `wets` in an area of the kind `wet`. `cuts` is the part of the best line. `wobble` is the error of the hands in degrees, and `lapse` the
chance in a second to brake `late` seconds too late. `react` is the delay of each order in seconds. `looks` is the seconds that the driver looks ahead. At the part `pit` of a meter in `cares` the
driver stops for a service. -/
structure Racer where
  name : String
  top : Float := 40
  corner : Float := 8
  slow : Float := 7
  trust : Float := 0.85
  wets : Float := 0.45
  cuts : Float := 0.8
  wobble : Float := 1
  lapse : Float := 0.03
  late : Float := 0.3
  react : Float := 0
  looks : Float := 1.2
  cares : List String := ["fuel","tread"]
  pit : Float := 0.15
  deriving Repr, BEq, Inhabited

/-- What a racer keeps in mind: the seconds without a way, the seconds left of driving back, whether a service goes on, and the tire and the fuel that somebody wants for it. -/
structure Wheelman where
  who : Id
  stuck : Float := 0
  back : Float := 0
  service : Bool := false
  wish : Option (String × Float) := none
  deriving Repr, BEq, Inhabited

/-- The way that is free nearest to `way`, within `far` meters. Something flat under the body, such as a ramp, does not stop it. A body on land does not go over an edge. -/
def clearWay (w : World) (i : Id) (t : Thing) (way : Vec) (far : Float) (goal : Option Id := none) : Option Vec :=
  let land := t.support.isSome || 0 < w.stat i "wheels"
  let skip (k : Id) : Bool := k == i || some k == goal || root w.things k == i || !(w.things.getD k default).solid
  let up := w.up t.at_
  let free (d : Vec) : Bool :=
    ([0.0,-0.5] : List Float).all (fun h => match w.ray (t.at_ + up.scale (h*t.reach*(if land then 0.3 else 1))) d far skip with | some s => 0.6 < s.normal.dot up | none => true) &&
    (!land || (w.ray (t.at_ + d.scale (min far (t.reach + 4)) + up) (-up) (t.reach + 8) skip).isSome)
  ([0,12,-12,25,-25,45,-45,70,-70] : List Float).findSome? fun a => let d := Blockout.Frame.spin up a way; if free d then some d else none

/-- The greatest speed now for a way through points, so that the vehicle can still brake for each corner. -/
def paceOf (r : Racer) (p : Vec) (gates : List Vec) : Float :=
  let rec go (at_ : Vec) (far : Float) (best : Float) : List Vec → Float
    | a :: b :: l =>
      let (x,y) := (a - at_,b - a)
      let turn := (bound (-1) 1 (x.unit.dot y.unit)).acos
      -- The widest curve that touches both straight parts.
      let radius := 0.5*min x.length y.length/max 1e-3 (turn/2).tan
      let v := (r.trust*r.corner*radius).sqrt
      let far := far + x.length
      go a far (min best (v*v + 2*r.trust*r.slow*max 0 (far - 0.3*min x.length y.length)).sqrt) (b :: l)
    | _ => best
  go p 0 r.top gates

def racers (list : List Racer) : Rule (Array Wheelman) := .keep "racers" (fun _ => #[]) fun w old => Id.run do
  let mut out := #[]
  let mut next := #[]
  let mut known : List (String × Array (Array (Id × Thing))) := []
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.facts.isEmpty then continue
    let some r := (t.fact? "mind").bind fun n => list.find? (·.name == n) | continue
    let some v := driven w i t | continue
    let u := w.things.getD v default
    let r := if (w.areasAt "wet" u.at_).isEmpty then r else {r with trust := r.trust*r.wets}
    let some course := (u.fact? "course").or (t.fact? "course") | continue
    if known.all (·.1 != course) then known := (course,gatesOf w course) :: known
    let gates := (known.lookup course).getD #[]
    if gates.isEmpty || 0 < w.stat v "waits" then continue
    let mut m := (old.find? (·.who == i)).getD {who := i}
    let order (o : Order) : Change := if r.react ≤ 0 then .order {o with who := i} else .later r.react (.order {o with who := i})
    let count := match u.meter? "gates" with | some c => if c.most ≤ c.value then none else some c.value.toUInt64.toNat | none => some 0
    let some count := count | next := next.push m; continue
    let p := u.at_
    let up := w.up p
    let speed := u.velocity.length
    -- A service.
    let parts (n : String) : List Meter := u.meters.filterMap fun (k,x) => if k == n || k.startsWith (n ++ ":") then some x else none
    let low := r.cares.any fun n => (parts n).any fun k => k.value < r.pit*k.most
    if let some o := (w.order? v "pit").or (w.order? i "pit") then m := {m with service := true,wish := some (o.what,o.amount)}
    let full := r.cares.zipIdx.all fun (n,k) => (parts n).all fun x => (match k,m.wish with | 0,some (_,a) => min a (0.97*x.most) | _,_ => 0.97*x.most) ≤ x.value
    let fitted := m.wish.all fun (n,_) => n == "" || u.fact? "tire" == some n
    if low then m := {m with service := true}
    if full && fitted then m := {m with service := false,wish := none}
    if m.service then
      if let some a := w.areas.find? (·.kind == "pit") then
        let d := level up (a.at_ - p)
        let inside := a.holds w.gravity w.time p
        let way := (clearWay w v u d.unit (min d.length 15)).getD d.unit
        if inside then out := out.push (order {who := i,verb := "go"})
        if inside && !fitted then out := out.push (order {who := i,verb := "fit",what := (m.wish.map (·.1)).getD ""})
        if !inside then out := out.push (order {who := i,verb := "go",aim := way.scale (bound 0.05 1 ((1.4*r.trust*r.slow*max 0 (d.length - min a.size.x a.size.y/4)).sqrt/r.top))})
        next := next.push m
        continue
    if 0 < m.back then
      out := out ++ #[order {who := i,verb := "gas",amount := -1},order {who := i,verb := "steer",amount := if i % 2 == 0 then 0.6 else -0.6}]
      next := next.push {m with back := m.back - w.tick}
      continue
    let gate (k : Nat) : Thing := (nearestGate (gates.getD ((count + k) % gates.size) #[]) p).2
    let (hand,dice) := shaky (moment w i)
    let (chance,_) := dice.roll 1000
    let late := if chance.real < 1000*r.lapse then r.late else 0
    -- The place in the gate on the straight way to the gate after it.
    let through (from_ : Vec) (g after : Thing) : Vec :=
      let (a,b) := (g.frame.toLocal from_,g.frame.toLocal after.at_)
      let y := if (a.x - b.x).abs < 0.1 then 0 else a.y + (b.y - a.y)*a.x/(a.x - b.x)
      let half := match (g.parts.getD 0 default).shape with | .box s => max 0 (s.y/2 - u.reach) | _ => 0
      g.frame.toWorld ⟨0,r.cuts*bound (-half) half y,0⟩
    let low := u.upright || 0 < w.stat v "wheels"
    let goal := through p (gate 0) (gate 1)
    let d := goal - p
    -- Close to the gate the driver already looks through it.
    let d := if d.length < 0.25*speed + u.reach then (gate 1).at_ - p else d
    let d := if low then level up d else d
    let pace := paceOf r (p + u.velocity.scale (-late)) (goal :: [1,2,3].map fun k => (gate k).at_)
    let way := Blockout.Frame.spin up (r.wobble*hand) d.unit
    let sight := clearWay w v u way (min d.length (u.reach + 3 + r.looks*speed))
    let pace := if sight.any (fun s => 0.95 < s.dot way) then pace else min pace (max 3 (0.6*speed))
    out := out.push (order {who := i,verb := "go",aim := (sight.getD way).scale (bound 0.05 1 (pace/r.top))})
    let stuck := if speed < 0.5 then m.stuck + w.tick else 0
    next := next.push (if 2 < stuck then {m with stuck := 0,back := 1.5} else {m with stuck})
  return (out,next)

/-! ## Hunters -/

/-- A captain or a pilot of a fight. `shot` is the speed of its shots in m/s, `range` the greatest distance of a shot in meters, and `near` the distance that it wants to keep. `side` is the angle in
degrees between its nose and the enemy near this distance: zero for a fighter and 90 for a ship with guns at its sides. It fires with the verb `verb` and the weapon `arm` when the enemy is at most
`cone` degrees beside this angle. `free` guns fire in each direction. `error` is the error of the aim in degrees. Below the part `brave` of its health it flees. It remembers an enemy for `recalls`
seconds. -/
structure Hunter where
  name : String
  shot : Float := 300
  range : Float := 800
  near : Float := 100
  side : Float := 0
  cone : Float := 4
  free : Bool := false
  verb : String := "fire"
  arm : String := ""
  error : Float := 1
  brave : Float := 0.25
  recalls : Float := 60
  deriving Repr, BEq, Inhabited

def hunters (list : List Hunter) : Rule Unit := .of "hunters" fun w => Id.run do
  let mut out := #[]
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.facts.isEmpty then continue
    let some r := (t.fact? "mind").bind fun n => list.find? (·.name == n) | continue
    -- Somebody on another seat shoots and leaves the way to the driver.
    let drives := driven w i t
    let some v := drives.or (t.on.map (·.1)) | continue
    let u := w.things.getD v default
    let p := u.at_
    let up := w.up p
    -- The nearest enemy: seen now, or where somebody told of it.
    let mut best : Option (Id × Vec × Vec × Bool) := none
    for (f,x) in t.facts ++ u.facts do
      if f.startsWith "seen:" then
        if let (some j,[some a,some x,some y,some z]) := ((f.drop 5).toNat?,(x.splitOn " ").map String.toInt?) then
          if w.time < a.real/100 + r.recalls && w.hostile i j && (w.thing? j).isSome then
            let q : Vec := ⟨x.real/100,y.real/100,z.real/100⟩
            if best.all fun (_,b,_) => (q - p).length < (b - p).length then best := some (j,q,{},false)
    for (j,q) in w.all do
      if 0 < q.mass && q.on.isNone && j != v && w.hostile i j && (best.all fun (_,b,_,s) => !s || (q.at_ - p).length < (b - p).length) && (w.sees v j || (v != i && w.sees i j))
          then best := some (j,q.at_,q.velocity,true)
    let some (j,q,vel,seen) := best | continue
    let gap := q - p
    let far := gap.length
    let weak (x : Thing) : Bool := (x.meter? "health").any fun m => m.value < r.brave*m.most
    let way := ((leadShot gap (vel - carried t) r.shot).map (·.1)).getD gap.unit
    -- The ship turns its side to the enemy when it is near, and goes straight to it from far away.
    let turn := (if 0 ≤ (u.frame.ex.cross gap).dot up then -1 else 1)*r.side*bound 0 1.4 (r.near/max 1 far)
    let go := if weak t || weak u then -(gap.unit) else if r.side == 0 then (if far < r.near then (way + u.frame.ey).unit else way) else Blockout.Frame.spin up turn gap.unit
    let go := (clearWay w v u go (u.reach + 3 + 1.5*u.velocity.length) (some j)).getD go
    if drives.isSome then out := out.push (.order {who := i,verb := "go",aim := go})
    let off := Angle.degrees (bound (-1) 1 (u.frame.ex.dot way)).acos
    if seen && far ≤ r.range && (r.free || (off - r.side).abs ≤ r.cone) then
      let aim := gunAim w i p gap (vel - carried t) r.shot r.error
      out := out.push (.order {who := i,verb := r.verb,aim,target := some j,what := r.arm})
  return out

end Gamelib.World.Rules.Vehicles
