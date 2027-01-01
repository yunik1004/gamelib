import Gamelib.World.Rules.VehiclesTools

/-! Tricks with boards, bikes, skis, cars or the own body. The rules judge how a body really moved, so nobody orders a trick by its name.

A board is a body on small wheels or edges (rule `wheels`) that turns in the air by `gyro`. The rules here add the rest:
* `pops` lets a board jump by the order `jump`. The stat `pop` is the speed in m/s away from the ground. If the board has the meter `crouch`, a jump uses it up, and the speed is its part.
* `grinds` holds a body with the stat `grinds` on a thing with the stat `rail`, while the order `grind` lasts and both touch. The meter `balance` from -1 to 1 falls over without the roll of the
  order `stick`, and at its end the body slips to the side. The event `ground` tells the meters on the rail. Give the part of the rail a small `grip`, or it stops the body. On the rail the order
  `stick` does not turn the body.
* `tricks` watches all things with the stat `tricks` from the moment at which they touch nothing. The event `trick` names the turns, for example `360 flip`, and its amount is the points. A landing
  on the side or across the way gives the event `botched`.
* `poses` are figures in the air, such as grabs, `manuals` a ride on two wheels, `gaps` flights from one named area to another one, and `surges` makes a body faster that pumps through a curve.
* `chains` adds the points of tricks that follow each other, with a multiplier and with less for a repeated trick. It fills the meter `score` and gives the event `chain`.

Limits: the three turns of a flight are sums around the own axes of the body. A figure changes no shape of the body. -/

namespace Gamelib.World.Rules.Vehicles
open Blockout (Vec)

/-- The body has wheels or its own surface on something. -/
private def grounded (w : World) (i : Id) (t : Thing) : Bool := t.support.isSome || 0 < w.stat i "wheels"

/-- Jumps. The order `crouch` fills the meter `crouch` within `legs` seconds. -/
def pops (legs : Float := 0.35) : Rule Unit := .each "pops" (fun t => 0 < t.base "pop" && t.on.isNone) fun w i t =>
  let bends := if (w.order? i "crouch").isNone then #[] else match t.meter? "crouch" with | some m => #[.fill i "crouch" (m.most*w.tick/legs)] | none => #[]
  bends ++ if (w.order? i "jump").isNone || !grounded w i t then #[] else
  let part := match t.meter? "crouch" with | some m => m.value/max 1e-9 m.most | none => 1
  if part ≤ 0.05 then #[] else
  let n := (t.frame.ez + w.up t.at_).unit
  #[.kick i (n.scale (w.stat i "pop"*part)),.fill i "crouch" (-1e9),.event {kind := "jump",who := some i,at_ := t.at_}]

/-- The direction of a rail: its longest axis. -/
private def railWay (r : Thing) : Vec := match r.parts[0]? with
  | some p => let f := p.place r; match p.shape with
    | .box s => if s.y ≤ s.x && s.z ≤ s.x then f.ex else if s.z ≤ s.y then f.ey else f.ez
    | _ => f.ez
  | none => r.frame.ex

/-- A body on a rail: the way so far, the speed of the balance and the seconds. -/
structure Grind where
  who : Id
  rail : Id
  way : Float := 0
  sway : Float := 0
  time : Float := 0
  deriving Repr, Inhabited

/-- `tip` is how fast a lost balance grows in 1/s², `arms` the strength of the arms and `shake` the errors. After `tire` seconds the balance is twice as hard. -/
def grinds (tip : Float := 3) (arms : Float := 9) (shake : Float := 0.5) (tire : Float := 4) : Rule (Array Grind) := .keep "grinds" (fun _ => #[]) fun w old => Id.run do
  let mut out := #[]
  let mut next := #[]
  let mut dice := w.dice "grinds"
  for o in w.orders do
    if o.verb != "grind" then continue
    let some t := w.thing? o.who | continue
    if w.stat o.who "grinds" ≤ 0 || t.on.isSome then continue
    let rail := w.touches.findSome? fun c => if c.a == o.who && 0 < w.stat c.b "rail" then some c.b else if c.b == o.who && 0 < w.stat c.a "rail" then some c.a else none
    let was := old.find? (·.who == o.who)
    -- A short hop on a rough rail does not end the ride.
    let some r := rail.or (was.bind fun g => if (w.near t.at_ (t.reach + 0.1) fun i _ => i == g.rail).isEmpty then none else some g.rail) | continue
    let some u := w.thing? r | continue
    let g := was.getD {who := o.who,rail := r}
    let e := railWay u
    let way := t.velocity.dot e
    let off := (t.at_ - u.at_) - e.scale ((t.at_ - u.at_).dot e)
    let up := w.up t.at_
    let side := up.cross e |>.unitOr t.frame.ey
    let (n,d) := shaky dice
    dice := d
    let lean := t.level "balance"
    let hard := (1 + g.time/tire)/w.stat o.who "grinds"
    let lever := ((w.order? o.who "stick").map (·.aim.x)).getD 0
    let sway := g.sway + (tip*hard*lean + arms*bound (-1) 1 lever)*w.tick + shake*hard*n*w.tick.sqrt
    if was.isNone then out := out ++ #[.meter o.who "balance" (some ⟨0.1*n,1,-1⟩),.event {kind := "grind",who := some o.who,whom := some r,at_ := t.at_}]
    else out := out.push (.fill o.who "balance" (sway*w.tick))
    if 1 ≤ lean.abs && was.isSome then
      out := out ++ #[.kick o.who (side.scale (if 0 < lean then -1.5 else 1.5)),.meter o.who "balance" none,.event {kind := "botched",who := some o.who,at_ := t.at_,what := "grind"}]
      continue
    -- The feet keep the board over the rail.
    out := out ++ #[.push o.who (side.scale (t.mass*(-60*off.dot side - 12*t.velocity.dot side))),.mark {who := o.who,stat := "gyro",times := 0}] ++
      torque o.who t ((t.frame.ez.cross up).scale (40*t.mass*(max t.inertia.x t.inertia.y)))
    next := next.push {g with way := g.way + way.abs*w.tick,sway,time := g.time + w.tick}
  for g in old do
    if next.all (·.who != g.who) then
      if let some t := w.thing? g.who then
        out := out ++ #[.meter g.who "balance" none,.event {kind := "ground",who := some g.who,whom := some g.rail,at_ := t.at_,amount := g.way,what := ((w.thing? g.rail).map (·.name)).getD ""}]
  return (out,next)

/-- The points of a trick: for a half turn, for how much more each further one brings, for a flip, for a roll and for each meter of height. `hop` is the least time in the air in seconds, and `skew`
the greatest error in degrees of a landing across the way. A landing with an error loses up to the part `rough`. A flight that began backward counts `back` times. -/
structure Prices where
  turn : Float := 100
  rise : Float := 50
  flip : Float := 400
  roll : Float := 450
  height : Float := 100
  hop : Float := 0.3
  skew : Float := 45
  rough : Float := 0
  back : Float := 1
  deriving Repr, BEq, Inhabited

/-- A body in the air: the start, the greatest height over it and the sums of its turns around the own axes in degrees. -/
structure AirTurns where
  who : Id
  from_ : Vec
  top : Float
  time : Float := 0
  turns : Vec := {}
  back : Bool := false
  deriving Repr, Inhabited

private def whole (angle step : Float) : Nat := (angle.abs/step + 0.25).floor.toUInt64.toNat

/-- The name of the turns, such as `360 2 flips`. Each turn may miss a quarter of a step. -/
def AirTurns.name (f : AirTurns) : String :=
  let (h,y,x) := (whole f.turns.z 180,whole f.turns.y 360,whole f.turns.x 360)
  let many (n : Nat) (s : String) : List String := if n == 0 then [] else if n == 1 then [s] else [s!"{n} {s}s"]
  let l := (if h == 0 then [] else [toString (180*h)]) ++ many y "flip" ++ many x "roll"
  (if f.back then "switch " else "") ++ if l.isEmpty then "air" else " ".intercalate l

def AirTurns.points (f : AirTurns) (p : Prices) : Float :=
  let h := (whole f.turns.z 180).real
  (h*p.turn + p.rise*h*(h-1)/2 + (whole f.turns.y 360).real*p.flip + (whole f.turns.x 360).real*p.roll + (max 0 f.top).floor*p.height)*(if f.back then p.back else 1)

/-- A figure in the air, such as a grab: the time until it holds, the points, and the points for each second more. While it lasts, the stats in `marks` get a factor, for example `gyro` for a body
that makes itself small. -/
structure Pose where
  name : String
  time : Float := 0.2
  points : Float := 100
  more : Float := 200
  marks : List (String × Float) := []
  deriving Repr, BEq, Inhabited

/-- Figures in the air by the order `pose` with their name, for bodies with the stat `tricks`. The event `pose` tells each one that was held and let go in the air. Who still holds one at the landing
falls, with the event `botched`. The memory holds the seconds of each figure. -/
def poses (list : List Pose) : Rule (List (Id × String × Float)) := .keep "poses" (fun _ => []) fun w old => Id.run do
  let mut out := #[]
  let mut next := []
  let up (i : Id) (t : Thing) : Bool := !grounded w i t && w.touches.all fun c => c.a != i && c.b != i
  for o in w.orders do
    if o.verb != "pose" then continue
    let (some t,some p) := (w.thing? o.who,list.find? (·.name == o.what)) | continue
    if t.base "tricks" ≤ 0 || !up o.who t || next.any (·.1 == o.who) then continue
    let time := match old.find? (·.1 == o.who) with | some (_,n,s) => if n == p.name then s + w.tick else 0 | none => 0
    next := (o.who,p.name,time) :: next
    for (s,k) in p.marks do out := out.push (.mark {who := o.who,stat := s,times := k})
  for (i,n,time) in old do
    if next.any fun (j,m,_) => j == i && m == n then continue
    let (some t,some p) := (w.thing? i,list.find? (·.name == n)) | continue
    if !up i t then out := out.push (.event {kind := "botched",who := some i,at_ := t.at_,what := n})
    else if p.time ≤ time then out := out.push (.event {kind := "pose",who := some i,at_ := t.at_,what := n,amount := p.points + (p.more*(time - p.time)).floor})
  return (out,next)

/-- A balance on two wheels while the order `manual` lasts, for bodies with the stat `tricks`. The nose stands `lift` degrees high. The meter `balance` falls over as on a rail, here against the
pitch of the order `stick`. The event `ground` with the name `manual` tells the meters. -/
def manuals (lift : Float := 12) (tip : Float := 3) (arms : Float := 9) (shake : Float := 0.5) : Rule (Array Grind) := .keep "manuals" (fun _ => #[]) fun w old => Id.run do
  let mut out := #[]
  let mut next := #[]
  let mut dice := w.dice "manuals"
  for o in w.orders do
    if o.verb != "manual" then continue
    let some t := w.thing? o.who | continue
    if t.base "tricks" ≤ 0 || !grounded w o.who t then continue
    let was := old.find? (·.who == o.who)
    let g := was.getD {who := o.who,rail := o.who}
    let (n,d) := shaky dice
    dice := d
    let lean := t.level "balance"
    let lever := ((w.order? o.who "stick").map (·.aim.y)).getD 0
    let sway := g.sway + (tip*lean + arms*bound (-1) 1 lever)*w.tick + shake*n*w.tick.sqrt
    if was.isNone then out := out.push (.meter o.who "balance" (some ⟨0.1*n,1,-1⟩)) else out := out.push (.fill o.who "balance" (sway*w.tick))
    if was.isSome && 1 ≤ lean.abs then
      out := out ++ #[.meter o.who "balance" none,.event {kind := "botched",who := some o.who,at_ := t.at_,what := "manual"}]
      continue
    let up := ((t.support.map (·.normal)).getD (w.up t.at_))
    let error := Angle.radians lift - (bound (-1) 1 (t.frame.ex.dot up)).asin
    let arm := t.mass*t.inertia.y
    -- The balance lifts the nose against the pull at the lever of the rear wheels.
    out := out ++ #[.mark {who := o.who,stat := "gyro",times := 0}] ++ torque o.who t (t.frame.ey.scale (-(200*arm*error + 0.25*t.mass*(w.pull t.at_).length*t.reach) + -20*arm*t.spin.dot t.frame.ey))
    next := next.push {g with way := g.way + t.velocity.length*w.tick,sway,time := g.time + w.tick}
  for g in old do
    if next.all (·.who != g.who) then if let some t := w.thing? g.who then
      if t.level "balance" |>.abs |> (· < 1) then out := out ++ #[.meter g.who "balance" none,.event {kind := "ground",who := some g.who,at_ := t.at_,amount := g.way,what := "manual"}]
  return (out,next)

/-- A flight from one area to another one that has a name and points of its own. -/
structure Gap where
  name : String
  from_ : String
  to : String
  points : Float := 500
  deriving Repr, BEq, Inhabited

/-- Gaps between two areas, for bodies with the stat `tricks`. The memory holds the areas under each body at its last moment on the ground. -/
def gaps (list : List Gap) : Rule (List (Id × List String × Bool)) := .keep "gaps" (fun _ => []) fun w old => Id.run do
  let mut out := #[]
  let mut next := []
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.base "tricks" ≤ 0 || t.on.isSome then continue
    let down := grounded w i t || w.touches.any fun c => c.a == i || c.b == i
    let was := old.find? (·.1 == i)
    if !down then next := (i,(was.map (·.2.1)).getD [],true) :: next; continue
    let here := (w.areas.filter (·.holds w.gravity w.time t.at_)).toList.map (·.name)
    if let some (_,l,true) := was then
      for g in list do if l.contains g.from_ && here.contains g.to then out := out.push (.event {kind := "gap",who := some i,at_ := t.at_,what := g.name,amount := g.points})
    next := (i,here,false) :: next
  return (out,next)

/-- A rider who stretches the legs where the ground curves up gets faster: the order `pump` on a body with the stat `pumping`, which is the part of the load above the weight that turns into a push
ahead. -/
def surges : Rule (List (Id × Vec)) := .keep "surges" (fun _ => []) fun w old => Id.run do
  let mut out := #[]
  let mut next := []
  for o in w.orders do
    if o.verb != "pump" then continue
    let some t := w.thing? o.who | continue
    let k := w.stat o.who "pumping"
    if k ≤ 0 || !grounded w o.who t then continue
    next := (o.who,t.velocity) :: next
    if let some (_,v) := old.find? (·.1 == o.who) then
      -- Only the turn of the velocity counts, and not a hit.
      let load := (t.velocity - v).scale (1/w.tick) |>.dot t.frame.ez
      if 1 < t.velocity.length then out := out.push (.push o.who (t.velocity.unit.scale (t.mass*k*bound 0 30 load)))
  return (out,next)

def tricks (p : Prices := {}) : Rule (Array AirTurns) := .keep "tricks" (fun _ => #[]) fun w old => Id.run do
  let mut out := #[]
  let mut next := #[]
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.base "tricks" ≤ 0 || t.on.isSome then continue
    let touches := w.touches.any fun c => (c.a == i || c.b == i) && (w.things.getD (if c.a == i then c.b else c.a) default).solid
    let was := old.find? (·.who == i)
    if !grounded w i t && !touches then
      let f := was.getD {who := i,from_ := t.at_,top := 0,back := t.velocity.dot t.frame.ex < -1}
      let s := t.frame.dirLocal t.spin
      let k := Angle.degrees (w.tick*w.pace i)
      next := next.push {f with top := max f.top ((t.at_ - f.from_).dot (w.up t.at_)),time := f.time + w.tick,turns := f.turns + s.scale k}
    else if let some f := was then
      if f.time < p.hop then continue
      let up := w.up t.at_
      let v := level up t.velocity
      let off := if v.length < 1 then 0 else let a := Angle.degrees ((((level up t.frame.ex).unit.dot v.unit).abs)).acos; if a.isNaN then 0 else a
      let normal := ((t.support.map (·.normal)).getD up)
      let good := 0.5 < t.frame.ez.dot normal && off ≤ p.skew
      -- A small hop is not a trick.
      if good && f.points p ≤ 0 then continue
      out := out.push (.event {kind := if good then "trick" else "botched",who := some i,at_ := t.at_,amount := if good then f.points p*(1 - p.rough*off/max 1 p.skew) else 0,what := f.name})
  return (out,next)

/-- An open chain: the points, the multiplier, the seconds since the last trick and the counts of all tricks so far. -/
structure Streak where
  who : Id
  points : Float := 0
  times : Float := 0
  quiet : Float := 0
  seen : List (String × Nat) := []
  deriving Repr, Inhabited

/-- Tricks in a row. `link` is the seconds after a trick that end the chain, `fading` the worth of a trick at its first, second and further time, and `most` the greatest multiplier. A rail gives
`rail` points and `meter` more for each meter. The events `pose` and `gap` count as tricks. The events `botched` and `unseated` lose the open chain. -/
def chains (link : Float := 1.5) (fading : List Float := [1,0.75,0.5,0.25,0.1]) (most : Float := 10) (rail : Float := 100) (meter : Float := 20) : Rule (Array Streak) :=
    .keep "chains" (fun _ => #[]) fun w old => Id.run do
  let mut out := #[]
  let mut all := old
  for e in w.events do
    if ["trick","ground","pose","gap"].contains e.kind then
      let some i := e.who | continue
      let s := (all.find? (·.who == i)).getD {who := i}
      let name := if e.kind == "ground" then "grind " ++ e.what else e.what
      let points := if e.kind == "ground" then (if e.amount < 1 then 0 else rail + meter*e.amount.floor) else e.amount
      if points ≤ 0 then continue
      let n := (s.seen.lookup name).getD 0
      let worth := (fading[n]?).getD ((fading.getLast?).getD 1)
      let times := min most (if s.times == 0 then 1 else s.times + worth)
      let seen := (name,n+1) :: s.seen.filter (·.1 != name)
      all := (all.filter (·.who != i)).push {s with points := s.points + points*worth,quiet := 0,times,seen}
    else if e.kind == "botched" || e.kind == "unseated" then
      all := all.map fun s => if e.who == some s.who || e.whom == some s.who then {s with points := 0,times := 0} else s
  let mut next := #[]
  for s in all do
    let some t := w.thing? s.who | continue
    let quiet := if grounded w s.who t && (w.order? s.who "grind").isNone then s.quiet + w.tick else s.quiet
    if 0 < s.points && link < quiet then
      let score := (s.points*s.times).floor
      out := out ++ #[.fill s.who "score" score,.event {kind := "chain",who := some s.who,at_ := t.at_,amount := score}]
      next := next.push {s with points := 0,times := 0,quiet := 0}
    else next := next.push {s with quiet}
  return (out,next)

end Gamelib.World.Rules.Vehicles
