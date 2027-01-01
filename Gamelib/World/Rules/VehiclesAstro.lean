import Gamelib.World.Rules.VehiclesSpace

/-! An autopilot for spacecraft. It reads the place, the speed and the planet that pulls most, and it gives the orders `stick`, `gas` and `push`. Its rules for the body are `gyro`, `motors` and
`jets`.

* `orbit` with a height in meters rises from the ground, or from a lower orbit, to a circle at this height.
* `land` brakes late and comes down softly on the planet, or near the thing in `target`.
* `dock` goes to the thing in `target`, matches its speed and asks for the joint `weld` with the order `join`. From far away around the same planet it first looks for the cheapest start and flight
  within the next turn, waits for it, burns, and corrects the flight on the way. If the target has the stat `port`, the ship goes around it to the port, turns its nose into it and gives the order
  `berth` of the rule `ports`. This needs the stat `jets`.
* `go` changes the velocity toward `aim` times `top`.

The rule `hastens` makes the steps of the world longer while nothing happens, so that a long flight takes few steps.

Limits: for trips between planets take the days and the burns from `bestVoyage` and `windows`. The autopilot knows nothing of air: a fast climb through thick air wastes fuel. -/

namespace Gamelib.World.Rules.Vehicles
open Blockout (Vec)

/-- A ship. `power` is the acceleration in m/s² at full gas with the mass in the stat `full`, and zero stands for a ship that has only jets. `top` is its speed in m/s for the order `go`, and `close`
the greatest speed of an approach. `touch` is the speed at the ground. Farther than `near` meters, `dock` plans a flight. `wobble` is the error of the nose in degrees, and `eye` the error of a seen
place as a part of its distance. -/
structure Craft where
  stat : String
  power : Float := 20
  top : Float := 200
  close : Float := 50
  touch : Float := 1
  near : Float := 2000
  wobble : Float := 0
  eye : Float := 0
  deriving Repr, BEq, Inhabited

/-- The order `stick` that turns the nose to a direction. -/
def pointing (t : Thing) (d : Vec) (hand : Float := 2) : Vec :=
  let e := t.frame.dirLocal (t.frame.ex.cross d)
  let n := e.length
  let e : Vec := if 0 ≤ t.frame.ex.dot d then e else if n < 0.05 then ⟨0,1,0⟩ else e.scale (1/n)
  let s := t.frame.dirLocal t.spin
  ⟨bound (-1) 1 (-s.x),bound (-1) 1 (-hand*e.y + 0.3*s.y),bound (-1) 1 (hand*e.z - 0.3*s.z)⟩

/-- The plan of a flight to a target: the seconds of its start and of its arrival. -/
structure Meeting where
  who : Id
  target : Id
  depart : Float
  arrive : Float
  deriving Repr, BEq, Inhabited

/-- The cheapest flight between two bodies around one planet, as the seconds until its start and its length. Both places and velocities are against the planet, and no flight goes below `floor`. -/
def meeting (mu floor : Float) (p v q u : Vec) : Option (Float × Float) := Id.run do
  let period := min (orbit mu p v).period (orbit mu q u).period
  if 1e12 < period then return none
  let axis := p.cross v
  let mut best : Option (Float × Float × Float) := none
  for i in [0:16] do
    let wait := period*i.real/16
    let (a,va) := coast mu p v wait
    for k in [1:16] do
      let time := period*k.real/16
      let (b,vb) := coast mu q u (wait + time)
      let some (x,y) := lambert mu a b time axis | continue
      -- On the way down through the lowest point the flight must stay over the ground.
      let falls := (a.dot x < 0 && 0 < b.dot y) || period/2 < time
      if falls && (orbit mu a x).low < floor then continue
      let cost := (x - va).length + (vb - y).length
      -- Of two flights with nearly the same price the earlier one wins.
      let cost := cost*(1 + 0.02*(wait + time)/period)
      if best.all (cost < ·.1) then best := some (cost,wait,time)
  return best.map (·.2)

/-- The meters between the surfaces of two things on the line between them. -/
private def surfaces (w : World) (i j : Id) (t u : Thing) : Float :=
  let d := u.at_ - t.at_
  let edge (p e : Vec) (k : Id) : Float := ((w.ray p e d.length fun n => root w.things n != k).map (·.way)).getD d.length
  max 0 (edge t.at_ d.unit j + edge u.at_ (-d.unit) i - d.length)

def astro (list : List Craft) : Rule (List Meeting) := .keep "astro" (fun _ => []) fun w old => Id.run do
  let mut out := #[]
  let mut next := []
  let big := planetsOf w
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.on.isSome then continue
    let some c := list.find? fun c => 0 < t.base c.stat | continue
    let planet := strongest big t.at_
    let g : Vec := match planet with | some b => let d := b.at_ - t.at_; d.unit.scale (b.mu/max 1 (d.dot d)) | none => ⟨0,0,-w.gravity⟩
    let power := c.power*t.base "full" t.mass/t.mass
    let jets := w.stat i "jets"
    -- The levers for an acceleration. `hold` keeps the nose there also without a burn.
    let burn (a : Vec) (hold : Bool := true) : Array Change :=
      let push (b : Vec) : Array Change := if jets ≤ 0 then #[] else #[.order {who := i,verb := "push",aim := t.frame.dirLocal (b.scale (1/jets))}]
      if c.power ≤ 0 then push a else
      let n := a.length
      let d := if n < 1e-6 then t.frame.ex else a.scale (1/n)
      let d := if c.wobble == 0 then d else let (x,y) := shaky (moment w i 5); Blockout.Frame.spin d (180*(shaky y).1) (Blockout.Frame.spin d.across (c.wobble*x) d)
      let lined := 0.97 < t.frame.ex.dot d
      let gas := if lined then bound 0 1 (n/power) else 0
      (if !hold && n < 0.02*power then #[] else #[.order {who := i,verb := "stick",aim := pointing t d}]) ++ #[.order {who := i,verb := "gas",amount := gas}] ++ push (a - t.frame.ex.scale (gas*power))
    if let some o := w.order? i "orbit" then
      let some b := planet | continue
      let mu := b.mu
      let p := t.at_ - b.at_
      let v := t.velocity - b.velocity
      let goal := b.radius + o.amount
      let up := p.unit
      let s := orbit mu p v
      let along := v - up.scale (v.dot up)
      let east := if 1 < along.length then along.unit else (if o.aim.length < 0.01 then b.axis.cross up else o.aim - up.scale (o.aim.dot up)).unitOr up.across
      if s.high < 0.999*goal && s.low < 0.98*goal then
        -- Rise, and lean over more and more.
        let angle := Angle.radians (90*(1 - 0.95*(bound 0 1 ((p.length - b.radius)/o.amount)).sqrt))
        out := out ++ burn ((up.scale angle.sin + east.scale angle.cos).scale power)
      else
        -- At the highest point, make the orbit round.
        let error := east.scale (circular mu p.length) - v
        let climb := v.dot up
        let drop := max 0 (g.length - along.dot along/p.length)
        let near := climb ≤ max 1 (drop*(error.length/power/2 + 2))
        out := out ++ burn (if near && 0.002*circular mu p.length < error.length then error.unit.scale (min power error.length) + up.scale (if climb < 0 then drop else 0) else {}) false
    else if let some o := w.order? i "land" then
      if t.support.isSome || w.touches.any (fun c => c.a == i || c.b == i) then
        out := out.push (.order {who := i,verb := "gas",amount := 0})
        continue
      let up := -(g.unit)
      let site := o.target.bind w.thing?
      let high := match w.ray t.at_ (-up) 5000 fun k => k == i || root w.things k == i with
        | some s => s.way - t.reach
        | none => match planet with | some b => (t.at_ - b.at_).length - b.radius - t.reach | none => 5000
      let v := t.velocity - ((planet.map fun b => match b.who.bind w.thing? with | some u => u.speedAt t.at_ | none => b.velocity).getD {})
      let spare := max 0.5 (0.6*(power - g.length))
      let fall := (2*spare*max 0 high).sqrt + c.touch
      let side : Vec := match site with
        | some s => let d := s.at_ - t.at_; let d := d - up.scale (d.dot up); if d.length < 1 then {} else d.unit.scale (min (0.3*fall) (0.3*spare*d.length).sqrt)
        | none => {}
      let error := side - up.scale fall - v
      -- Falling needs no fuel.
      let rise := error.dot up
      let error := if rise < 0 then error - up.scale rise else error
      out := out ++ burn (error.scale 1.5 + (if 0 ≤ rise || high < 20 then -g + up.scale (spare*bound 0 1 (fall - c.touch)) else {}) + up.scale 1e-3)
    else if let some o := w.order? i "dock" then
      let some u := o.target.bind w.thing? | continue
      let d := u.at_ - t.at_
      if let (some b,some j) := (planet,o.target) then
        if c.near < d.length then
          let (p,v,q,uv) := (t.at_ - b.at_,t.velocity - b.velocity,u.at_ - b.at_,u.velocity - b.velocity)
          let plan := (old.find? fun m => m.who == i && m.target == j && w.time + 20 < m.arrive).or
            ((meeting b.mu (1.01*b.radius) p v q uv).map fun (a,s) => {who := i,target := j,depart := w.time + a,arrive := w.time + a + s})
          if let some m := plan then
            next := m :: next
            if m.depart ≤ w.time then
              let left := m.arrive - w.time
              let (x,y) := shaky (moment w i 60)
              let blur := (d.across.scale (x*c.eye*d.length)) + d.scale ((shaky y).1*c.eye)
              if let some (x,_) := lambert b.mu p ((coast b.mu q uv left).1 + blur) left (p.cross v) then
                let error := x - v
                -- Small errors wait, so that the nose does not turn for nothing.
                let starts := w.time < m.depart + 2*error.length/max 0.01 power + 5
                if (if starts then 0.1 else max 0.3 (0.05*d.length/left)) < error.length then out := out ++ burn error false
            continue
      let v := t.velocity - u.velocity
      let port := u.base "port"
      let nose := u.frame.ex
      let off := -d
      let (ahead,stand) := (off.dot nose,2*(u.reach + t.reach) + 10)
      if let some j := o.target then if 0 < port && 0 < jets && d.length < 3*stand then
        -- Near a port the nose points at it and only the jets move the ship: around the target, before the port, and then in.
        let side := off - nose.scale ahead
        let lined := 0 < ahead && side.length < 0.08*ahead
        let space := surfaces w i j t u
        let toward := if lined then nose.scale (-space) else if ahead < 0.3*stand then
            (side.unitOr nose.across).scale stand + nose.scale (if side.length < 0.8*stand then min 0 ahead else 0.6*stand) - off else nose.scale (min stand (max ahead (0.6*stand))) - off
        let want := toward.unit.scale (min c.close (0.3*jets*toward.length).sqrt) + (if lined then side.scale (-0.1) else {})
        let want := if lined && space < 1 then nose.scale (-0.2) - side.scale 0.1 else want
        out := out ++ #[.order {who := i,verb := "stick",aim := pointing t (-nose)},.order {who := i,verb := "gas",amount := 0},
          .order {who := i,verb := "push",aim := t.frame.dirLocal ((want - v).scale (2/jets))}]
        if space < 1 && v.length < 0.5 then out := out.push (.order {who := i,verb := "berth",target := some j})
        continue
      -- A target with a port: first to a place before it.
      let d := if 0 < port then d + nose.scale stand else d
      let far := if 0 < port then d.length else max 0 (d.length - t.reach - u.reach)
      let want := d.unit.scale (min c.close (0.2*(if 0 < c.power then power else 0.5*jets)*far).sqrt + 0.2)
      let error := want - v
      out := out ++ burn (if error.length < 0.05*want.length then {} else error) false
      if port ≤ 0 && far < 1 && v.length < 1 then out := out.push (.order {who := i,verb := "join",target := o.target,what := "weld"})
    else if let some o := w.order? i "go" then out := out ++ burn (o.aim.scale c.top - t.velocity - g)
  return (out,next)

/-- Ports that need the right angle. The stat `port` of a thing is the greatest error in degrees at the port on its first axis. The order `berth` of a ship joins it to the port: it gives the order
`join` with `joint`, but only if the nose of the ship points into the port, the ship is before the port, the surfaces are within one meter and the speed is below `slow` m/s. If not, the event
`refused` tells what is wrong. -/
def ports (slow : Float := 0.5) (joint : String := "weld") : Rule Unit := .of "ports" fun w => w.orders.flatMap fun o => Id.run do
  if o.verb != "berth" then return #[]
  let (some j,some a) := (o.target,w.thing? o.who) | return #[]
  let some i := driven w o.who a | return #[]
  let (some t,some u) := (w.thing? i,w.thing? j) | return #[]
  let port := u.base "port"
  if port ≤ 0 || i == j then return #[]
  let off := t.at_ - u.at_
  let wide (x y : Vec) : Float := Angle.degrees (bound (-1) 1 (x.unit.dot y.unit)).acos
  let why := if 1 < surfaces w i j t u then "far" else if port < wide off u.frame.ex then "side" else if port < wide t.frame.ex (-u.frame.ex) then "angle"
      else if slow < (t.velocity - u.velocity).length
    then "speed" else ""
  return if why == "" then #[.order {who := i,verb := "join",target := some j,what := joint}] else #[.event {kind := "refused",who := some i,whom := some j,at_ := t.at_,what := why}]

/-- Longer steps while nothing happens. The order `hasten` of anybody names the factor, and it holds until the next one. The steps are short again while a body touches something, while an engine or
a stick is used, when two bodies come near each other, and low over a planet. The memory is the first tick and the factor. -/
def hastens (most : Float := 200) : Rule (Float × Float) := .keep "hastens" (fun w => (w.tick,1)) fun w (base,was) => Id.run do
  let goal := ((w.orders.findRev? (·.verb == "hasten")).map (·.amount)).getD was
  let goal := bound 1 most goal
  let quiet := w.touches.isEmpty && w.orders.all fun o => o.verb == "hasten" || o.verb == "dock" || (o.aim.length == 0 && (o.amount == 0 || ["stick","push","go"].contains o.verb))
  let mut tick := if quiet then goal*base else base
  if quiet && 1 < goal then
    let free := w.things.filter fun t => !t.gone && 0 < t.mass && t.on.isNone
    let big := planetsOf w
    for h : i in [0:free.size] do
      let t := free[i]
      if let some b := strongest big t.at_ then let r := (b.at_ - t.at_).length; if 1 < r then tick := min tick (0.01*(r*r*r/b.mu).sqrt)
      for u in free[i+1:] do
        let d := u.at_ - t.at_
        let v := t.velocity - u.velocity
        if 0 < d.dot v then tick := min tick ((max 0 (d.length - t.reach - u.reach))/v.length/20)
  tick := max base tick
  return (if (tick - w.tick).abs < 1e-9 then #[] else #[.tick tick],(base,goal))

end Gamelib.World.Rules.Vehicles
