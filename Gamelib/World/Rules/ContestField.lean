import Gamelib.World.Rule

/-! Pure tools for contests with a ball: named zones, the way of a ball through the air, over the ground and off walls, and the throw that brings it to a place. These functions change nothing. The
rules for balls, the judges and the computer players use them, and a game can draw the forecast of a throw with them.

A zone is an area of the world or a thing that is not solid, so a goal can stand on a moving ship. The kind of an area can name its owner: `goal:red` is the goal of the side `red`.
A thing has its owner in `side`.

A ball is any thing with the stat `ball` above zero: a football, a shuttlecock, a hammer or a person. Its stats for the air:
* `drag` is the drag coefficient. `drag:slow` holds below the speed `crisis`, in meters per second, if the thing has this stat. `drag:spin` adds drag for a surface speed as large as the speed.
* `lift:spin` is the greatest coefficient of the side force of the spin. At a surface speed of 0.4 times the speed the ball gets half of it.
* `face` is the area across the way in square meters. Without it the radius of the first part counts.
* `roll` is the slowing of a rolling ball as a part of gravity. The ground can have the same stat, and both add up.

Limits: the forecast knows fixed things, vehicles and land, but no people and no other balls. It reads the largest `bounce` of a thing, and the `damp` of its first part, for all its parts. -/

namespace Gamelib.World.Rules.Contest
open Blockout (Vec Shape)

@[inline] def within (low high x : Float) : Float := if x < low then low else if high < x then high else x

/-- Whose start place a player takes, if the sides change their jobs with the turns. `first` is the side that began, and `now` is the side that has this job now. The player number `n` of the one
side takes the place of the player number `n` of the other side. Everybody else keeps the own place, also a player without a partner. -/
def seat (men : List (Id × String)) (first now : String) (i : Id) : Id := Id.run do
  if first == "" || first == now then return i
  let some (_,side) := men.find? (·.1 == i) | return i
  let other := if side == now then first else if side == first then now else ""
  let n := (men.filter (·.2 == side)).findIdx (·.1 == i)
  return (((men.filter (·.2 == other))[n]?).map (·.1)).getD i

/-! ## Zones -/

/-- A named place of the world. `side` is its owner, or empty. `size` is an upright box around it, and `holds` also knows a turned zone. -/
structure Zone where
  kind : String
  side : String := ""
  at_ : Vec
  size : Vec
  holds : Vec → Bool
  deriving Inhabited

/-- Split `goal:red` into the kind and the owner. -/
def Zone.split (text : String) : String × String := match text.splitOn ":" with
  | k :: s :: _ => (k,s)
  | _ => (text,"")
/-- The full name of a zone: the kind, and the side after a colon. -/
def Zone.name (z : Zone) : String := if z.side == "" then z.kind else s!"{z.kind}:{z.side}"
/-- The nearest point of a zone in an upright box around it. -/
def Zone.nearest (z : Zone) (p : Vec) : Vec :=
  let f (a b s : Float) := within (b - s/2) (b + s/2) a
  ⟨f p.x z.at_.x z.size.x,f p.y z.at_.y z.size.y,f p.z z.at_.z z.size.z⟩

private def boxOf (t : Thing) : Vec := match (((t.parts[0]?).map (·.shape)) : Option Shape) with
  | some (.box s) => s
  | some (.cylinder r h) | some (.capsule r h) => ⟨2*r,2*r,h⟩
  | some (.ball r) => ⟨2*r,2*r,2*r⟩
  | _ => {}

/-- The upright box around a turned box. -/
private def around (f : Blockout.Frame) (s : Vec) : Vec :=
  ⟨f.ex.x.abs*s.x + f.ey.x.abs*s.y + f.ez.x.abs*s.z,f.ex.y.abs*s.x + f.ey.y.abs*s.y + f.ez.y.abs*s.z,f.ex.z.abs*s.x + f.ey.z.abs*s.y + f.ez.z.abs*s.z⟩

/-- All zones of the world: the areas, and the things that are not solid and have a kind. -/
def zones (w : World) : Array Zone :=
  (w.areas.map fun a => let (kind,side) := Zone.split a.kind; {kind,side,at_ := a.at_,size := a.size,holds := a.holds w.gravity w.time}) ++
  w.things.filterMap fun t => if t.gone || t.solid || t.kind == "" || t.parts.isEmpty then none else
    some {kind := t.kind,side := t.side,at_ := t.at_,size := around t.frame (boxOf t)
          holds := fun p => (p - t.at_).length ≤ t.reach && t.parts.any fun q => (q.shape.gap ((q.place t).toLocal p)).1 ≤ 0}

/-! ## The way of a ball -/

/-- A ball in motion. `down` tells that it lies or rolls on something. -/
structure Ball where
  at_ : Vec
  vel : Vec := {}
  spin : Vec := {}
  down : Bool := false
  deriving Repr, BEq, Inhabited

/-- The motion of a thing as a ball. -/
def Ball.of (t : Thing) : Ball := ⟨t.at_,t.velocity,t.spin,t.support.isSome⟩
/-- The radius of a ball. Other bodies use half of their least thickness. -/
def radius (t : Thing) : Float := ((t.parts[0]?).map fun p => p.shape.thin/2).getD 0.1

/-- The change of the velocity by the air in `dt` seconds. Only areas with a density and without their own `drag` count, because an area with `drag` slows everything in it already. The drag is exact
for a constant direction, so a light ball with a great speed is safe. -/
def airy (w : World) (t : Thing) (b : Ball) (dt : Float) : Vec := Id.run do
  let cd := t.base "drag"
  let cl := t.base "lift:spin"
  if (cd ≤ 0 && cl ≤ 0) || t.mass ≤ 0 then return {}
  let mut out : Vec := {}
  for a in w.areas do
    if a.density ≤ 0 || 0 < a.drag || !a.holds w.gravity w.time b.at_ then continue
    let slip := b.vel - a.flow
    let v := slip.length
    if v < 1e-6 then continue
    let r := radius t
    let k := 0.5*a.density*t.base "face" (3.141592653589793*r*r)/t.mass
    let turn := b.spin.cross slip
    let across := turn.length
    let ratio := across*r/(v*v)
    let crisis := t.base "crisis"
    -- The coefficient changes between 80 and 120 percent of the critical speed.
    let cd := if crisis ≤ 0 then cd else let u := within 0 1 ((v/crisis - 0.8)/0.4); t.base "drag:slow" cd*(1-u) + cd*u
    let cd := cd + t.base "drag:spin"*ratio
    let left := 1/(1 + k*cd*v*dt)
    -- The curve only turns the velocity. So a ball in water, where one tick is long, gets no energy from its spin.
    let bent := if across ≤ 1e-9 then slip else (slip + turn.scale (k*cl*ratio/(ratio + 0.4)*v*v*dt/across)).unit.scale v
    out := out + bent.scale left - slip
  return out

/-- One tick through the air, as the laws of the world do it. -/
@[inline] def fly (w : World) (t : Thing) (b : Ball) (dt : Float) : Ball :=
  let vel := b.vel + airy w t b dt - ⟨0,0,w.gravity*t.base "weight" 1*dt⟩
  {b with at_ := b.at_ + vel.scale dt,vel,spin := b.spin.scale (1 - t.base "fade" 0.05*dt)}

/-- The place after some seconds in the air, without ground and walls. -/
def after (w : World) (t : Thing) (b : Ball) (time : Float) : Ball := Id.run do
  let mut b := b
  for _ in [0:w.ticks time] do b := fly w t b w.tick
  return b

/-- A ball leaves a hard contact with the surface `n`. -/
private def hop (r bounce grip : Float) (n : Vec) (b : Ball) : Ball :=
  let into := b.vel.dot n
  if 0 ≤ into then b else
  let hard := (if into < -1 then -bounce*into else 0) - into
  let slip := b.vel - n.scale into - (b.spin.cross n).scale r
  let u := slip.length
  let push := if u < 1e-9 then ({} : Vec) else slip.scale (-(min (u*2/7) (0.6*grip*hard))/u)
  {b with vel := b.vel + n.scale hard + push,spin := b.spin + (n.cross push).scale (-1/(0.4*r))}

/-- The part of its speed that a ball keeps in a bounce on a thing. -/
def springs (ball on : Thing) : Float :=
  (on.parts ++ ball.parts).foldl (fun m p => max m p.bounce) 0*(ball.parts[0]?.map (·.damp)).getD 1*(on.parts[0]?.map (·.damp)).getD 1

/-- The world without people and balls, for forecasts. -/
def still (w : World) : World := {w with things := w.things.map fun t => if 0 < t.legs || 0 < t.base "ball" then {t with gone := true} else t}

/-- One tick of a free ball with bounces and rolling. Give a world from `still`. -/
def roll (w : World) (t : Thing) (b : Ball) (dt : Float) : Ball := Id.run do
  let r := radius t
  let own := (t.parts[0]?).getD {shape := .ball r}
  let c := fly w t {b with down := false} dt
  let way := c.at_ - b.at_
  let far := way.length
  if far < 1e-9 then return b
  let surface (i : Id) : Float × Float × Float := match w.thing? i with
    | none => (0,1,0)
    | some u => (springs t u,own.grip*((u.parts[0]?).map (·.grip)).getD 1,u.base "roll")
  let mut c := c
  if let some s := w.ray b.at_ (way.scale (1/far)) (far + r) then
    -- Stop where the ball touches the surface, and not where its middle would.
    let steep := max 0.05 (-(way.scale (1/far)).dot s.normal)
    if s.way - r/steep < far then
      let (e,g,_) := surface s.id
      let part := (max 0 (s.way - r/steep))/far
      let b' := hop r e g s.normal {c with at_ := b.at_ + way.scale part}
      -- The rest of the step goes on with the new velocity.
      c := {b' with at_ := b'.at_ + b'.vel.scale ((1 - part)*dt)}
  if let some s := w.ray (c.at_ + ⟨0,0,r⟩) ⟨0,0,-1⟩ (2*r + 0.004) then
    let (e,g,more) := surface s.id
    c := hop r e g s.normal {c with at_ := {c.at_ with z := max c.at_.z (s.at_.z + r)}}
    if c.vel.dot s.normal < 0.5 then
      let v := c.vel.length
      let brake := (t.base "roll" + more)*w.gravity*s.normal.z*dt
      let left := if v ≤ brake then 0 else 1 - brake/v
      -- A rolling ball turns as fast as it goes, so the turn slows too.
      c := {c with down := true,vel := c.vel.scale left,spin := c.spin.scale left}
  return c

/-- The places of a free ball, one for each step of `dt` seconds. The list ends early when the ball rests. The first entry is the ball now. -/
def forecast (w : World) (t : Thing) (b : Ball) (seconds : Float) (dt : Float := w.tick) : Array Ball := Id.run do
  let w := still w
  let mut b := b
  let mut out := #[b]
  for _ in [0:Blockout.parts (seconds/dt)] do
    b := roll w t b dt
    out := out.push b
    if b.down && b.vel.length < 0.05 then break
  return out

/-- The velocity that brings a ball from a place to `goal` in `time` seconds through the air of this world, and the distance by which it misses. Ground and walls do not count. Each round corrects the
throw by its miss. -/
def reachTo (w : World) (t : Thing) (from_ goal : Vec) (time : Float) (spin : Vec := {}) (rounds : Nat := 8) : Vec × Float := Id.run do
  let n := (w.ticks time).real
  let time := n*w.tick
  let mut vel := (goal - from_).scale (1/time) + ⟨0,0,w.gravity*t.base "weight" 1*(time + w.tick)/2⟩
  let mut best := (vel,1e9)
  let mut gain : Float := 1
  let mut last : Option (Vec × Vec) := none
  for _ in [0:rounds] do
    let miss := goal - (after w t ⟨from_,vel,spin,false⟩ time).at_
    if miss.length < best.2 then best := (vel,miss.length)
    if miss.length < 0.01 then break
    -- The air weakens a correction, so look how much the last one has changed.
    if let some (step,old) := last then
      let real := ((old - miss).dot step)/max 1e-9 (step.dot step)/time
      gain := within 0.5 12 (1/max 0.05 real)
    let step := miss.scale (gain/time)
    last := some (step,miss)
    vel := vel + step
  return best

/-- The speed of a ball that rolls `far` meters on flat ground and arrives with the speed `arrive`. -/
def rollSpeed (w : World) (t : Thing) (ground far : Float) (arrive : Float := 0) : Float := (arrive*arrive + 2*(t.base "roll" + ground)*w.gravity*far).sqrt

/-! ## Errors of a hand -/

/-- A number with the mean zero and the standard deviation one, from four dice. It is never above 3.5. -/
def bell (d : Lab.Dice) : Float × Lab.Dice :=
  let (a,d) := d.roll 65536
  let (b,d) := d.roll 65536
  let (c,d) := d.roll 65536
  let (e,d) := d.roll 65536
  (((a+b+c+e).real/65536 - 2)*1.7320508075688772,d)
/-- True with this chance from 0 to 1. -/
def luck (d : Lab.Dice) (p : Float) : Bool × Lab.Dice := let (n,d) := d.roll 1000000; (n.real < p*1000000,d)

/-! ## Tools and grips -/

/-- One way to send a ball: a throw, a kick, a stroke of a racket, a bat or a club. An order with the verb `verb` starts it.

Places count from the one who plays. `reach` is the way from the body to the ball, and `low`, `high` and `best` are heights over the feet. Speeds are meters per second, times seconds and angles
degrees. The order gives `slow` at the amount 0 and `fast` times the stat `arm` at the amount 1. A ball that comes fast adds the part `borrow` of its speed.
* `held` needs the ball in the own hands. Without it the tool also meets a free ball. With `free` it meets only a free one.
* `front` is how far the ball should be in front of the body when it is met. `pull` turns the ball for each meter of a wrong place: an early contact pulls it to the left.
* `level` lifts the ball for each meter that it is above `best`, as a bat does.
* `thin` is half of the thickness of a narrow tool in meters, and `blur` the usual error of the height at which its middle meets the ball, also in meters. The ball leaves along the line between both
  middles. It goes up or down and loses speed, and the stroke misses if the error is larger than both halves. With zero the tool is a flat face.
* `top` and `side` are the spins in turns per minute, with topspin and a turn to the left above zero. `bend` is the spin of a full curve. The text of the order can hold the curve from -100 to 100.
* `rolls` sends the ball along the ground.
* `error` is the usual error of the direction, and `steady` the part of a bad contact that the tool forgives.
* `needs` is a stat that the player must have, for example of a club in the hand. `cost` empties meters. -/
structure Tool where
  verb : String
  reach : Float := 1
  low : Float := 0
  high : Float := 2.2
  best : Float := 1
  front : Float := 0.4
  slow : Float := 2
  fast : Float := 20
  borrow : Float := 0
  held : Bool := false
  free : Bool := false
  rolls : Bool := false
  top : Float := 0
  side : Float := 0
  bend : Float := 0
  error : Float := 1
  steady : Float := 0
  pull : Float := 0
  level : Float := 0
  thin : Float := 0
  blur : Float := 0
  windup : Float := 0.1
  active : Float := 0.05
  rest : Float := 0.2
  cost : List (String × Float) := []
  needs : Option String := none
  deriving Repr, BEq, Inhabited

/-- One way to take a ball: catch it, pick it up, save it or take it from somebody. An order with the verb `verb` tries it.

A mean hand stops half of the balls that come with the speed `fast`. `sure` is the chance for a ball that lies still. `steal` is the chance to take a ball out of the hands of somebody with equal
hands, and with zero nobody can do it. A try that fails waits `rest` seconds, and with the chance `rough` it is also a hit of the kind `verb` with the amount zero. With the chance `spill` a fast ball
that is not caught jumps back and to the side. Each try to steal harms the owner by `harm` and pushes them by `knock` meters per second, as a tackle does,
and the kind of the hit is the verb. `hold` is the place of the ball from the middle of the body: ahead, to the left and up. -/
structure Grip where
  verb : String := "catch"
  reach : Float := 0.8
  low : Float := 0
  high : Float := 2.3
  fast : Float := 30
  sure : Float := 1
  steal : Float := 0
  rough : Float := 0
  harm : Float := 0
  knock : Float := 0
  spill : Float := 0.5
  rest : Float := 0.5
  hold : Vec := ⟨0.5,0,0.2⟩
  needs : Option String := none
  deriving Repr, BEq, Inhabited

/-- How much each fault of a contact adds to the error of a tool. All are zero for a game without such faults. `stretch` is a ball at the end of the reach, `jam` one at the body, `height` one at the
end of the heights, `run` a player at full speed, `quick` a ball with 30 m/s, `force` a stroke with full power, `tired` an empty meter, and `press` an enemy at the body (none at 3 meters). -/
structure Feel where
  stretch : Float := 0
  jam : Float := 0
  height : Float := 0
  run : Float := 0
  quick : Float := 0
  force : Float := 0
  tired : Float := 0
  press : Float := 0
  meter : String := "stamina"
  deriving Repr, BEq, Inhabited

/-- The balls of the world. -/
def balls (w : World) : Array Id := w.things.zipIdx.filterMap fun (t,i) => if !t.gone && 0 < t.base "ball" then some i else none
/-- Who holds a ball. A ball that is fastened to something without a side is not in a hand. -/
def holder? (w : World) (ball : Id) : Option Id := do
  let (i,_) ← (← w.thing? ball).on
  let t ← w.thing? i
  guard (t.side != "" || 0 < t.legs)
  return i
/-- The radius of a body on the ground. -/
def girth (t : Thing) : Float := t.parts.foldl (init := 0) fun m p => max m (match p.shape with | .ball r | .capsule r _ | .cylinder r _ => r | .box s => min s.x s.y/2 | .hills .. => 0)

/-- A place that goes with the ground below it: the thing that carries it, if it can move, and the place in its frame. So a field on a ship stays on the ship. -/
structure Pin where
  on : Option Id := none
  at_ : Vec
  deriving Repr, BEq, Inhabited
/-- The place on the thing that lies below it, so that the place moves with this thing. -/
def pin (w : World) (p : Vec) : Pin := match (still w).ray (p + ⟨0,0,0.5⟩) ⟨0,0,-1⟩ 5 with
  | some s => match w.thing? s.id with | some t => ⟨some s.id,t.frame.toLocal p⟩ | none => ⟨none,p⟩
  | none => ⟨none,p⟩
/-- Where the place is now. -/
def Pin.now (x : Pin) (w : World) : Vec := match x.on.bind w.thing? with | some t => t.frame.toWorld x.at_ | none => x.at_

/-- Two pushes that change the spin of a free body by `more` radians per second in this tick, and nothing else. Nothing turns an upright body. -/
def twist (w : World) (i : Id) (t : Thing) (at_ more : Vec) : Array Change :=
  let time := w.tick*w.pace i
  let n := more.length
  if t.upright || t.mass ≤ 0 || time ≤ 0 || n < 1e-6 then #[] else
  let arm := (more.scale (1/n)).across
  let force := (more.scale (t.mass*t.inertia.x/time/2)).cross arm
  #[.push i force (some (at_ + arm)),.push i (-force) (some (at_ - arm))]

end Gamelib.World.Rules.Contest
