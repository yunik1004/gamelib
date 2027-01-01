import Gamelib.World.Rules.ContestField

/-! Balls and the bodies that play them. The laws of the world move, bounce and roll a ball. The rules here add the air, the strokes and throws, the hands, and the dribble.

* `flight` gives drag, the side force of a spin and the slowing of a rolling ball to each thing with the stat `ball`. See `ContestField` for its stats.
* `shots` strikes or throws a ball by the verbs of its `Tool`s, with the foot, the hand, a racket, a bat or a club.
* `hands` catches, picks up, saves and steals by the verbs of its `Grip`s. The order `drop` lets the ball fall.
* `tires` makes runners tired. The errors of `Feel.tired` read the same meter.
* `dribble` keeps a free ball near somebody who walks, along the ground or with hops.

Anybody can play any ball, and a ball in the hands of somebody is only fastened to them. So other rules can take it, and walls, slopes, water and ice count as for each other thing. In a game with
the rule `fluid`, give the air a density and no `drag`, because `flight` has the drag of a ball.

Stats of a player: `arm` is a factor on the speed of the tools. `hand` and `hand:VERB` are factors on the errors, so a small number is a good hand. `catch` is the skill to get a ball and `keep` the
skill to keep it, both one for a mean player.
Stats of the ground: `lie` and `lie:VERB` are the part of the speed that a stroke gives to a ball that lies there, and `rough` and `rough:VERB` are factors on the error, as in high grass or sand.

Limits: a tool is a point that comes to the ball, and its swing has no path. A throw starts beside the body, in front of a wall only from the hand. -/

namespace Gamelib.World.Rules.Contest
open Blockout (Vec)

/-! ## The air and the ground -/

/-- Drag, drag by spin and the curve by spin, in the air of the areas, for each loose thing with the stat `ball`. The laws then move it, and rolling slows it by `roll`. -/
def flight : Rule Unit := .each "ball flight" (fun t => 0 < t.base "ball" && 0 < t.mass && t.on.isNone) fun w i t =>
  let time := w.tick*w.pace i
  if time ≤ 0 then #[] else
  let b := Ball.of t
  let air := airy w t b time
  let out : Array Change := if air == {} then #[] else #[.push i (air.scale (t.mass/time))]
  let out := out ++ twist w i t t.at_ (b.spin.scale (-t.base "fade" 0.05*time))
  match t.support with
  | none => out
  | some s =>
    let v := t.velocity - s.velocity
    let v := v - s.normal.scale (v.dot s.normal)
    let fast := v.length
    let brake := (w.stat i "roll" + w.stat s.on "roll")*w.gravity*s.normal.z
    if fast < 1e-6 || brake ≤ 0 then out else
    -- A push at the middle also has to slow the turn of the ball.
    out.push (.push i (v.scale (-1.4*t.mass*min brake (fast/time)/fast)))

/-! ## Strokes and throws -/

/-- A stroke that runs. `done` says that it has met a ball. -/
structure Stroke where
  tool : Tool
  order : Order
  age : Float := 0
  done : Bool := false
  deriving Repr, Inhabited

/-- Where a free ball is when the tool meets it: the place from the middle of the player, and how far it is in front of the best place. `none` means that the tool waits or does not reach it. `last` is
the last tick of the stroke. -/
private def meets (w : World) (t : Thing) (k : Tool) (dir : Vec) (b : Thing) (last : Bool) : Option (Vec × Float) :=
  let q := b.at_ - t.at_
  let move := b.velocity - t.velocity
  let off := q.dot dir - k.front
  let close := -(move.dot dir)*w.tick
  if 0 < close && close < off && !last then none else
  let part := if 0 < close then within 0 1 (off/close) else 0
  let q := q + move.scale (part*w.tick)
  let z := b.at_.z + move.z*part*w.tick - t.foot.z
  if girth t + k.reach + radius b < q.flat.length || z + radius b < k.low || k.high < z - radius b then none else some (q,q.dot dir - k.front)

/-- The velocity of what carries somebody. -/
private def carried (t : Thing) : Vec := match t.support with | some s => s.velocity | none => {}

/-- The factor of all errors of a contact. -/
private def strain (w : World) (f : Feel) (i : Id) (t : Thing) (k : Tool) (amount : Float) (contact : Option (Vec × Float)) (speed : Float) : Float :=
  let tired := if f.tired == 0 then 0 else match t.meter? f.meter with | some m => 1 - within 0 1 (m.value/max 1e-6 m.most) | none => 0
  let foe := if f.press == 0 then 0 else w.things.zipIdx.foldl (init := 0) fun m (u,j) =>
    if u.gone || u.legs ≤ 0 || !w.hostile i j then m else max m (1 - (u.at_ - t.at_).flat.length/3)
  let bad := match contact with
    | none => 0
    | some (q,_) =>
      let share := (q.flat.length - girth t)/max 0.1 k.reach
      let z := t.at_.z + q.z - t.foot.z
      let height := if k.best < z then (z - k.best)/max 0.1 (k.high - k.best) else (k.best - z)/max 0.1 (k.best - k.low)
      let stretch := max 0 (share - 0.7)/0.3
      let jam := max 0 (1 - share/0.3)
      f.stretch*stretch*stretch + f.jam*jam + f.height*height*height + f.quick*speed/30
  let run := (t.velocity - carried t).flat.length/max 1 (w.stat i "walk" 1)
  (1 + f.force*amount*amount + f.tired*tired*tired + f.press*foe + (1 - k.steady)*(bad + f.run*run*run))*w.stat i "hand" 1*w.stat i s!"hand:{k.verb}" 1

private def rpm (turns : Float) : Float := turns*0.10471975511965977

/-- The ball leaves the tool. The answer holds the changes and the speed. `off` is the error of a thin tool as the part of a full miss: below the middle it lifts the ball. -/
private def send (w : World) (f : Feel) (t : Thing) (x : Stroke) (b : Id) (ball : Thing) (held : Bool) (contact : Option (Vec × Float))
    (dice : Lab.Dice) (off : Float := 0) : Array Change × Lab.Dice :=
  let k := x.tool
  let o := x.order
  let i := o.who
  let amount := within 0 1 o.amount
  -- The ground below a ball takes a part of the stroke.
  let lie (stat : String) : Float := if held then 1 else match ball.support with
    | some s => w.stat s.on stat 1*w.stat s.on s!"{stat}:{k.verb}" 1
    | none => 1
  let speed := lie "lie"*(k.slow + max 0 (k.fast*w.stat i "arm" 1 - k.slow)*amount) + (if held then 0 else k.borrow*ball.velocity.length)
  let strain := strain w f i t k amount contact ball.velocity.length*lie "rough"
  let ground := (carried t).flat
  let r := radius ball
  let edge := girth t + r + 0.06
  let mate := (o.target.filter (· != b)).bind w.thing?
  let aim := match mate with | some u => u.at_ - t.at_ | none => if o.aim.length < 0.01 then t.frame.ex else o.aim
  let side := aim.flat.unitOr t.frame.ex
  -- A thrown ball starts beside the body, and a ball behind the player comes to the front.
  let out : Vec := t.at_ + side.scale edge
  let out := if held then {out with z := t.foot.z + k.best} else {out with z := ball.at_.z}
  let moves := (held || ((ball.at_ - t.at_).dot side < 0 && (ball.at_ - t.at_).flat.length < edge + 0.3)) &&
    (w.ray t.at_ side (edge + r) fun j => j == i || j == b || root w.things i == j).isNone
  let from_ := if moves then out else ball.at_
  let (way,speed) : Vec × Float := match mate with
    | none => if k.rolls then (side,speed) else (aim.unit,speed)
    | some u =>
      let time := max (4*w.tick) ((u.at_ - from_).length/max 1 speed)
      let goal := u.at_ + u.velocity.flat.scale time
      if k.rolls then ((goal - from_).flat.unitOr side,speed) else let v := (reachTo w ball from_ goal time).1; (v.unit,v.length)
  let (a,dice) := bell dice
  let (c,dice) := bell dice
  let (e,dice) := bell dice
  let yaw := k.error*strain*a + k.pull*(contact.map (·.2)).getD 0
  let lift := if k.rolls then 0 else k.error*strain*0.6*c + k.level*((contact.map fun (q,_) => t.at_.z + q.z - t.foot.z - k.best).getD 0)
  let lift := lift + Angle.degrees (Float.asin off)
  let speed := speed*(1 - off*off).sqrt
  let flat := way.flat.unitOr side
  let way := Blockout.Frame.spin Vec.up yaw (Blockout.Frame.spin (flat.cross Vec.up) lift way)
  let v := way.scale (speed*(1 + within (-0.4) 0.4 (Angle.radians (k.error*strain)*0.75*e))) + (if mate.isSome then {} else ground)
  let curve := (o.what.toInt?.map fun n => within (-1) 1 (n.real/100)).getD 0
  let axis := Vec.up.cross (v.flat.unitOr side)
  let spin := if k.rolls then axis.scale (v.length/r) else axis.scale (rpm k.top) + Vec.up.scale (rpm (k.side + k.bend*curve))
  let start : Array Change := if moves then #[.place b {at_ := out}] else if held then #[.free b] else #[]
  let (now,turns) : Vec × Vec := if moves then ({},{}) else (ball.velocity,ball.spin)
  (start ++ #[.kick b (v - now),.event {kind := "played",who := some i,whom := some b,at_ := from_,amount := v.length,what := k.verb}] ++ twist w b ball from_ (spin - turns),dice)

/-- Strike and throw balls. An order has the verb of a tool, `aim` as the way with its height, and the power `amount` from 0 to 1. With a `target` that is no ball, the ball goes to the place where the
target will be. A target that is a ball chooses this ball. The events `played` and `missed` tell what happened. The stat `act` at zero stops everything, and the mark `busy` lasts as long as the
stroke. -/
def shots (tools : List Tool) (feel : Feel := {}) : Rule (Array Stroke) := .keep "ball shots" (fun _ => #[]) fun w strokes => Id.run do
  let mut out : Array Change := #[]
  let mut strokes := strokes
  let mut dice := w.dice "ball shots"
  for o in w.orders do
    let some k := tools.find? (·.verb == o.verb) | continue
    let some t := w.thing? o.who | continue
    if strokes.any (·.order.who == o.who) || w.stat o.who "act" 1 ≤ 0 || 0 < w.stat o.who "busy" || k.needs.any fun n => w.stat o.who n ≤ 0 then continue
    if k.cost.any fun (m,x) => t.level m < x then
      out := out.push (.event {kind := "dry",who := some o.who,at_ := t.at_,what := k.verb})
      continue
    for (m,x) in k.cost do out := out.push (.fill o.who m (-x))
    out := out.push (.event {kind := "swing",who := some o.who,at_ := t.at_,what := k.verb})
    strokes := strokes.push {tool := k,order := o}
  if strokes.isEmpty then return (out,strokes)
  let all := balls w
  let mut used : List Id := []
  let mut left := #[]
  for x in strokes do
    let i := x.order.who
    let some t := w.thing? i | continue
    let k := x.tool
    let time := w.tick*w.pace i
    let age := x.age + time
    let mut x := {x with age}
    if !x.done && 0 < time && k.windup < age + 1e-9 then
      let last := k.windup + k.active < age + time - 1e-9
      let dir := x.order.aim.flat.unitOr t.frame.ex
      let mut best : Option (Id × Thing × Bool × Option (Vec × Float) × Float) := none
      for b in all do
        if used.contains b || (x.order.target.any fun j => all.contains j && j != b) then continue
        let some ball := w.thing? b | continue
        match holder? w b with
        | some j => if j == i && !k.free then best := some (b,ball,true,none,-1)
        | none => if !k.held then
            if let some (q,off) := meets w t k dir ball last then
              let d := q.flat.length
              if best.all (d < ·.2.2.2.2) then best := some (b,ball,false,some (q,off),d)
      match best with
      | some (b,ball,held,contact,_) =>
        let mut off := 0
        if 0 < k.thin && !held then
          let (e,d) := bell dice
          off := k.blur*strain w feel i t k (within 0 1 x.order.amount) contact ball.velocity.length*e/(k.thin + radius ball)
          dice := d
        if 1 ≤ off.abs then out := out.push (.event {kind := "missed",who := some i,at_ := t.at_,what := k.verb}) else
          let (c,d) := send w feel t x b ball held contact dice off
          out := out ++ c
          dice := d
        used := b :: used
        x := {x with done := true}
      | none => if last then
          out := out.push (.event {kind := "missed",who := some i,at_ := t.at_,what := k.verb})
          x := {x with done := true}
    if !x.done || age < k.windup + k.active + k.rest then
      out := out.push (.mark {who := i,stat := "busy",plus := 1})
      left := left.push x
  return (out,left)

/-! ## Hands -/

/-- Catch, pick up, save and steal. The state holds who must wait after a failed try, and for how long. The events are `caught` with the speed, `stolen` from `whom`, and `dropped`. -/
def hands (grips : List Grip) : Rule (List (Id × Float)) := .keep "ball hands" (fun _ => []) fun w wait => Id.run do
  let mut out : Array Change := #[]
  let mut wait := wait.filterMap fun (i,s) => if s ≤ w.tick then none else some (i,s - w.tick)
  if w.orders.isEmpty then return (out,wait)
  let all := balls w
  let mut dice := w.dice "ball hands"
  let mut taken : List Id := []
  for o in w.orders do
    if o.verb == "drop" then
      for b in all do if holder? w b == some o.who then out := out ++ #[.free b,.event {kind := "dropped",who := some o.who,whom := some b}]
      continue
    let some g := grips.find? (·.verb == o.verb) | continue
    let some t := w.thing? o.who | continue
    if wait.any (·.1 == o.who) || w.stat o.who "act" 1 ≤ 0 || g.needs.any (fun n => w.stat o.who n ≤ 0) || all.any (fun b => holder? w b == some o.who) then continue
    let mut best : Option (Id × Thing × Option Id × Float) := none
    for b in all do
      if taken.contains b || b == o.who || (o.target.any fun j => all.contains j && j != b) then continue
      let some ball := w.thing? b | continue
      let owner := holder? w b
      if owner.isSome && g.steal ≤ 0 then continue
      -- The nearest moment of this tick.
      let q := ball.at_ - t.at_
      let move := (ball.velocity - t.velocity).scale w.tick
      let part := within 0 1 (-(q.flat.dot move.flat)/max 1e-9 (move.flat.dot move.flat))
      let q := q + move.scale part
      let z := t.at_.z + q.z - t.foot.z
      let d := q.flat.length
      if d ≤ girth t + g.reach + radius ball && g.low ≤ z + radius ball && z - radius ball ≤ g.high && best.all (d < ·.2.2.2) then best := some (b,ball,owner,d)
    let some (b,ball,owner,_) := best | continue
    let skill := w.stat o.who "catch" 1
    let speed := (ball.velocity - t.velocity).length
    let chance := match owner with
      | some j => g.steal*2*skill/max 0.01 (skill + w.stat j "keep" 1)
      | none => let x := speed/max 0.01 (g.fast*skill); g.sure/(1 + x*x)
    let (got,d) := luck dice chance
    dice := d
    if let some j := owner then if let some u := w.thing? j then
      let way := (u.at_ - t.at_).flat.unitOr t.frame.ex
      if 0 < g.harm then out := out.push (.hit {source := some o.who,target := j,amount := g.harm,kind := g.verb,at_ := ball.at_,origin := some t.at_})
      if 0 < g.knock then out := out.push (.kick j (way.scale g.knock))
    if got then
      taken := b :: taken
      out := out ++ #[.place b {at_ := t.frame.toWorld g.hold},.fix b o.who,.event {kind := "caught",who := some o.who,whom := some b,at_ := ball.at_,amount := speed,what := g.verb}]
      if let some j := owner then out := out.push (.event {kind := "stolen",who := some o.who,whom := some j,at_ := ball.at_,what := g.verb})
    else
      wait := (o.who,g.rest) :: wait
      let (rough,d) := luck dice g.rough
      let (back,d) := luck d g.spill
      dice := d
      match owner with
      | some j => if rough then out := out.push (.hit {source := some o.who,target := j,amount := 0,kind := g.verb,at_ := ball.at_})
      | none => if back && 3 < speed then
          taken := b :: taken
          -- The ball leaves to the side on which it meets the hands.
          let side := Vec.up.cross ball.velocity.flat.unit
          let side := side.scale (if (ball.at_ - t.at_).dot side < 0 then -0.4*speed else 0.4*speed)
          out := out ++ #[.kick b (ball.velocity.scale (-1.2) + side),.event {kind := "played",who := some o.who,whom := some b,at_ := ball.at_,amount := speed*0.3,what := g.verb}]
  return (out,wait)

/-! ## The dribble -/

/-- How somebody takes a ball along. The ball stays `ahead` meters in front of the player. With `hop` zero it rolls and gets a touch each `every` seconds. Else it hops up to this height over the
feet. The ball must be within `reach` of the body. A free ball that is faster than `fast` against the player keeps half of the speed above it, so a hard pass needs a second touch, and nobody tames a
ball with more than twice this speed. Between two touches the ball is free, so anybody can take it. -/
structure Dribble where
  verb : String := "dribble"
  reach : Float := 0.9
  ahead : Float := 0.7
  hop : Float := 0
  every : Float := 0.3
  fast : Float := 9
  deriving Repr, BEq, Inhabited

/-- One touch of a dribble. -/
private def tap (w : World) (k : Dribble) (i : Id) (t : Thing) (b : Id) (ball : Thing) (held : Bool) : Option (Array Change) :=
  let way : Vec := ((w.order? i "go").map (·.aim.flat)).getD {}
  let place := t.at_ + (way.unitOr t.frame.ex).scale k.ahead
  let foot := t.foot.z
  let under := w.ray ball.at_ ⟨0,0,-1⟩ 4 fun j => j == b || j == i
  let r := radius ball
  let touched (v : Vec) : Array Change :=
    let axis := Vec.up.cross v.flat.unit
    let spin := if v.flat.length < 0.1 then ({} : Vec) else axis.scale (v.flat.length/r)
    (if held then #[.free b] else #[]) ++ #[.kick b (v - ball.velocity),.event {kind := "played",who := some i,whom := some b,at_ := ball.at_,amount := v.length,what := k.verb}] ++
      twist w b ball ball.at_ (spin - ball.spin)
  if k.hop ≤ 0 then
    let rest := (ball.velocity - t.velocity).flat
    let v := (place + t.velocity.scale k.every - ball.at_).flat.scale (1/k.every) + rest.unit.scale (if held then 0 else 0.5*max 0 (rest.length - k.fast))
    some (touched ⟨v.x,v.y,min 0 ball.velocity.z⟩)
  else match under with
    | none => none
    | some s =>
      let e := max 0.2 ((w.thing? s.id).elim 0 (springs ball))
      let g := max 0.1 w.gravity
      let h := max 0.05 (ball.at_.z - s.at_.z - r)
      let top := max 0.05 (foot + k.hop - s.at_.z - r)
      if !held && (0.3 < ball.velocity.z || h < 0.5*top) then none else
      let hit := (2*g*top).sqrt/e*1.03
      let down := (max 0 (hit*hit - 2*g*h)).sqrt
      let time := (hit - down)/g + hit*e/g
      let v := (place + t.velocity.scale time - ball.at_).flat.scale (1/time)
      some (touched ⟨v.x,v.y,-down⟩)

/-- Take a ball along by the order `dribble` in each tick, while `go` walks. It starts with a ball in the own hands or with a free ball in reach. The state holds the seconds since the last touch of
each player. -/
def dribble (k : Dribble := {}) : Rule (List (Id × Float)) := .keep "ball dribble" (fun _ => []) fun w since => Id.run do
  let mut out : Array Change := #[]
  let mut next := since.filterMap fun (i,s) => if 2 < s then none else some (i,s + w.tick)
  for o in w.orders do
    if o.verb != k.verb || w.stat o.who "act" 1 ≤ 0 then continue
    let some t := w.thing? o.who | continue
    if k.hop ≤ 0 && next.any fun (i,s) => i == o.who && s < k.every - 1e-6 then continue
    for b in balls w do
      let some ball := w.thing? b | continue
      let owner := holder? w b
      if owner.any (· != o.who) then continue
      if owner.isNone && (girth t + k.reach + radius ball < (ball.at_ - t.at_).flat.length || 2*k.fast < (ball.velocity - t.velocity).flat.length || t.foot.z + 1.5 < ball.at_.z) then continue
      if let some c := tap w k o.who t b ball owner.isSome then
        out := out ++ c
        next := (o.who,0) :: next.filter (·.1 != o.who)
      break
  return (out,next)

/-! ## Runners get tired -/

/-- Running costs `cost` of the meter in a second at full speed, and with the square of the speed below it. Everybody gets `back` in a second. An empty meter leaves the share `slow` of the speed.
Only things with the meter take part. -/
def tires (cost : Float := 0.02) (back : Float := 0.005) (slow : Float := 0.6) (meter : String := "stamina") : Rule Unit :=
  .each s!"tires {meter}" (fun t => 0 < t.legs && (t.meter? meter).isSome) fun w i t =>
  let share := (t.velocity - carried t).flat.length/max 0.1 (t.base "walk" 1)
  let time := w.tick*w.pace i
  let left := match t.meter? meter with | some m => within 0 1 (m.value/max 1e-6 m.most) | none => 1
  #[.fill i meter ((back - cost*share*share)*time),.mark {who := i,stat := "walk",times := slow + (1 - slow)*left.sqrt}]

end Gamelib.World.Rules.Contest
