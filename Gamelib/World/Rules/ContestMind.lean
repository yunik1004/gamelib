import Gamelib.World.Rules.ContestSense

/-! Computer players for any contest of `ContestTable`. They get no plan for a sport: `Aims.of` reads the table, and a `Coach` holds tactics, senses and errors. They give the same orders as a human:
`go`, `jump`, and the verbs of the tools.

* With the ball a player compares what a shot, a pass to each partner, a run with the ball and patience are worth in points. The worth of a shot comes from the size and the distance of the goal, the
error of the hand, the enemies near the line and a keeper. A limit of time that ends soon lowers the worth of patience.
* A run with the ball near an enemy can begin with a feint to the other side, as often as `Tactic.feint` says.
* Near the own goal a hard shot is also worth something because it brings the ball away. A keeper does not go behind the line of the own goal.
* Without the ball the one who reaches its forecast way first goes for it. The others follow the set play or the shape of their side, look for a free place, mark an enemy, or guard a zone. Whoever
can reach a ball only in the air jumps for it: for a rebound, a block or a smash.
* In a game over a net the player waits for the allowed bounce, sets up a partner if the table allows more touches, and aims at the place of the other court that is far from all enemies.
* A striker meets a ball that comes into the zone of the thrower. A thrower mixes its tools and places, and throws to a base if a runner stands too far from it. A runner goes on if the ball is late,
waits near the base while a high ball can be caught, and goes back after the catch.
After a change of the jobs each player takes the place of a player of the other side, see `seat`.
Partners of the thrower wait behind the zone until the throw has passed. A fielder throws to the next base.
* With an own ball, as in golf, the player looks at strokes in several directions with their bounces, and takes the one that ends nearest to the next place, without bad zones and bad ground.

What they know: the ball and others only if they see them or a partner tells it, and for a while the place where they were last. See `Coach`. They know the lines, the score, the clocks and who is a
keeper, as everybody on a field does. Nobody sees through a solid thing, but everybody sees through one with the stat `sheer`, such as a net. They do not know the orders of others. All thoughts
happen in the frame of the ground that carries the players, so a field on a sailing ship is like one on land.

Limits: they do not learn beyond `Coach.learn`. The ground can slope. For a field on a planet or on a ship that turns, put them and the judge into `upon`. -/

namespace Gamelib.World.Rules.Contest
open Blockout (Vec)

/-- What all players know about one ball in a tick. `way` begins now. `first` and `second` are the steps of the next two bounces. `arrive` tells for each player the first step at which they can play
the ball. -/
private structure Sight where
  b : Id
  ball : Thing
  holder : Option Id
  way : Array Ball
  first : Nat
  second : Nat
  last : Option Id
  run : Nat
  bounces : Nat
  arrive : Array (Id × String × Nat)

/-- What one player uses in a tick. `left` are the seconds of the limit that ends next. -/
private structure View where
  w : World
  c : Coach
  k : Tactic
  aims : Aims
  i : Id
  t : Thing
  s : Sight
  zones : Array Zone
  men : Array Man
  facts : String → String
  err : Vec
  start : Vec
  slot : Nat
  left : Float
  notes : Notes

/-- The direction of a spot in front of a goal: along the field, and to the left as seen toward the goal. -/
private def frame (goal from_ : Vec) (front left : Float) : Vec :=
  let back := (from_ - goal).flat.unitOr ⟨1,0,0⟩
  goal + back.scale front + (Vec.up.cross (-back)).scale left

namespace View
variable (v : View)
private def zone? (kind : String) (mine : Bool) : Option Zone :=
  (v.zones.find? fun z => z.kind == kind && z.side != "" && (z.side == v.t.side) == mine).orElse fun _ => v.zones.find? fun z => z.kind == kind && z.side == ""
private def goal? (mine : Bool) : Option Zone := (v.aims.goals ++ v.aims.court.toList).findSome? (v.zone? · mine)
private def mates : Array Man := v.men.filter fun m => m.side == v.t.side && m.i != v.i
private def foes : Array Man := v.men.filter fun m => m.side != v.t.side
private def others : List Vec := (v.foes.map (·.at_)).toList
private def speed : Float := max 0.5 (v.w.stat v.i "walk" 1)
private def has (n : Option String) : Bool := n.all fun n => 0 < v.w.stat v.i n
/-- Walk to a place, and brake in time on slippery ground. -/
private def go (p : Vec) (near : Float := 0.15) : Array Change :=
  let d := (p - v.t.at_).flat
  let n := d.length
  let brake := v.w.stat v.i "haste" 40*v.w.stat v.i "grip" 1
  let fast := min (min 1 (n*4/v.speed)) ((1.4*brake*n).sqrt/v.speed)
  if n ≤ near then #[] else #[.order {who := v.i,verb := "go",aim := d.scale (fast/n)}]
/-- The order of a stroke with the error of this player. -/
private def play (k : Tool) (aim : Vec) (amount : Float) : Array Change :=
  let turn := Blockout.Frame.spin Vec.up (v.c.noise*v.err.x) aim.unit
  #[.order {who := v.i,verb := k.verb,aim := turn,amount := within 0 1 (amount*(1 + 0.01*v.c.noise*v.err.y)),target := some v.s.b}]
private def tools (held : Bool) : List Tool := v.c.tools.filter fun k => (if held then k.held || !k.free else !k.held) && v.has k.needs
private def grips (steal : Bool) : List Grip := v.c.grips.filter fun g => (0 < g.steal) == steal && v.has g.needs
private def nearest (l : Array Man) (p : Vec) : Option Man := l.foldl (init := none) fun b m => if b.all fun o => (m.at_ - p).flat.length < (o.at_ - p).flat.length then some m else b
private def mine (j : Option Id) : Bool := j.any fun j => (v.w.thing? j).any (·.side == v.t.side)

/-- The height that a jump adds. -/
private def spring (w : World) (i : Id) : Float := let j := w.stat i "jump"; j*j/(2*max 0.1 (w.gravity*w.stat i "weight" 1))*0.85
/-- Jump if the ball passes above the hands and the jump reaches it. `high` and `reach` belong to the hands. -/
private def leap (high reach : Float) : Array Change := Id.run do
  let j := v.w.stat v.i "jump"
  if j ≤ 0 || v.t.support.isNone then return #[]
  let g := max 0.1 (v.w.gravity*v.w.stat v.i "weight" 1)
  let foot := v.t.foot.z
  for n in [1:min v.s.way.size (Blockout.parts (j/g/v.w.tick) + 2)] do
    let time := n.real*v.w.tick
    let b := v.s.way[n]!.at_
    let up := j*time - g*time*time/2
    let side := (b - (v.t.at_ + v.t.velocity.scale time)).flat.length
    if girth v.t + reach*0.8 < side then continue
    if b.z - foot ≤ high then return #[]
    if b.z - foot - up ≤ high - 0.1 then return #[.order {who := v.i,verb := "jump"}]
  return #[]

/-! ### What a place is worth -/

/-- The usual error of the own hand in degrees. -/
private def wide : Float :=
  let e := (v.c.tools.map fun k => k.error*v.w.stat v.i "hand" 1*v.w.stat v.i s!"hand:{k.verb}" 1).foldl min 10
  (v.c.noise*v.c.noise + e*e + 0.05).sqrt
private def length : Float := match v.goal? true,v.goal? false with | some a,some b => max 5 (b.at_ - a.at_).flat.length | _,_ => 30
/-- The points for a ball in the goal from this distance. -/
private def points (far : Float) : Float := v.aims.values.foldl (fun m (x,n) => if x ≤ far then max m n.real else m) 0
/-- The expected points of a shot from a place. `wide` is the error in degrees. -/
private def shot (z : Zone) (p : Vec) (wide : Float) : Float :=
  let d := (z.at_ - p).flat.length
  let way := (z.at_ - p).flat.unit
  -- From the side a goal looks narrow.
  let half := if v.aims.falls then min z.size.x z.size.y/2 else if z.size.x < z.size.y then way.x.abs*z.size.y/2 else way.y.abs*z.size.x/2
  let q := d*wide*0.01745/max 0.1 half
  let sure := 1/(1 + q*q)
  if v.aims.falls then
    let close := (nearest v.foes p).elim 1 fun m => within 0.35 1 (0.3 + 0.35*(m.at_ - p).flat.length)
    v.points d*sure*close
  else
    let fast := v.c.tools.foldl (fun m k => max m k.fast) 5
    let keeper := v.foes.find? (·.keeper)
    -- The keeper runs to the corner after a short time, and can still lose the ball, more often if it is fast.
    let grip := ((v.c.grips.find? (·.steal ≤ 0)).getD {})
    let x := fast*max 0.3 (1 - 0.012*d)/max 1 grip.fast
    let slip := let y := x*x*x*x; 0.5*y/(1 + y)
    let free := keeper.elim 1 fun k =>
      let off := (k.at_ - z.at_).flat.length
      let part := max 0 (1 - off/max 1 d)
      let gap := half*0.8*part - girth v.t - grip.reach - v.speed*max 0 (d*part/fast - v.c.react)
      if 0.5*v.length < off then 1 else max slip (within 0 1 (0.5 + gap))
    v.points d*sure*free*lane ((v.foes.filter (!·.keeper)).map (·.at_)).toList p z.at_
/-- What the ball is worth at a place for the side with the goal `z` ahead. -/
private def ground (z : Zone) (p : Vec) : Float :=
  let near := max 0 (1 - (z.at_ - p).flat.length/(1.2*v.length))
  v.c.hope*v.points 0*near*near
/-- What a run on toward the goal still brings: a shot from a nearer place, less the danger on the way. -/
private def ahead (z : Zone) (p : Vec) (wide : Float) : Float :=
  if v.aims.falls || v.c.dribble.isNone then 0 else
  let way := (z.at_ - p).flat
  let foes := ((v.foes.filter (!·.keeper)).map (·.at_)).toList
  [3.0,6,9,12].foldl (init := 0) fun m (x : Float) => if way.length < x + 4 then m else
    let q := p + way.unit.scale x
    max m (v.shot z q wide*(-0.04*x).exp*lane foes p q 2.5)
private def worth (z : Zone) (p : Vec) (wide : Float) : Float := max (0.85*max (v.shot z p wide) (v.ahead z p wide)) (v.ground z p)
/-- The price of a ball that the others get here. -/
private def loss (p : Vec) : Float := (v.goal? true).elim 0 fun z => let near := max 0 (1 - (z.at_ - p).flat.length/(1.2*v.length));
  let most := near*near*near*near*near
  v.k.risk*v.points 0*(if v.aims.falls then v.c.hope*(near*near + 1.5*most*near) else v.c.hope*near*near + 1.5*most)

/-! ### Strokes -/

/-- The height of the field, also while the player jumps. -/
private def floor : Float := v.start.z - (v.t.at_.z - v.t.foot.z)
/-- The best place of the other court: far from each enemy, and inside the lines. -/
private def gap (z : Zone) : Vec := Id.run do
  let foes := v.others
  let mut best : Vec × Float := (z.at_,-1)
  for x in [-0.3,0,0.3] do
    for y in [-0.3,0,0.3] do
      let p : Vec := ⟨z.at_.x + x*z.size.x,z.at_.y + y*z.size.y,v.floor + 0.1⟩
      if !z.holds {p with z := z.at_.z} then continue
      let d := foes.foldl (fun m q => min m (q - p).flat.length) 20 + 2*(x*v.err.x + y*v.err.z)
      if best.2 < d then best := (p,d)
  return best.1

/-- A place in a goal: the side that is far from the keeper. -/
private def corner (z : Zone) : Vec :=
  if v.aims.falls then z.at_ else
  let wide := if z.size.x < z.size.y then (⟨0,1,0⟩ : Vec) else ⟨1,0,0⟩
  let half := max 0 (max z.size.x z.size.y/2 - 0.5)
  let sign : Float := match nearest v.foes z.at_ with | some k => if (k.at_ - z.at_).dot wide + 0.5*v.err.y < 0 then 1 else -1 | none => 0
  z.at_ + wide.scale (sign*half*0.8)

private def try_ (tools : List Tool) (from_ goal : Vec) (low : Float := 0.15) (drop : Bool := false) : Option (Array Change) :=
  (solve v.w v.i v.s.ball from_ goal tools low drop (v.s.holder == some v.i)).map fun (k,aim,p) => v.play k aim p

/-- Play over a net: a pass to the partner near the net while the table allows one more touch, or the open place of the other court. -/
private def over (kind : String) (held : Bool) (from_ : Vec) (serve : Bool) : Array Change := Id.run do
  let some court := v.zone? kind false | return #[]
  let tools := v.tools held
  let touch := if v.mine v.s.last && !serve then v.s.run + 1 else 1
  if !serve && touch < v.aims.touches then
    if let some m := nearest v.mates court.at_ then
      -- A high ball near the net, so that the partner can jump.
      let p := m.at_ + m.vel.flat.scale 0.4 + ((court.at_ - m.at_).flat.unit).scale 0.5
      if let some c := v.try_ tools from_ {p with z := v.floor + 1.5} (if 2 ≤ touch then 1.5 else 1.2) then return c
  let box := if serve then v.aims.serve.bind fun k => v.zone? (k.replace "#" (v.facts "number")) false else none
  let goal := match box with | some z => {z.at_ with z := v.floor + 0.1} | none => v.gap court
  -- From above the net a fast ball is best, and from below a slow one.
  let hard := v.t.foot.z + 2.4 < from_.z && !serve
  if let some c := v.try_ tools from_ goal (if hard then 0.2 else 0.4) then return c
  return (tools.head?).elim #[] fun k => v.play k ((goal - from_).flat.unit + ⟨0,0,1⟩) 0.6

/-- What somebody with the ball can do. -/
private inductive Act where | shoot | pass (to : Man) | carry (way : Vec) | wait deriving Inhabited

/-- The player may not begin a dribble again. A catch of the own dribble counts at once, before the judge has written it down. -/
private def kept : Bool := v.facts "kept" == "yes" || v.s.last == some v.i && v.w.events.any fun e => e.kind == "caught" && e.who == some v.i

/-- The chance that a pass arrives: a race between the partner and each enemy to the way of the ball. Whoever first gets to a point of this way no later than the ball takes it. -/
private def safe (from_ to : Vec) (m : Man) : Float :=
  let way := (to - from_).flat
  let fast := if v.c.dribble.isSome && !v.aims.falls then 9.5 else max 5 (0.75*((v.tools false).foldl (fun x k => max x (min k.fast 18)) 5))
  -- An enemy who already reaches the way needs no time.
  let first (p : Vec) (late reach : Float) : Float := Id.run do
    for k in [1:17] do
      let part := k.toFloat/16
      let time := part*way.length/fast
      let far := (from_ + way.scale part - p).flat.length - reach
      if far ≤ 0 || late + far/v.speed ≤ time then return time
    return way.length/fast + 0.3 + max 0 ((to - p).flat.length - reach)/v.speed
  let mine := first m.at_ 0.1 0.7
  v.others.foldl (init := 1) fun x p => min x (within 0.05 1 (0.3 + (first p 0.2 1.2 - mine)/0.5))

/-- A flat pass that rolls to a partner with the speed `arrive`, so that one touch stops it. Nobody may stand near the way. -/
private def roll (tools : List Tool) (from_ to : Vec) (arrive : Float := 8) : Option (Array Change) := do
  let way := (to - from_).flat
  let ball ← v.w.thing? v.s.b
  let ground := (ball.support.map fun s => v.w.stat s.on "roll").getD 0
  let speed := rollSpeed v.w ball ground way.length arrive
  let arm := v.w.stat v.i "arm" 1
  let k ← tools.find? fun k => k.slow ≤ speed && speed ≤ k.fast*arm && !k.rolls
  if lane v.others from_ to 2 < 0.8 || (v.w.ray from_ way.unit way.length fun j => j == v.i || j == v.s.b || (v.w.thing? j).any (0 < ·.legs)).isSome then none else
  return v.play k way.unit ((speed - k.slow)/max 0.01 (k.fast*arm - k.slow))

/-- The way out of the own goal, and a place just in front of it. -/
private def mouth (own : Zone) : Vec × Vec :=
  let to := ((v.goal? false).elim v.t.at_ (·.at_)) - own.at_
  let out : Vec := if own.size.x < own.size.y then ⟨if to.x < 0 then -1 else 1,0,0⟩ else ⟨0,if to.y < 0 then -1 else 1,0⟩
  (out,own.at_ + out.scale (min own.size.x own.size.y/2 + 0.6))
/-- A keeper never goes behind the line of the own goal, where a caught ball is out. -/
private def front (p : Vec) : Vec :=
  if v.w.stat v.i "keeper" ≤ 0 then p else (v.goal? true).elim p fun own =>
    let (out,m) := v.mouth own
    p + out.scale (max 0 ((m - p).dot out))

/-- Use a ball in front of a goal: a shot, a pass, a run with the ball or patience. `must` allows only a stroke now. -/
private def attack (held : Bool) (from_ : Vec) (must : Bool) : Array Change := Id.run do
  let tools := v.tools held
  let some z := v.goal? false | return #[]
  let foes := v.others
  let wide := v.wide
  let late := if v.left < 3 then max 0 (v.left/3 - 0.25) else 1
  -- A hard shot also brings the ball away from the own goal.
  let relief := if v.aims.falls then 0 else 0.15*v.loss from_
  let mut all : List (Act × Float) := if (z.at_ - from_).flat.length < v.k.far then [] else [(.shoot,(v.shot z from_ wide + relief)*v.k.shoot*(1 + 0.05*v.err.z))]
  for m in v.mates do
    let to := m.at_ + m.vel.flat.scale 0.6
    let d := (to - from_).flat.length
    -- Nobody passes to a player behind the last enemies.
    let off := v.aims.behind && !foes.isEmpty && v.ground z from_ < v.ground z to && (v.foes.countP fun f => v.ground z to < v.ground z f.at_) < 2
    if off || d < 2 || 45 < d then continue
    let free := v.safe from_ to m
    let open_ := foes.foldl (fun x p => min x (p - to).flat.length) 5
    let room := if v.c.dribble.isSome && !v.aims.falls then within 0.7 1 (0.7 + 0.1*open_) else within 0.3 1 (0.4 + 0.2*open_)
    let p := free*room*(if d < 4 then 0.7 else 1)*max 0.5 (1 - 0.008*d)
    let x := p*v.worth z to wide*late*v.k.pass*(if 20 < d then v.k.long else 1) - (1 - p)*max (v.loss to) (v.loss ((from_ + to).scale 0.5))
    all := (.pass m,x*(1 + 0.05*v.err.x)) :: all
  -- Who holds the ball in a game for feet does not put it down in front of the own goal.
  let can := v.c.dribble.isSome && !must && !v.kept && (!held || v.aims.falls)
  let way := (z.at_ - v.t.at_).flat.unitOr v.t.frame.ex
  let side : Vec := Vec.up.cross way
  -- A ball on the ground is easier to take than one in the hand.
  let near : Float := if v.aims.falls then 2.6 else 4
  let clear (q : Vec) : Float := foes.foldl (fun x p => if (p - q).flat.length < (p - from_).flat.length + 1 then min x (0.15 + (p - q).flat.length/near) else x) 1
  if can then
    for (x,y) in [(1.0,0.0),(0.77,0.64),(0.77,-0.64),(0.1,1.0),(0.1,-1.0)] do
      let dir := way.scale x + side.scale y
      let q := from_ + dir.scale 2.5
      if (v.w.ray v.t.at_ dir 2.5 fun j => j == v.i || j == v.s.b || (v.w.thing? j).any (0 < ·.legs)).isSome then continue
      let safe := min (clear q) (clear (from_ + dir.scale 1.2))
      all := (.carry dir,(safe*v.worth z q wide*late*v.k.carry - (1 - safe)*v.loss q)) :: all
  if !must && (!held || v.aims.falls) then
    let safe := clear from_
    all := (.wait,(safe*v.worth z from_ wide*late*0.9*v.k.wait - (1 - safe)*v.loss from_)) :: all
  for (a,_) in all.mergeSort fun a b => b.2 ≤ a.2 do
    match a with
    | .shoot =>
      let fast := tools.mergeSort fun a b => b.fast ≤ a.fast
      if let some c := v.try_ fast from_ (v.corner z) 0.15 v.aims.falls then return c
    | .pass m =>
      let p := m.at_ + m.vel.flat.scale 0.5
      if v.c.dribble.isSome && !v.aims.falls then if let some c := v.roll tools from_ p then return c
      let goal := if held then p + ⟨0,0,0.3⟩ else {p with z := p.z - 0.7}
      if let some c := v.try_ tools from_ goal then return c
    | .carry dir => if let some d := v.c.dribble then
      -- A feint: a short step to the other side first. The enemy answers it, and has to turn back.
      let half := v.w.time*2 - (v.w.time*2).floor
      let feint := half < 0.4 && ((v.err.y.abs*1000).toUInt64.toNat % 100).real < 100*v.k.feint && foes.any fun p => (p - from_).flat.length < 3.5
      let dir := if feint then way.scale (dir.dot way) - side.scale (if (dir.dot side).abs < 0.1 then 0.7 else dir.dot side) else dir
      return v.go (v.t.at_ + dir.scale 4) ++ #[.order {who := v.i,verb := d}]
    | .wait => if held then return #[] else if let some d := v.c.dribble then return #[.order {who := v.i,verb := d}]
  return (tools.head?).elim #[] fun k => v.play k (way + ⟨0,0,0.3⟩) 0.7

/-! ### Places -/

/-- The own place of the start, after a change of the ends on the other half, and moved by the habit of the enemy who plays next. -/
private def home : Vec :=
  match v.goal? true,v.goal? false with
  | some own,some foe =>
    let p := if (v.start - foe.at_).flat.length < (v.start - own.at_).flat.length then (own.at_ + foe.at_).scale 0.5 |>.scale 2 |> (· - v.start) else v.start
    if v.c.learn ≤ 0 || v.aims.court.isNone then p else
    let who := if v.facts "play" == "on" then v.s.last else (v.facts "taker").toNat?
    let lean := ((who.bind fun j => v.notes.habits.find? (·.1 == j)).map (·.2)).getD 0
    {(p + (Vec.up.cross (foe.at_ - own.at_).flat.unit).scale (1.5*v.c.learn*lean)) with z := p.z}
  | _,_ => v.start

/-- A free place near `p` for a pass. -/
private def roam (p ball : Vec) (z : Zone) : Vec := Id.run do
  let foes := v.others
  let side := Vec.up.cross (z.at_ - p).flat.unit
  let mut best := (p,-1e9)
  for (x,y) in [(0.0,0.0),(0.0,1.0),(0.0,-1.0),(1.0,0.0),(-0.7,0.0)] do
    let q := p + side.scale (y*v.k.roam) + ((z.at_ - p).flat.unit).scale (x*v.k.roam)
    let open_ := foes.foldl (fun m f => min m (f - q).flat.length) 8
    let x := open_/8 + lane foes ball q - 0.03*(q - v.t.at_).flat.length + (if x == 0 && y == 0 then 0.1 else 0) + 2*v.shot z q v.wide/max 1 (v.points 0)
    if best.2 < x then best := (q,x)
  return best.1

/-- The job of this player in the set play of the side. -/
private def job : Option Job := do
  let (_,_,n,t) ← v.notes.plays.find? (·.1 == v.t.side)
  let p ← v.k.plays[n]?
  let stage ← p.stages[min (p.stages.length - 1) (Blockout.parts ((v.w.time - t)/max 0.1 p.seconds))]?
  stage[v.slot]?

/-- Where this player stands without the ball in attack. -/
private def support (ball : Vec) : Vec := Id.run do
  let some foe := v.goal? false | return v.start
  let own := ((v.goal? true).map (·.at_)).getD v.start
  let mid := (own + foe.at_).scale 0.5
  let line (p : Vec) : Vec :=
    if !v.aims.behind then p else
    -- Stay level with the second last enemy.
    let way := (foe.at_ - own).flat.unit
    let deep := ((v.foes.map fun u => u.at_.dot way).qsort (· > ·)).getD 1 1e9
    p - way.scale (max 0 (p.dot way - max (max (mid.dot way) (ball.dot way)) deep + 0.5))
  match v.job with
  | some (.spot x y) | some (.cut x y) => return frame foe.at_ own x y
  | some (.screen n) =>
    let squad := (v.men.filter fun m => m.side == v.t.side && !m.keeper)
    if let some m := squad[n]? then if let some f := nearest v.foes m.at_ then
      return f.at_ + (foe.at_ - f.at_).flat.unit.scale 0.3 + (ball - f.at_).flat.unit.scale 0.8
  | _ => pure ()
  let base := match v.k.spots[v.slot]? with | some (x,y) => frame foe.at_ own x y | none => let p := v.home + (ball - mid).flat.scale v.k.follow; p
  return line (v.roam (line base) ball foe)

/-- Where this player stands in defence: for a keeper the way between the goal and the ball, and else a zone or an enemy to mark. -/
private def guard (ball : Vec) : Vec := Id.run do
  let some own := v.goal? true | return v.start
  let foe := ((v.goal? false).map (·.at_)).getD v.start
  let wide : Vec := if own.size.x < own.size.y then ⟨0,1,0⟩ else ⟨1,0,0⟩
  if 0 < v.w.stat v.i "keeper" then
    let d := (ball - own.at_).flat
    let taker := if v.facts "play" == "on" then v.s.last else (v.facts "taker").toNat?
    let lean := ((taker.bind fun j => v.notes.habits.find? (·.1 == j)).map (·.2)).getD 0
    return v.front <| own.at_ + d.unit.scale (min 3 (0.25*d.length)) + wide.scale (0.3*v.c.learn*lean*max own.size.x own.size.y)
  if let some (x,y) := v.k.zone[v.slot]? then
    let p := frame own.at_ foe x y
    return p + (ball - p).flat.scale v.k.slide
  let p := v.home + (ball - (own.at_ + foe).scale 0.5).flat.scale (0.75*v.k.follow)
  let some j := (v.notes.marks.find? (·.1 == v.i)).map (·.2) | return p
  let some m := v.men.find? (·.i == j) | return p
  let q := m.at_ + m.vel.scale 0.2
  return p + (q + (own.at_ - q).flat.unit.scale v.k.stand - p).scale v.k.mark

/-! ### Bases, strikers and own balls -/

private def leg : Option Nat := (v.t.fact? "leg").bind (·.toNat?)
private def base? (k : Nat) : Option Zone := (v.c.places[k]?).bind fun s => v.zones.find? (·.kind == s)
/-- The seconds until the enemies can bring the ball to a place. -/
private def threat (p : Vec) : Float := match v.s.holder with
  | some j => if v.mine (some j) then 100 else 0.8 + (v.s.ball.at_ - p).flat.length/25
  | none =>
    let n := v.s.arrive.foldl (fun m (_,s,n) => if s == v.t.side then m else min m n) 1000
    n.real*v.w.tick + 1 + (((v.s.way[n]?).getD (.of v.s.ball)).at_ - p).flat.length/25

/-- A runner goes on if the ball is late, and else waits in the last place, or some meters before it. -/
private def race (k : Nat) (on : Bool) : Array Change := match v.base? k with
  | none => #[]
  | some z =>
    let back := (v.t.fact? "back").any (· != "")
    let time := (z.at_ - v.t.at_).flat.length/v.speed
    -- A high ball that an enemy reaches before it bounces is a caught ball.
    let high := v.s.holder.isNone && v.mine v.s.last && v.s.bounces == 0 && v.s.arrive.any fun (_,s,n) => s != v.t.side && n ≤ v.s.first && n < v.s.way.size
    let dare := 1 + v.c.dare
    if k == 0 then if on then v.go z.at_ else #[] else
    match v.base? (k-1) with
    | none => #[]
    | some y =>
      if on && !back && !high && time < v.threat z.at_*dare then v.go z.at_ else
      let held := v.s.holder.isSome && !v.mine v.s.holder
      let lead := if back || (on && held) then 0 else if high then 3 else v.c.lead
      v.go (y.at_ + (z.at_ - y.at_).flat.unit.scale lead)

/-- Throw to a partner at a place. -/
private def relay (z : Zone) : Option (Array Change) := (v.mates.find? fun u => (u.at_ - z.at_).flat.length < 2.5).bind fun u =>
  v.try_ ((v.tools true).filter (·.held)) v.s.ball.at_ (u.at_ + ⟨0,0,0.3⟩)

/-- A fielder with the ball: throw to the place where the first runner must go, or go there. -/
private def field : Array Change := Id.run do
  let mut best : Option (Zone × Float) := none
  for u in v.foes do
    let some k := u.leg | continue
    let near (k : Nat) : Bool := (v.base? k).any fun y => (y.at_ - u.at_).flat.length < 2
    let back := ((v.w.thing? u.i).bind (·.fact? "back")).any (· != "")
    if let some z := v.base? (if back then k-1 else k) then
      let d := (z.at_ - u.at_).flat.length
      if (back || k == 0 || !near (k-1)) && best.all (d < ·.2) then best := some (z,d)
  let some (z,_) := best | return #[]
  if 4 < (z.at_ - v.t.at_).flat.length then if let some c := v.relay z then return c
  return v.go z.at_

/-- Throw to the striker: one of the tools toward a place in the zone. A runner far from the last base gets a throw to this base. -/
private def pitch : Array Change := Id.run do
  let some z := v.zones.find? (·.kind == v.c.strike) | return #[]
  for u in v.foes do
    if let some (k+1) := u.leg then if let some y := v.base? k then
      if 2.5 < (u.at_ - y.at_).flat.length && 0.6 < v.err.x then if let some c := v.relay y then return c
  let tools := (v.tools true).filter (·.held)
  let n := tools.length
  let pick := tools.drop ((v.err.z.abs*977).toUInt64.toNat % max 1 n) ++ tools
  let wide := Vec.up.cross (z.at_ - v.t.at_).flat.unit
  let sign (x : Float) : Float := if x < 0 then -1 else 1
  let goal := z.at_ + wide.scale (sign v.err.x*v.c.edge*max z.size.x z.size.y) + ⟨0,0,sign v.err.y*v.c.edge*z.size.z⟩
  return (v.try_ (pick.take (max 1 n)) v.s.ball.at_ goal).getD #[]

/-- Strike a ball that comes through the zone of the thrower. A throw that came seldom before surprises and is met late. -/
private def bat : Array Change := (v.tools false).head?.elim #[] fun k =>
  let n := Blockout.parts (k.windup/v.w.tick) + 2
  let known := ((v.s.last.bind fun j => v.notes.throws.find? (·.1 == j)).map (·.2)).getD []
  let late := if let some g := v.c.guess then known.head?.any (· != g) else 0 < v.c.learn && (match known with | x :: l => 2 < l.length && 3*l.countP (· == x) < l.length | _ => false)
  let good := match v.zones.find? (·.kind == v.c.strike) with
    | some z => v.s.way.any fun b => (b.at_ - z.at_).flat.length < z.size.length && (b.at_.z - z.at_.z).abs < z.size.z/2 + 0.1 + 0.05*v.c.noise*v.err.y &&
        ((b.at_ - z.at_).dot (Vec.up.cross v.s.ball.velocity.flat.unit)).abs < max z.size.x z.size.y/2 + 0.1 + 0.05*v.c.noise*v.err.y
    | none => true
  -- The eye errs by some hundredths of a second, and a surprise costs more.
  let slip := 0.06*v.c.noise*v.w.stat v.i "hand" 1*v.err.x - (if late then 0.14 else 0)
  let n := (within 1 (2*n.real) (n.real + (slip/v.w.tick).round)).toUInt64.toNat
  let off (m : Nat) : Float := (v.s.way[m]?).elim 1e9 fun b =>
    if v.t.foot.z + k.low < b.at_.z && b.at_.z < v.t.foot.z + k.high then (b.at_ - v.t.at_).flat.length else 1e9
  -- Swing so that the bat meets the ball where it is nearest.
  let meets := off n < girth v.t + k.reach*0.9 && off n ≤ off (n+1)
  if !meets || !good then #[] else
  let way := (v.s.ball.velocity.flat.scale (-1)).unit
  v.play k (Blockout.Frame.spin Vec.up (18*v.err.y) way + ⟨0,0,0.25 + 0.15*v.err.z⟩) 1

/-- A rolling stroke that ends half a meter behind the hole, also on a slope. -/
private def putt (k : Tool) (ball : Thing) (goal : Vec) : Array Change := Id.run do
  let d := (goal - ball.at_).flat.length
  let dir := (goal - ball.at_).flat.unitOr ⟨1,0,0⟩
  let ground := (ball.support.map fun s => v.w.stat s.on "roll").getD 0
  let goal := goal + dir.scale 0.4
  let mut vel := dir.scale (rollSpeed v.w ball ground (d + 0.4))
  for _ in [0:6] do
    let l := forecast v.w ball ⟨ball.at_,vel,(Vec.up.cross vel).scale (1/radius ball),true⟩ 15 (2*v.w.tick)
    let miss := (goal - (l.back?.getD (.of ball)).at_).flat
    if miss.length < 0.05 then break
    vel := vel + miss.scale (0.6*vel.length/max 0.5 d)
  let fast := k.fast*v.w.stat v.i "arm" 1
  return v.play k vel.flat ((vel.length - k.slow)/max 0.01 (fast - k.slow))

/-- Play the own ball to the next place. -/
private def solo : Array Change := Id.run do
  let ball := v.s.ball
  if ball.support.isNone || 0.15 < ball.velocity.length || 0 < v.w.stat v.i "busy" then return #[]
  -- A ball that has been in the last place has no number any more.
  let some z := ((ball.fact? "leg").bind (·.toNat?)).bind v.base? | return #[]
  let way := (z.at_ - ball.at_).flat
  let d := way.length
  let dir := way.unitOr ⟨1,0,0⟩
  let spot := ball.at_ - dir.scale (girth v.t + 0.35)
  if 0.3 < (spot - v.t.at_).flat.length then
    -- Do not walk over the ball.
    let q := (v.t.at_ - ball.at_).flat
    return v.go (if 0 < q.dot dir && q.length < 3 then ball.at_ + (⟨-dir.y,dir.x,0⟩ : Vec).scale 1.5 - dir.scale 1.5 else spot) 0.1
  let turn := v.facts "turn"
  if turn != "" && turn != v.t.side then return #[]
  let all := v.tools false
  let clean := ball.support.all fun s => 0.8 < v.w.stat s.on "lie" 1
  if d < 15 && clean then if let some k := all.find? (·.rolls) then return v.putt k ball z.at_
  let fly := all.filter (!·.rolls)
  let bad (p : Vec) : Float := if v.zones.any fun y => (v.aims.bad.contains y.kind || v.c.avoid.contains y.kind) && y.holds (p + ⟨0,0,0.05⟩) then 60 else
    match v.w.ray (p + ⟨0,0,0.3⟩) ⟨0,0,-1⟩ 2 fun j => j == v.s.b with
    | some s => 40*(1 - within 0 1 (v.w.stat s.id "lie" 1)) | none => 60
  -- Think of whole strokes with their bounces, straight on and around what is in the way, and correct the place of the landing.
  let mut best : Option ((Tool × Vec × Float) × Float) := none
  for (turn,share) in [(0.0,1.0),(0,0.7),(12,1),(-12,1),(25,0.8),(-25,0.8),(45,0.5),(-45,0.5)] do
    if best.any (·.2 < 0.15*d) then break
    let dir := Blockout.Frame.spin Vec.up turn dir
    let far := share*d
    let mut part : Float := 0.9
    for _ in [0:4] do
      let goal := {(ball.at_ + dir.scale (part*far)) with z := z.at_.z + radius ball + 0.05}
      let some (k,aim,p) := solve v.w v.i ball ball.at_ goal fly (0.8 + d/60) | break
      let l := forecast v.w ball ⟨ball.at_,aim,(Vec.up.cross dir).scale (k.top*0.1047),false⟩ 20 (2*v.w.tick)
      let gain := ((v.notes.roll.find? (·.1 == v.s.b)).map (·.2.1)).getD 1
      let stop := ball.at_ + ((l.back?.getD (.of ball)).at_ - ball.at_).scale gain
      let cost := (z.at_ - stop).flat.length + bad stop
      if best.all (cost < ·.2) then best := some ((k,aim,p),cost)
      let got := (stop - ball.at_).flat.length
      if (got - far).abs < 0.03*far then break
      part := within 0.3 1 (part*far/max 1 got)
  if let some ((k,aim,p),_) := best then return v.play k aim p
  let k := fly.foldl (fun m k => if m.fast < k.fast then k else m) ((fly.head?).getD {verb := ""})
  return v.play k (dir + ⟨0,0,0.4⟩) 1

/-! ### All orders -/

/-- Go for a free ball and play it. -/
private def chase (me : Nat) : Array Change := Id.run do
  let t := v.t
  let s := v.s
  let meet := ((s.way[me]?).getD (.of s.ball)).at_
  let near (k : Tool) (n : Nat) : Option Vec := do
    let b ← s.way[n]?
    let u := t.at_ + t.velocity.scale (n.real*v.w.tick)
    let foot := t.foot.z + if t.support.isSome then 0 else t.velocity.z*n.real*v.w.tick
    if (b.at_ - u).flat.length < girth t + k.reach*0.85 && k.low ≤ b.at_.z - foot && b.at_.z - foot ≤ k.high - 0.05 then some b.at_ else none
  let after (k : Tool) := Blockout.parts (k.windup/v.w.tick) + 1
  let close := (s.ball.at_ - t.at_).flat.length
  if let some kind := v.aims.court then
    let tools := v.tools false
    let ready := tools.any fun k => let n := after k; me ≤ n && (near k n).isSome
    let other := v.zone? kind false
    let goal := meet - (other.elim ({} : Vec) fun z => (z.at_ - meet).flat.unit.scale (girth t + 0.35))
    -- Near the net, the last touch of a side comes from a jump.
    let last := v.mine s.last && v.aims.touches ≤ s.run + 1
    let jump := if 1 < v.aims.touches && last then (tools.head?).elim #[] fun k => v.leap k.high k.reach else #[]
    return v.go goal ++ jump ++ (if ready && jump.isEmpty then v.over kind false (((tools.head?).bind fun k => near k (after k)).getD meet) false else #[])
  if let some g := (v.grips false).head? then
    let catch_ : Array Change := if close < girth t + g.reach + 1 then #[.order {who := v.i,verb := g.verb,target := some s.b}] else #[]
    let way := s.ball.velocity - t.velocity
    if s.last == some v.i then
      -- Go on with a dribble, and do not catch an own throw that leaves.
      if v.c.dribble.isSome && !v.kept && close < girth t + 1 && way.flat.length < 4 then
        let l := v.attack true s.ball.at_ false
        return if l.any (fun | .order o => some o.verb == v.c.dribble | _ => false) then l else catch_
      if 3 < way.length && 0 < way.dot (s.ball.at_ - t.at_) then return #[]
    -- A partner leaves a throw to the striker alone until it has passed, and waits behind.
    if v.aims.rival && v.facts "rival" != "" && s.run == 1 then if let some z := v.zones.find? (·.kind == v.c.strike) then
      let dir := s.ball.velocity.flat.unit
      let to := (z.at_ - s.ball.at_).flat
      if 3 < s.ball.velocity.flat.length && -0.5 < to.dot dir && (to - dir.scale (to.dot dir)).length < 2.5 then return v.go (z.at_ + dir.scale 1.5)
    return v.go (v.front meet) ++ catch_ ++ v.leap g.high g.reach
  -- Do not stop an own pass that leaves.
  let rest := (s.ball.velocity - t.velocity).flat
  if s.last == some v.i && 5 < rest.length && 0 < rest.dot (s.ball.at_ - t.at_) then return v.go v.start
  if close < girth t + 0.9 && s.ball.at_.z < t.foot.z + 1 then return v.attack false s.ball.at_ false
  -- A ball at the height of the body: take it down.
  if let some d := v.c.dribble then if close < girth t + 1.2 && s.ball.at_.z < t.foot.z + 1.5 && s.last != some v.i then return v.go meet ++ #[.order {who := v.i,verb := d}]
  return v.go meet

/-- The players of the side who go to an enemy with the ball. -/
private def presses (ball : Vec) : Bool :=
  let far := (v.goal? true).elim 0 fun z => (ball - z.at_).flat.length
  let mine := (ball - v.t.at_).flat.length
  0 == v.w.stat v.i "keeper" && far ≤ v.k.block*v.length && (v.mates.countP fun m => !m.keeper && let d := (m.at_ - ball).flat.length; d < mine || d == mine && m.i < v.i) < v.k.press

/-- All orders of one player in this tick, and the place to which a player without a better task goes. `spot` is the place from before. -/
private def act (stand : Vec → Bool → Vec) : Array Change := Id.run do
  let s := v.s
  let ball := s.ball.at_
  let on := v.facts "play" == "on"
  let self := toString v.i
  let held := s.holder == some v.i
  if v.aims.own then return if on || v.facts "ready" == "yes" then v.solo else #[]
  if !on then
    if let some k := v.leg then return v.race k false
    if v.facts "rival" == self then return #[]
    if v.facts "taker" != self || v.facts "ready" != "yes" then return if v.aims.rival then v.go v.start else v.go (stand ball (v.facts "side" == v.t.side))
    if v.aims.rival then return v.pitch
    if held then return match v.aims.court with | some kind => v.over kind true ball true | none => v.attack true ball true
    let way := ((v.goal? false).elim ({} : Vec) fun z => (z.at_ - ball).flat.unit)
    let spot := ball - way.scale (girth v.t + 0.3)
    return if (spot - v.t.at_).flat.length < 0.35 then v.attack false ball true else v.go spot
  if let some k := v.leg then return v.race k true
  if v.facts "rival" == self && !v.mine s.last then return v.bat
  let offence := v.aims.rival && v.facts "side" != v.t.side
  if offence then return #[]
  if held then return if v.aims.rival then v.field else v.attack true ball false
  -- The first of this side who can play the ball.
  let barred (j : Id) : Bool := v.aims.single && s.last == some j || v.aims.alternate && 1 < v.slot + v.mates.size && v.notes.last.any (· == (v.t.side,j))
  let team := s.arrive.filter fun (j,x,_) => x == v.t.side && !barred j
  let first := team.foldl (init := (none : Option (Id × Nat))) fun m (j,_,n) => if m.all (n < ·.2) then some (j,n) else m
  let chaser := !barred v.i && first.any (·.1 == v.i)
  match s.holder with
  | some h =>
    if v.mine (some h) then return if v.aims.rival then #[] else v.go (stand ball true)
    if v.aims.rival || !v.presses ball then return v.go (stand ball false)
    let close := (ball - v.t.at_).flat.length
    let tries := (v.err.y.abs*1000).toUInt64.toNat % 100 < (50*v.k.grab).toUInt64.toNat
    let steal := (v.grips true).filterMap fun g => if tries && close < girth v.t + g.reach + 0.2 then some (Change.order {who := v.i,verb := g.verb,target := some s.b}) else none
    let way := ((v.goal? true).elim ({} : Vec) fun z => (z.at_ - ball).flat.unit)
    return v.go (if v.k.gap ≤ 0 then ball else ball + way.scale (girth v.t + v.k.gap)) 0.2 ++ steal.toArray
  | none =>
    if v.aims.court.isSome then
      -- Leave a ball that goes out, or that goes to the others.
      let some own := v.aims.court.bind (v.zone? · true) | return #[]
      let lands := (s.way[s.first]?).any fun b => own.holds {b.at_ with z := own.at_.z}
      let ours := if v.aims.bounces == 1 then lands || v.mine s.last else 0 < s.bounces && !v.mine s.last || lands && !v.mine s.last
      return if chaser && ours && !(v.mine s.last && v.aims.touches ≤ s.run) then v.chase ((first.map (·.2)).getD 0) else v.go v.home
    let ours := v.mine s.last
    if chaser && !(s.last == some v.i && ball.z - v.t.foot.z > 2.5) then return v.chase ((first.map (·.2)).getD 0)
    if v.aims.rival then
      -- Cover the base that nobody else of this side is nearer to.
      let free := team.filter fun (j,_,_) => first.all (·.1 != j)
      for k in [0:v.c.places.length] do
        if let some z := v.base? k then
          let near := free.foldl (init := (none : Option (Id × Float))) fun m (j,_,_) => let d := ((v.w.thing? j).map fun u => (u.at_ - z.at_).flat.length).getD 1e9
            if m.all (d < ·.2) then some (j,d) else m
          if near.any (·.1 == v.i) then return v.go z.at_
      return #[]
    -- Block a ball of the others that comes near, and go to the place where a shot comes down.
    let hand : Array Change := if ours then #[] else match (v.grips false).head? with
      | some g => (if (ball - v.t.at_).flat.length < girth v.t + g.reach + 1 then #[.order {who := v.i,verb := g.verb,target := some s.b}] else #[]) ++ v.leap g.high g.reach
      | none => #[]
    let down := v.aims.falls && v.t.foot.z + 2.5 < ball.z
    if ours && down then
      if let some b := s.way[s.first]? then
        if (team.countP fun (j,_,n) => j != v.i && n < ((team.find? (·.1 == v.i)).map (·.2.2)).getD 0) ≤ v.k.crash then return v.go b.at_ 0.5
    return v.go (stand ball ours) ++ hand
end View

/-- The first step at which somebody can play the ball on its way, between the steps `low` and `high`. `top` is the height that the hands reach. -/
private def reaches (w : World) (i : Id) (t : Thing) (way : Array Ball) (low high : Nat) (reach top : Float) : Nat := Id.run do
  let speed := w.stat i "walk" 1*w.tick
  let foot := t.foot.z
  for n in [low:min (high + 1) way.size] do
    let p := way[n]!.at_
    if p.z < foot + top then
      let dx := p.x - t.at_.x
      let dy := p.y - t.at_.y
      let r := reach + speed*n.real
      if dx*dx + dy*dy ≤ r*r then return n
  -- Too late: the nearest one still comes first.
  return way.size + Blockout.parts (((way.back?.map fun b => (b.at_ - t.at_).flat.length).getD 0)/max 0.01 speed)

/-- The next forecast of each ball. An old one goes on for the time of the reaction. -/
private def sight (w : World) (c : Coach) (aims : Aims) (notes : Notes) (u : Vec) (men : Array (Id × Thing)) (fact : String → String) (b : Id) (ball : Thing) :
    Sight × (Id × Float × Array Ball) := Id.run do
  let now := w.time
  let holder := holder? w b
  let old := notes.ways.find? fun (j,at_,_) => j == b && now - at_ < c.react
  let (at_,l) := match old with
    | some (_,x) => x
    | none => (now,if holder.isSome || aims.own || ball.velocity.length < 0.05 then #[Ball.of ball] else forecast w ball (.of ball) 3)
  let drift := u.scale (now - at_)
  let keep := (b,at_,l)
  let l := if holder.isSome then #[Ball.of ball] else l.extract (min (l.size - 1) (w.ticks (now - at_ + 1e-6))) l.size
  let l := if u == {} then l else l.map fun x => {x with at_ := x.at_ + drift}
  -- The next two bounces.
  let mut first := l.size
  let mut second := l.size
  if aims.court.isSome || aims.rival || aims.falls then
    for n in [1:l.size] do
      if l[n-1]!.vel.z < -0.3 && 0 ≤ l[n]!.vel.z then
        if first == l.size then first := n else if second == l.size then second := n
  let last := (fact "last").toNat?
  let side := ((last.bind w.thing?).map (·.side)).getD ""
  let (low,high) := if aims.bounces == 1 then (0,first) else if aims.bounces == 2 then (if fact "bounces" == "0" then (first + 3,second) else (0,first)) else (0,l.size)
  let run := ((fact "run").toNat?).getD 0
  -- Nobody stops a high throw of a partner on its way up.
  let rise := if aims.falls then ((l.findIdx? fun x => x.vel.z ≤ 0).getD 0) else 0
  let arrive := if aims.own then #[] else men.map fun (i,t) =>
    (i,t.side,reaches w i t l (if t.side == side && 2 < ball.velocity.z then max low rise else low) high (girth t + 0.5)
      (2.3 + (if aims.falls || aims.court.isSome && aims.bounces != 2 && t.side == side && aims.touches ≤ run + 1 then View.spring w i else 0)))
  return ({b,ball,holder,way := l,first,second,last,run,bounces := ((fact "bounces").toNat?).getD 0,arrive},keep)

/-- The computer players of a coach: all bodies with the fact `mind` and this name. They read the facts of the judge with the name of the table. -/
def players (name : String) (c : Coach) : Rule Notes := .keep s!"players {name}" (fun _ => {}) fun w notes => Id.run do
  let men := w.all.filter fun (_,t) => 0 < t.legs && t.side != "" && ((t.fact? "mind").isSome || 0 < t.base "watched") && (t.fact? "off").all (· == "")
  let mine := men.filter fun (i,t) => t.fact? "mind" == some name && 0 < w.stat i "act" 1
  let some game := (w.find? c.table.name).bind w.thing? | return (#[],notes)
  if mine.isEmpty || (game.fact? "winner").isSome then return (#[],notes)
  let fact (k : String) : String := (game.fact? k).getD ""
  let aims := Aims.of c.table
  let now := w.time
  -- The ground that carries the players moves, so think in its frame.
  let u := ((mine.findSome? fun ((_,t) : Id × Thing) => t.support.map fun (s : Support) => s.velocity).getD {}).flat
  let u := if u.length < 0.01 || aims.own then {} else u
  let w := riding w u
  let men := if u == {} then men else men.map fun (i,t) => (i,(w.thing? i).getD t)
  let mine := if u == {} then mine else mine.map fun (i,t) => (i,(w.thing? i).getD t)
  let zones := zones w
  let homes := if notes.homes.isEmpty then (men.map fun (i,t) => (i,pin w t.at_)).toList else notes.homes
  let mut ways := []
  let mut sights : Array Sight := #[]
  for b in balls w do
    let some ball := w.thing? b | continue
    if c.table.ball != "" && ball.name != c.table.ball && ball.kind != c.table.ball then continue
    let (s,keep) := sight w c aims notes u men fact b ball
    ways := keep :: ways
    sights := sights.push s
  let notes := if aims.own then practise w notes else notes
  let mut notes := study w (if c.guess.isSome then max 0.001 c.learn else c.learn) (if c.knows || aims.own then notes else looks w c men ((sights[0]?).map (·.ball.at_)) u notes)
  let sides := (mine.toList.map (·.2.side)).eraseDups
  -- The score, the clock and the limit that ends next.
  let heads := ((men.toList.map (·.2.side)).eraseDups).map fun s => (s,((w.head? s).bind w.thing?))
  let (good,less) := c.table.best.headD ("point",false)
  let lead (s : String) : Int :=
    let n (x : Option Thing) : Int := (x.map (·.count good)).getD 0
    let own := n ((heads.find? (·.1 == s)).bind (·.2))
    let l := (heads.filter (·.1 != s)).map (n ·.2)
    let other := l.foldl (if less then min else max) (l.headD 0)
    if less then other - own else own - other
  let periods := c.table.periods - 1 - ((fact "period").toNat?).getD 0
  let clock := ((game.meter? "clock").map (·.value)).getD 1e9
  let tactics := sides.map fun s => (s,c.now (lead s) (clock + periods.real*c.table.seconds))
  let tactic (s : String) : Tactic := ((tactics.find? (·.1 == s)).map (·.2)).getD c.tactic
  let left := c.table.limits.foldl (init := clock) fun m l => if l.over matches .side then min m (((game.meter? l.name).map (·.value)).getD 1e9) else m
  let ball := sights[0]?
  let owner := ((ball.bind fun s => s.holder.orElse fun _ => s.last).bind w.thing?).map (·.side)
  if !aims.own && tactics.any (!·.2.plays.isEmpty) then
    notes := chosen w tactic sides (fun s => if fact "play" == "on" then (if owner == some s then "" else "/away") else if fact "side" == s then fact "play" else "/away") notes
  -- What the players of a side know together.
  let rows (s : String) : List Nat := (men.zipIdx.filterMap fun ((_,t),a) => if t.side == s then some a else none).toList
  let shared := if aims.own then [] else sides.map fun s => (s,believed w c men u notes (rows s))
  let think := max 1 (w.ticks c.react)
  if !aims.own && c.tactic.zone.isEmpty && aims.court.isNone && !aims.rival && w.steps % think == 0 then
    notes := {notes with marks := shared.flatMap fun (s,l) =>
      match (aims.goals.findSome? fun g => zones.find? fun z => z.kind == g && z.side == s) with
      | some z => markers z.at_ (men.filter fun (_,t) => t.side == s && t.base "keeper" ≤ 0) (l.filter fun m => m.side != s && !m.keeper)
      | none => []}
  let mut balls := notes.balls.filter fun (_,at_,_) => now - at_ ≤ c.memory
  let mut out : Array Change := #[]
  let mut spots := notes.spots
  for (i,t) in mine do
    let some s := (if aims.own then sights.find? (·.ball.side == t.side) else ball) | continue
    -- A player who does not see the ball goes to the place where it was last. Partners tell it.
    let sees (i : Id) (t : Thing) : Bool := s.holder == some i || (w.ray (t.at_ + ⟨0,0,0.5⟩) (s.ball.at_ - t.at_ - ⟨0,0,0.5⟩).unit (max 0 ((s.ball.at_ - t.at_).length - radius s.ball - 0.1))
      fun j => j == i || j == s.b || some j == s.holder || (w.thing? j).any fun x => 0 < x.legs || 0 < x.base "sheer").isNone
    let know := c.knows || aims.own || fact "play" != "on" || sees i t || c.tells && mine.any fun (j,o) => j != i && o.side == t.side && sees j o
    if !know then
      if let some (_,_,p) := balls.find? (·.1 == i) then
        let p := if aims.court.isSome then ((homes.find? (·.1 == i)).map (·.2.now w)).getD t.at_ - u.scale now else p
        let d := (p + u.scale now - t.at_).flat
        if 0.5 < d.length then out := out.push (.order {who := i,verb := "go",aim := d.unit})
      continue
    balls := (i,now,s.ball.at_ - u.scale now) :: balls.filter (·.1 != i)
    -- The errors of a player change two times in a second.
    let d := Lab.Dice.ofSeed (w.seed + 7919*i + 104729*(now*2).toUInt64.toNat)
    let (x,d) := bell d
    let (y,d) := bell d
    let (z,_) := bell d
    let row := (men.findIdx? (·.1 == i)).getD 0
    let known := if aims.own then #[] else if c.tells || c.knows then ((shared.find? (·.1 == t.side)).map (·.2)).getD #[] else believed w c men u notes [row]
    let slot := men.foldl (init := 0) fun n (j,o) => if j < i && o.side == t.side && o.base "keeper" ≤ 0 then n + 1 else n
    let j := if aims.rival then seat (men.map fun (i,t) => (i,t.side)).toList (fact "first") (fact "side") i else i
    let start := ((homes.find? (·.1 == j)).map (·.2.now w)).getD t.start.at_
    let v : View := {w,c,k := tactic t.side,aims,i,t,s,zones,men := known,facts := fact,err := ⟨x,y,z⟩,start,slot,left,notes}
    -- Without the ball a player thinks about the own place only after each reaction time.
    let old := if (w.steps + i) % think == 0 then none else (spots.find? (·.1 == i)).map (·.2 + u.scale now)
    let fresh (ball : Vec) (attack : Bool) : Vec := if attack then v.support ball else v.guard ball
    let attack := if fact "play" == "on" then owner == some t.side else fact "side" == t.side
    let now_ := if aims.own || aims.court.isSome || aims.rival then v.home else old.getD (fresh s.ball.at_ attack)
    if old.isNone then spots := (i,now_ - u.scale now) :: spots.filter (·.1 != i)
    out := out ++ v.act fun _ _ => now_
  return (out,{notes with ways,balls,homes,spots})

end Gamelib.World.Rules.Contest
