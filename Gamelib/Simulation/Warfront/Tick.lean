import Gamelib.Simulation.Warfront.Basic

/-! One tick of a real-time battle. All bodies think about the same moment, and all damage of a tick arrives together, so no side gains from its place in the list.

The order of a tick: moods, shields and lives go on. Each body looks for a target, uses a power, strikes or walks. Shots land. Damage arrives and bodies fall. At last the bodies push each other apart.

Limits: rocks stop walks, and they stop no shot and no view. Buildings push walkers aside and do not change the way that a walker plans, so close a gap with a rock. Powers of one tick run in the order of the bodies. -/

namespace Gamelib.Warfront.War
open Lab (Dice)
variable (g : War)

/-! ## Damage and powers -/

private def mood (b : Body) (f : Condition → Nat) : Nat := Condition.over b.moods f 100
/-- The damage that a body sends out for a listed number. -/
def _root_.Gamelib.Warfront.Body.deals (b : Body) (damage : Nat) : Nat := damage*b.boost.deals/100*mood b (·.deals)/100
/-- The damage that arrives. A hit that the hide does not stop takes at least one point. -/
def arrives (b : Body) (damage pass : Nat) : Nat :=
  if damage = 0 || pass = 0 then 0 else max 1 (damage*pass/100*mood b (·.takes)/100-((g.kind b.kind).plate+b.boost.plate))

private def reaches (b : Body) (at_ : Spot) (radius : Nat) : Bool := at_.within b.at_ (radius+(g.kind b.kind).radius)
/-- The bodies in an area. `focus` can name a body. -/
def inside (w : World) (b : Body) (focus : Option Nat) (at_ : Spot) : Area → Array Body
  | .self => #[b]
  | .focus => ((focus.bind w.body?).map fun t => #[t]).getD #[]
  | .foes r => w.bodies.filter fun o => w.foes o.side b.side && g.reaches o b.at_ r
  | .allies r => w.bodies.filter fun o => !w.foes o.side b.side && g.reaches o b.at_ r
  | .burst r => w.bodies.filter fun o => w.foes o.side b.side && g.reaches o at_ r
  | .rally r => w.bodies.filter fun o => !w.foes o.side b.side && g.reaches o at_ r

/-- Give health to a body, up to its full health. -/
def heal (w : World) (by_ : Source) (id amount : Nat) : World := match w.body? id with
  | some t => let n := min amount (t.full-t.health)
    if t.health = 0 || n = 0 then w else {w.modify id fun t => {t with health := t.health+n} with healed := w.healed.modify (by_.side*g.size+by_.kind) (·+n)}
  | none => w

def _root_.Gamelib.Warfront.World.give (w : World) (id : Nat) (mood : Condition) (by_ : Source) : World := w.modify id fun t => {t with moods := Condition.add t.moods mood by_}

/-- Do one act of a body. Damage arrives at the end of the tick, and everything else happens at once. -/
def act (w : World) (b : Body) (focus : Option Nat) (at_ : Spot) (a : Act) : World :=
  -- The body can have moved or changed by an act before this one.
  let b := (w.body? b.id).getD b
  let land (t : Body) (to : Spot) : Spot := let p := g.ground.clamp to; if g.flies.getD t.kind false || g.open_ p then p else t.at_
  match a with
  | .hurt damage harm area =>
    let l := (g.inside w b focus at_ area).filter fun t => w.foes t.side b.side
    {w with hits := l.foldl (fun h t => h.push {to := t.id,damage := b.deals damage,pass := g.rules.passes harm (g.kind t.kind).hide,by_ := b.source}) w.hits}
  | .heal n area => (g.inside w b focus at_ area).foldl (fun w t => if w.foes t.side b.side then w else g.heal w b.source t.id n) w
  | .give m ticks area => match g.rules.moods.find? (·.name == m) with
    | some s => (g.inside w b focus at_ area).foldl (fun w t => w.give t.id {s with ticks} b.source) w
    | none => w
  | .call kind n => (List.range n).foldl (fun w i =>
      let shift : Spot := match i%4 with | 0 => (30,0) | 1 => (-30,0) | 2 => (0,30) | _ => (0,-30)
      (g.add w (g.rules.kind kind) b.side (land b (b.at_.1+shift.1,b.at_.2+shift.2)) (match b.order with | .hold => .push b.at_ | o => o)).1) w
  | .leap most => w.modify b.id fun t => {t with at_ := land t (t.at_.toward at_ (min most (t.at_.far at_-(focus.bind w.body?).elim 0 fun o => (g.kind o.kind).radius+(g.kind t.kind).radius))),via := none}
  | .back most => w.modify b.id fun t => {t with at_ := land t (t.at_.away at_ most),via := none}
  | .shove d area => (g.inside w b focus at_ area).foldl (fun w t => if t.id = b.id || (g.kind t.kind).firm || (g.kind t.kind).speed = 0 then w else w.modify t.id fun t => {t with at_ := land t (t.at_.away b.at_ d),via := none}) w
  | .taunt ticks area => (g.inside w b focus at_ area).foldl (fun w t => if w.foes t.side b.side && (g.able.getD t.kind #[]).getD b.kind false then w.modify t.id ({· with bait := some (b.id,w.time+ticks)}) else w) w
  | .own word => g.rules.own word w b at_

/-- Use a power now. Its rest and its fuel count from here. -/
def spend (w : World) (id power : Nat) (focus : Option Nat) (at_ : Spot) : World :=
  match w.body? id with
  | none => w
  | some b => match (g.kind b.kind).powers[power]? with
    | none => w
    | some p =>
      let w := w.modify id fun b => {b with cools := b.cools.setIfInBounds power (w.time+p.cool),fuel := b.fuel-p.fuel,busy := max b.busy (w.time+p.busy)}
      p.acts.foldl (fun w a => g.act w b focus at_ a) w

/-- The body can use this power now, if its moment is right. -/
def fit (time : Nat) (b : Body) (power : Nat) : Bool := match (g.kind b.kind).powers[power]? with
  | some p => b.cools.getD power 0 ≤ time && p.fuel ≤ b.fuel && b.busy ≤ time && 0 < b.health && !Condition.held b.moods
  | none => false

/-! ## The parts of a tick -/

/-- Moods, shields, fuel and lives go on. -/
private def wear (w : World) : World := Id.run do
  -- Most bodies have nothing that goes on.
  let quiet (b : Body) : Bool := b.moods.isEmpty && (let k := g.kind b.kind; k.tank.every = 0 && k.life = 0 && k.shield.isNone && k.heals.isNone)
  if w.bodies.all quiet then return if w.doomed.isEmpty then w else {w with doomed := []}
  let t := w.time
  let mut bodies := w.bodies
  let mut healed := w.healed
  let mut dealt := w.dealt
  let mut first := w.first
  let mut doomed := []
  for i in [0:bodies.size] do
    let some b := bodies[i]? | continue
    let k := g.kind b.kind
    if quiet b then continue
    let mut b := b
    if !b.moods.isEmpty then
      for (by_,n) in Condition.pulses b.moods do
        if b.health = 0 then continue
        let row := by_.side*g.size+by_.kind
        if n < 0 then
          let hurt := min b.health n.natAbs
          b := {b with health := b.health-hurt}
          dealt := dealt.modify (row*g.size+b.kind) (·+hurt)
          if (first.getD by_.side none).isNone then first := first.setIfInBounds by_.side (some t)
          if b.health = 0 then doomed := (b.id,by_) :: doomed
        else
          healed := healed.modify row (·+min n.toNat (b.full-b.health))
          b := {b with health := min b.full (b.health+n.toNat)}
      b := {b with moods := Condition.next b.moods}
    if let some s := k.shield then
      if b.shield < s.points && b.hurtAt+s.wait ≤ t then b := {b with shield := min s.points (b.shield+s.gain)}
    if let some (every,n) := k.heals then
      if b.health < b.full && 0 < b.health && t%(max 1 every) = 0 then
        healed := healed.modify (b.side*g.size+b.kind) (·+min n (b.full-b.health))
        b := {b with health := min b.full (b.health+n)}
    if 0 < k.tank.every && b.fuel < k.tank.most && t%k.tank.every = 0 then b := {b with fuel := b.fuel+1}
    if 0 < k.life && b.born+k.life ≤ t then b := {b with health := 0}
    bodies := bodies.set! i b
  return {w with bodies,healed,dealt,first,doomed}

/-- Any liked target comes before any other one. The number has a name, because compiled code reads a number of this size from a text at each use. -/
private def aside : Nat := 10^17
/-- The best target among the bodies from the number `i` on. This loop runs for all pairs, so it makes no object.
`far_` is the reach of the look and `blind` the least distance, both with the own radius. -/
private def search (l : @& Array Body) (side : Nat) (teams : @& Array Nat) (b : @& Body) (k : @& Kind)
    (able liked : @& Array Bool) (far_ blind : @& Nat) (wide : Bool) : Nat → Nat → Option Body → Nat → Option Body
  | 0,_,best,_ => best
  | n+1,i,best,value => match l[i]? with
    | none => best
    | some o =>
      if teams.getD o.side o.side = side || o.health = 0 || !able.getD o.kind false then search l side teams b k able liked far_ blind wide n (i+1) best value else
      let kind := g.kind o.kind
      let r := far_+kind.radius
      let dx := (o.at_.1-b.at_.1).natAbs
      if r < dx then search l side teams b k able liked far_ blind wide n (i+1) best value else
      let dy := (o.at_.2-b.at_.2).natAbs
      let d := dx*dx+dy*dy
      if r < dy || r*r < d || ((wide || kind.veil != 0) && !g.sees b o.kind o.at_) then search l side teams b k able liked far_ blind wide n (i+1) best value else
      let far := FlatGround.root d
      if far < blind+kind.radius then search l side teams b k able liked far_ blind wide n (i+1) best value else
      let v := (if liked.getD o.kind false then 0 else aside) + match k.aim with | .near => far | .weak => o.health*100000+far | .strong => (10^9-o.health)*100000+far
      if best.isNone || v < value then search l side teams b k able liked far_ blind wide n (i+1) (some o) v
      else search l side teams b k able liked far_ blind wide n (i+1) best value
/-- The best target of a body, or `none`. A preferred tag comes first. Then the aim decides, and the distance breaks a tie. -/
def look (w : World) (b : Body) (within_ : Option Nat := none) : Option Body :=
  let k := g.kind b.kind
  let reach := within_.getD k.sight
  let blind := if k.attacks.any (·.least = 0) then 0 else k.attacks.foldl (fun n a => min n a.least) 1000000000
  g.search w.bodies (w.teams.getD b.side b.side) w.teams b k (g.able.getD b.kind #[]) (g.liked.getD b.kind #[]) (reach+k.radius) (blind+k.radius) (k.sight < reach) w.bodies.size 0 none 0

/-- The first attack of `b` that hits a body of kind `o`. -/
def weapon? (b : Body) (kind : Nat) : Option (Nat × Weapon) := Id.run do
  let l := g.weapons.getD b.kind #[]
  for i in [0:l.size] do
    if let some x := l[i]? then if 0 < x.pass.getD kind 0 then return some (i,x)
  return none
/-- The target stands in the range of the attack. -/
def near (b o : Body) (a : Weapon) : Bool :=
  let r := (g.kind b.kind).radius+(g.kind o.kind).radius
  b.at_.within o.at_ (a.range+b.boost.range+r) && (a.least = 0 || !b.at_.within o.at_ (a.least+r-1))

/-- Damage of an attack around a place. `to` takes all of it, and the other bodies of the splash take a part. -/
private def burst (w : World) (hits : Array Hit) (a : Weapon) (by_ : Source) (damage : Nat) (to : Option Nat) (at_ : Spot) : Array Hit := Id.run do
  let hit (o : Body) (n : Nat) : Hit := {to := o.id,damage := n,pass := a.pass.getD o.kind 0,by_,gives := a.moods,drains := a.drains}
  let mut hits := hits
  if a.splash = 0 then
    if let some o := to.bind w.body? then hits := hits.push (hit o damage)
    return hits
  for o in w.bodies do
    if w.foes o.side by_.side && 0 < o.health && 0 < a.pass.getD o.kind 0 && (to = some o.id || g.reaches o at_ a.splash) then
      hits := hits.push (hit o (if to = some o.id then damage else damage*a.edge/100))
  return hits

/-- The end of the wind of a strike: the shots leave, or the damage arrives at once. -/
private def loose (w : World) (hits : Array Hit) (shots : Array Shot) (dice : Dice) (b : Body) (i : Nat) (a : Weapon) (target : Body) : Array Hit × Array Shot × Dice := Id.run do
  let mut hits := hits
  let mut shots := shots
  let mut dice := dice
  let mut targets := #[target]
  if 1 < a.count then
    let others := (w.bodies.filter fun o => o.id != target.id && w.foes o.side b.side && 0 < o.health && 0 < a.pass.getD o.kind 0 && g.near b o a).qsort fun x y => b.at_.far x.at_ < b.at_.far y.at_ || (b.at_.far x.at_ = b.at_.far y.at_ && x.id < y.id)
    targets := targets ++ others.extract 0 (a.count-1)
  let damage := b.deals a.damage
  for o in targets do
    if a.luck < 100 then
      let (ok,d) := dice.chance a.luck
      dice := d
      if !ok then continue
    if a.flies = 0 then hits := g.burst w hits a b.source damage (some o.id) o.at_
    else shots := shots.push {lands := w.time+max 1 (b.at_.far o.at_/a.flies),by_ := b.source,attack := i,damage,to := o.id,at_ := o.at_}
  return (hits,shots,dice)

/-- The place to which an order leads now. `none` stays. `leg` is the next corner of a lane. -/
@[inline] private def goal (w : World) (b : Body) (leg : Nat) : Option Spot := match b.order with
  | .hold => none
  | .go to | .push to => if b.at_.within to 10 then none else some to
  | .lane l back => (g.ground.way l back)[leg]?
  | .hunt id => (w.body? id).map (·.at_)
  | .follow id gap => match w.body? id with
    | some t => if b.at_.within t.at_ gap then none else some t.at_
    | none => none
/-- The body with the order after a change and with the next corner of its lane. An order to a body that is gone becomes `push`. Most bodies stay the same object. -/
@[inline] private def ordered (w : World) (b : Body) : Body := match b.order with
  | .lane l back =>
    let way := g.ground.way l back
    match way[b.leg]? with
    | some p => if b.at_.within p 150 && b.leg+1 < way.size then {b with leg := b.leg+1} else b
    | none => b
  | .hunt id | .follow id _ => if (w.body? id).isSome then b else {b with order := .push b.at_}
  | _ => b

/-- The power that the body wants to use by itself, with its focus. -/
private def wish (w : World) (b : Body) (target : Option Body) : Option (Nat × Option Nat × Spot) := Id.run do
  let k := g.kind b.kind
  for i in [0:k.powers.size] do
    let some p := k.powers[i]? | continue
    if !g.fit w.time b i then continue
    let aimed (t : Body) := some (i,some t.id,t.at_)
    let near (t : Body) := b.at_.within t.at_ (p.range+k.radius+(g.kind t.kind).radius)
    match p.moment with
    | .target => if let some t := target then if near t then return aimed t
    | .hurt n => if b.health*100 < b.full*n then return (match target with | some t => aimed t | none => some (i,none,b.at_))
    | .ally n =>
      let l := w.bodies.filter fun o => !w.foes o.side b.side && o.health*100 < o.full*n && near o && 0 < (g.kind o.kind).speed
      if let some t := l.foldl (fun (best : Option Body) o => if best.all (o.health < ·.health) then some o else best) none then return aimed t
    | .crowd n r => if n ≤ w.bodies.countP (fun o => w.foes o.side b.side && g.reaches o b.at_ r) then return (match target with | some t => aimed t | none => some (i,none,b.at_))
    | .always => return (match target with | some t => aimed t | none => some (i,none,b.at_))
    | _ => continue
  return none

/-- What the bodies of one tick do beside their own change. -/
private structure Deeds where
  hits : Array Hit
  shots : Array Shot
  dice : Dice
  maps : Array (Option (Array Nat))
  casts : Array (Nat × Nat × Option Nat × Spot) := #[]

/-- The shots or the damage of a strike, and the powers that come with it. -/
private def fires (w : World) (d : Deeds) (b : Body) (i : Nat) (a : Weapon) (o : Body) : Deeds := Id.run do
  let k := g.kind b.kind
  let (hits,shots,dice) := g.loose w d.hits d.shots d.dice b i a o
  let mut casts := d.casts
  for p in [0:k.powers.size] do
    if let some x := k.powers[p]? then if let .strike n := x.moment then
      if b.strikes%(max 1 n) = 0 && g.fit w.time b p then casts := casts.push (b.id,p,some o.id,o.at_)
  return {d with hits,shots,dice,casts}

/-- One step toward a place. -/
private def step (turn : Bool) (d : Deeds) (b : Body) (k : Kind) (p : Spot) : Body × Deeds :=
  let step := k.speed*b.boost.speed/100*mood b (·.speed)/100
  if !g.rocky || g.flies.getD b.kind false then ({b with at_ := g.ground.clamp (b.at_.toward p step)},d) else
  let go (b : Body) (d : Deeds) : Body × Deeds :=
    let next := b.at_.toward (b.via.getD p) step
    if g.open_ next then ({b with at_ := next},d) else
    -- Slide along the rock.
    let x : Spot := (next.1,b.at_.2)
    if g.open_ x then ({b with at_ := x},d) else
    let y : Spot := (b.at_.1,next.2)
    if g.open_ y then ({b with at_ := y},d) else if g.open_ b.at_ then (b,d) else ({b with at_ := next},d)
  if turn || b.via.isNone || b.via.any (b.at_.within · step) then
    let (hits,shots,dice,maps,casts) := (d.hits,d.shots,d.dice,d.maps,d.casts)
    let (via,maps) := g.steer maps b.at_ p
    go {b with via} {hits,shots,dice,maps,casts}
  else go b d

/-- The target of a body. A target in range stays. The body looks for a new one at each beat, after a loss and in its first tick. -/
@[inline] private def aimed (w : World) (turn : Bool) (b : Body) (k : Kind) : Option Body :=
  if (b.order matches .go _) || k.attacks.isEmpty then none else
  let forced : Option Body := b.bait.bind fun (id,until_) => if w.time < until_ then w.body? id else none
  if forced.isSome then forced else
  let hunted : Option Body := match b.order with | .hunt id => w.body? id | _ => none
  if hunted.isSome then hunted else
  let old : Option Body := match b.target with | none => none | some id => (w.body? id).filter fun o => 0 < o.health && g.sees b o.kind o.at_
  let struck := old.any fun o => (g.weapon? b o.kind).any fun (_,a) => g.near b o a
  if struck then old else if turn || (b.target.isSome && old.isNone) || b.born+1 = w.time then
    g.look w b (if (b.order matches .hold) || k.speed = 0 then some (k.attacks.foldl (fun n a => max n (a.range+b.boost.range)) 0) else none)
  else old

/-- The walk of a body that does not strike. -/
@[inline] private def walks (turn : Bool) (d : Deeds) (b : Body) (k : Kind) (walk : Option Spot) : Body × Deeds :=
  if k.speed = 0 then (b,d) else
  match walk with
  | some p => g.step turn d b k p
  | none => if b.via.isSome then ({b with via := none},d) else (b,d)

/-- A body that is free to act: a power, a strike or a step. A body without a change stays the same object, and that saves most of the time. -/
private def acts (w : World) (turn : Bool) (d : Deeds) (b : Body) (k : Kind) : Body × Deeds :=
  let t := w.time
  -- Two short ways for most bodies: a building that does nothing, and a worker on its way.
  let plain := k.powers.isEmpty && b.swing.isNone && b.target.isNone
  if plain && k.speed = 0 && k.attacks.isEmpty && (b.order matches .push _) then (b,d) else
  let way := if plain && 0 < k.speed && b.busy ≤ t then match b.order with | .go to => some to | _ => none else none
  if let some to := way then
    if b.at_.within to 10 then (if b.via.isSome then ({b with via := none},d) else (b,d)) else g.step turn d b k to
  else
  let b := g.ordered w b
  let target := g.aimed w turn b k
  let lost := b.bait.isSome && !(b.order matches .go _) && !k.attacks.isEmpty && !b.bait.any fun (id,until_) => t < until_ && (w.body? id).isSome
  let b := if lost then {b with bait := none} else b
  let b := match b.target,target with
    | none,none => b
    | some i,some o => if i = o.id then b else {b with target := some o.id}
    | _,_ => {b with target := target.map (·.id)}
  let wish := if k.powers.isEmpty || t < b.busy then none else g.wish w b target
  match wish with
  | some (p,f,at_) => (b,{d with casts := d.casts.push (b.id,p,f,at_)})
  | none =>
    if t < b.busy || b.swing.isSome then (b,d) else
    match target with
    | none => g.walks turn d b k (g.goal w b b.leg)
    | some o => match g.weapon? b o.kind with
      | none => g.walks turn d b k (g.goal w b b.leg)
      | some (i,a) =>
        if g.near b o a then
          if t < b.ready then g.walks turn d b k none else
          let pace := max 1 (b.boost.pace*mood b (·.pace)/100)
          let b := {b with ready := t+max 1 (a.every*100/pace),strikes := b.strikes+1,fuel := min k.tank.most (b.fuel+k.tank.strike)}
          if a.wind = 0 then let d := g.fires w d b i a o; g.walks turn d b k none
          else g.walks turn d {b with swing := some (t+max 1 (a.wind*100/pace),i,o.id)} k none
        else g.walks turn d b k (if b.order matches .hold then none else some o.at_)

/-- One body decides. -/
private def chooses (w : World) (turn : Bool) (d : Deeds) (b : Body) : Body × Deeds :=
  if b.health = 0 then (b,d) else
  if !b.moods.isEmpty && Condition.held b.moods then ({b with swing := none},d) else
  let k := g.kind b.kind
  -- The wind of a strike ends.
  match b.swing with
  | none => g.acts w turn d b k
  | some (at_,i,to) =>
    if w.time < at_ then g.acts w turn d b k else
    let b := {b with swing := none}
    match (g.weapons.getD b.kind #[])[i]?,w.body? to with
    | some a,some o => let d := g.fires w d b i a o; g.acts w turn d b k
    | _,_ => g.acts w turn d b k

/-- The choices of the bodies from the number `i` on. -/
private def choices (w : World) (turn : Bool) : Nat → Nat → Array Body → Deeds → Array Body × Deeds
  | 0,_,out,d => (out,d)
  | n+1,i,out,d => match w.bodies[i]? with
    | none => (out,d)
    | some b => let (b,d) := g.chooses w turn d b; choices w turn n (i+1) (out.push b) d

/-- Each body decides from the same world: a target, a power, a strike or a step. The new places take effect together. -/
private def think (w : World) : World :=
  let turn := w.time%(max 1 g.rules.beat) = 0
  let (hits,shots,maps) := (w.hits,w.shots,w.maps)
  let w := {w with hits := #[],shots := #[],maps := #[]}
  let (bodies,d) := g.choices w turn w.bodies.size 0 (.emptyWithCapacity w.bodies.size) {hits,shots,dice := w.dice,maps}
  let w := {w with bodies,hits := d.hits,shots := d.shots,dice := d.dice,maps := d.maps}
  d.casts.foldl (fun w (id,p,f,at_) => g.spend w id p f at_) w

/-- Shots that arrive in this tick. -/
private def land (w : World) : World := Id.run do
  if w.shots.isEmpty then return w
  let mut hits := w.hits
  let mut rest := #[]
  for s in w.shots do
    if w.time < s.lands then rest := rest.push s
    else if let some a := (g.weapons.getD s.by_.kind #[])[s.attack]? then
      let target := w.body? s.to
      hits := if a.homes then g.burst w hits a s.by_ s.damage (some s.to) (target.elim s.at_ (·.at_))
        else g.burst w hits a s.by_ s.damage none s.at_
  return {w with shots := rest,hits}

/-- All damage of the tick arrives. Then the bodies without health fall, and their last powers work. -/
private def settle (w : World) : World := Id.run do
  if w.hits.isEmpty && !w.bodies.any (·.health = 0) then return w
  let n := g.size
  let mut bodies := w.bodies
  let mut dealt := w.dealt
  let mut healed := w.healed
  let mut first := w.first
  let mut killers : List (Nat × Source) := w.doomed
  for h in w.hits do
    let some i := w.find? h.to | continue
    let some b := bodies[i]? | continue
    if b.health = 0 then continue
    let amount := g.arrives b h.damage h.pass
    let block := min b.shield amount
    let hurt := min b.health (amount-block)
    let tank := (g.kind b.kind).tank
    let moods := if h.gives.isEmpty || h.pass = 0 then b.moods else h.gives.foldl (Condition.add · · h.by_) b.moods
    bodies := bodies.set! i {b with health := b.health-hurt,shield := b.shield-block,moods,hurtAt := if amount = 0 then b.hurtAt else w.time,fuel := min tank.most (b.fuel+tank.hurt)}
    if 0 < amount then
      dealt := dealt.modify ((h.by_.side*n+h.by_.kind)*n+b.kind) (·+hurt+block)
      if (first.getD h.by_.side none).isNone then first := first.setIfInBounds h.by_.side (some w.time)
      if hurt = b.health then killers := (b.id,h.by_) :: killers
      if 0 < h.drains then
        if let some j := w.find? h.by_.id then if let some s := bodies[j]? then if 0 < s.health then
          let gain := min (hurt*h.drains/100) (s.full-s.health)
          bodies := bodies.set! j {s with health := s.health+gain}
          healed := healed.modify (h.by_.side*n+h.by_.kind) (·+gain)
  let w := {w with bodies,dealt,healed,first,hits := #[]}
  if !w.bodies.any (·.health = 0) then return w
  let dead := w.bodies.filter (·.health = 0)
  let mut w := w
  for b in dead do
    let k := g.kind b.kind
    for p in [0:k.powers.size] do
      if let some x := k.powers[p]? then if x.moment matches .death then w := x.acts.foldl (fun w a => g.act w b none b.at_ a) w
  let falls := dead.foldl (fun l b => l.push {time := w.time,who := b.source,at_ := b.at_,by_ := killers.lookup b.id}) w.falls
  -- An act of a falling body can give health to another one that has fallen in this tick. That body stays dead.
  return {w with bodies := w.bodies.filter fun b => !dead.any (·.id = b.id),falls}

/-- Bodies of one layer that overlap move apart, each one by half, and a little to the side. A body that cannot move leaves the whole way to the other one. -/
private def part (w : World) : World := Id.run do
  let l := w.bodies
  let body (i : Nat) : Body := l[i]!
  let kind (i : Nat) : Kind := g.kind (body i).kind
  let shift := FlatGround.jostle l.size (fun i => (body i).at_) (fun i => (kind i).radius) (fun i => let k := kind i; k.firm || k.speed = 0)
    (fun i j => (kind i).layer == (kind j).layer) (fun i j => ((body i).id+(body j).id)%2 = 0) (fun i => (kind i).ghost)
  if shift.isEmpty then return w
  let mut out := #[]
  for i in [0:l.size] do
    let some b := l[i]? | continue
    let (x,y) := shift.getD i (0,0)
    if x = 0 && y = 0 then out := out.push b
    else
      let p := g.ground.clamp (b.at_.1+x,b.at_.2+y)
      out := out.push (if g.flies.getD b.kind false || g.open_ p then {b with at_ := p} else b)
  return {w with bodies := out}

/-- Play one tick. -/
def tick (w : World) : World :=
  let w := {w with time := w.time+1}
  g.part (g.settle (g.land (g.think (g.wear w))))
/-- Play `n` ticks. -/
def run : Nat → World → World
  | 0,w => w
  | n+1,w => run n (g.tick w)

/-- The number of ticks in a picture does not matter. -/
theorem run_append (m n : Nat) (w : World) : g.run (m+n) w = g.run n (g.run m w) := by
  induction m generalizing w with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

/-- Damage that does not pass takes nothing, and each other hit takes at least one point. So no armor makes a battle endless. -/
theorem arrives_pos (b : Body) {damage pass : Nat} : 0 < g.arrives b damage pass ↔ 0 < damage ∧ 0 < pass := by
  unfold arrives; split <;> simp_all <;> omega

/-! ## Commands -/

/-- A command to a body. `cast` uses a power at a body or at a place. -/
inductive Command where
  | order (id : Nat) (order : Order)
  | cast (id power : Nat) (focus : Option Nat) (at_ : Spot)
  deriving Repr, DecidableEq, Inhabited

/-- Follow a command of a side. A command to a foreign body, a power that is not ready and a focus out of range do nothing, and the answer is `false`. -/
def obey (w : World) (side : Nat) : Command → World × Bool
  | .order id o => match w.body? id with
    | some b => if b.side = side then (if b.order = o then w else w.modify id fun b => {b with order := o,via := none,leg := match o with | .lane l back => g.ground.leg l back b.at_ | _ => 0},true) else (w,false)
    | none => (w,false)
  | .cast id p focus at_ => match w.body? id with
    | some b =>
      let at_ := (focus.bind w.body?).elim at_ (·.at_)
      let extra := (focus.bind w.body?).elim 0 fun t => (g.kind t.kind).radius
      let known := focus.all fun f => (w.body? f).any fun t => !w.foes t.side side || w.bodies.any fun e => !w.foes e.side side && g.sees e t.kind t.at_
      if b.side = side && known && g.fit w.time b p && ((g.kind b.kind).powers[p]?).any (fun x => b.at_.within at_ (x.range+(g.kind b.kind).radius+extra)) then (g.spend w id p focus at_,true) else (w,false)
    | none => (w,false)

end Gamelib.Warfront.War
