import Gamelib.World.Rules.FightWay
import Gamelib.World.Rules.FightDanger

/-! Computer fighters and turrets that give the same orders as a person. They work on any land with any weapons, because a fighter gets a list of tricks: an order with the distances at which it
makes sense.

A fighter knows what its body can know. With the stat `sight` it uses the ties `notice` and the facts `seen:ID`, so it goes to the place where it last saw somebody. Without that stat it
knows everybody in a free line up to `view` meters. Harm on its way is the table `World.threats`: it sees only what no wall hides, and answers
after its time of reaction. All errors are numbers of its `Pilot`.

Limits: a fighter plans its steps but not several attacks ahead, apart from the rows of its tricks. It does not know the harm of its tricks, so the weights must tell it. -/

namespace Gamelib.World.Rules.Fight
open Blockout (Vec)

/-- One thing that a fighter can do to an enemy. The distances are from body to body, in meters. -/
structure Trick where
  verb : String
  what : String := ""
  near : Float := 0
  far : Float
  /-- Seconds until it is used again, and seconds for which the order stays, for example for a draw or for a weapon that goes on. -/
  every : Float := 0.5
  hold : Float := 0
  weight : Nat := 1
  /-- Orders that follow one after the other when this one has landed. -/
  row : List String := []
  /-- Only against somebody who cannot act, or only against a body in the air. -/
  open_ : Bool := false
  air : Bool := false
  /-- The speed and the fall of a shot, to lead the target. -/
  speed : Float := 0
  drop : Float := 0
  /-- It needs no free line. -/
  blind : Bool := false
  deriving Repr, BEq, Inhabited

/-- A way to fight. The fighter stays between `least` and `most` meters from body to body and goes around the enemy with the part `circle` of its speed. The plan is open while its health is
between the two parts of `health`. `verbs` lists the allowed tricks, and an empty list allows all of them. -/
structure Plan where
  name : String
  least : Float := 0
  most : Float := 1
  circle : Float := 0
  weight : Nat := 1
  health : Float × Float := (0,1)
  verbs : List String := []
  deriving Repr, BEq, Inhabited

/-- The skill and the character of a fighter. Times are seconds, chances lie between 0 and 1, and `aim` is an error in degrees. -/
structure Pilot where
  name : String := "fighter"
  tricks : List Trick
  plans : List Plan := [{name := "rush"}]
  /-- The time of reaction, between two decisions, and between two choices of a plan. -/
  delay : Float := 0.25
  every : Float := 0.1
  change : Float := 4
  aim : Float := 3
  /-- The chance to miss a good moment, and the chance to go on after a hit. -/
  slip : Float := 0.2
  rows : Float := 0.7
  /-- The chances of the three defences against an attack that it has noticed. They are tried in this order. -/
  parry : Float := 0
  dodge : Float := 0.3
  guard : Float := 0.3
  /-- Without an enemy it goes from place to place. With none it stays where it was. It gives up `leash` meters from there, and looks for somebody up to `forget` seconds. -/
  patrol : List Vec := []
  leash : Float := 1e9
  /-- The part of its speed without an enemy. -/
  stroll : Float := 0.6
  /-- It goes to friends on the floor who are at most so far away and gives the order `help`. -/
  helps : Float := 0
  /-- Meters for each point of the tie `hate`: so much nearer somebody seems to be. -/
  spite : Float := 0.1
  /-- Stats of the enemies that it likes to attack, with the meters by which each of them seems nearer. A great number takes them before all others. -/
  likes : List (String × Float) := []
  /-- Above zero, it begins no attack at somebody who looks away from it by more than so many degrees. So nobody is hit by what is not in the picture. -/
  fair : Float := 0
  /-- It weaves through all harm that it sees, and does not only answer the harm that will meet it. -/
  weaves : Option Evasion := none
  /-- The last strike: a stat of some enemies and the harm of one own hit. From three such hits on it waits until one hit is enough. -/
  lasts : Option (String × Float) := none
  forget : Float := 6
  view : Float := 60
  /-- Below this part of its health it runs away. -/
  fear : Float := 0
  /-- At most so many friends attack one enemy at the same time. The others keep `ring` meters. -/
  together : Nat := 100
  ring : Float := 3
  /-- Before it goes to an enemy it waits up to so many seconds, until the friends behind it are at most so many meters away. It looks for friends up to four times as far. A wound ends the wait. -/
  gathers : Option (Float × Float) := none
  /-- The chance to go another way to a far place, which leaves out the middle of the shortest way. -/
  around : Float := 0
  /-- Friends keep this distance from each other. -/
  apart : Float := 0.8
  /-- The size of a step of the search for a way, and the places that one search looks at. -/
  cell : Float := 1
  search : Nat := 800
  deriving Repr, BEq, Inhabited

/-- Harm that a fighter has seen: its sender and its kind, the first and the last look, and the time of the answer. -/
structure Known where
  source : Option Id
  kind : String
  first : Float
  last : Float
  answer : Float := -1e9
  deriving Repr, Inhabited

/-- The mind of one fighter. -/
structure Brain where
  who : Id
  home : Vec
  /-- The ship under its feet at the start, and the home in the axes of this ship. -/
  berth : Option (Id × Vec) := none
  settled : Bool := false
  plan : Nat := 0
  until_ : Float := 0
  prey : Option Id := none
  /-- It attacks up to this time, for the count of `together`. -/
  attacks : Float := 0
  cools : List (Nat × Float) := []
  /-- What it has noticed, with the time at which it can answer: a place from which harm comes, and whether it flies. -/
  cues : List (Float × Vec × Bool) := []
  /-- The harm on its way that it has seen. -/
  known : Array Known := #[]
  /-- Orders that go on up to a time. -/
  holds : List (Float × Order) := []
  /-- The rest of a row of attacks, and its last moment. -/
  row : List String := []
  rowEnd : Float := 0
  /-- The trick that it used last, for its row. -/
  last : Nat := 0
  go : Vec := {}
  leap : Bool := false
  /-- A way in the axes of the thing that it stands on. -/
  way : Array Vec := #[]
  on : Option Id := none
  wayEnd : Float := 0
  /-- After a search without a result it waits up to this time. -/
  rests : Float := 0
  /-- The straight way to `goal` counts as free up to this time. -/
  clear : Float := 0
  goal : Vec := {}
  /-- The place that it leaves out on its way to a goal. -/
  shun : Option (Vec × Option (Vec × Float)) := none
  /-- The time at which it met its prey, and its health at this time. -/
  met : Option (Float × Float) := none
  stop : Nat := 0
  turn : Float := 1
  deriving Repr, Inhabited

private def share (t : Thing) : Float := match t.meter? "health" with | some m => m.value/max 1e-6 m.most | none => 1

/-- Where the fighter believes an enemy to be, and the age of this knowledge. It goes on after its prey even when the notice fades. -/
private def believed (w : World) (p : Pilot) (b : Brain) (i : Id) (t : Thing) (j : Id) (u : Thing) : Option (Vec × Float) :=
  if 0 < t.base "sight" then
    if t.tie j "notice" < 0.25 && b.prey != some j then none else (sighted? t j).map fun (time,q) => let age := w.time - time; if age < 0.35 then (u.at_,0) else (q,age)
  else if w.sees i j p.view then some (u.at_,0) else none

/-- The direction to a place: straight if the way is free, and around the walls otherwise. -/
private def toward (w : World) (p : Pilot) (b : Brain) (t : Thing) (to : Vec) : Brain := Id.run do
  let d := to - t.at_
  let way := (level (over w t) d).unitOr {}
  -- A rider steers, and a body without legs or in the air has no steps to plan.
  if t.on.isSome || t.legs ≤ 0 || !w.wells.isEmpty then return {b with go := way,leap := false}
  -- In a long fall it steers straight to the place.
  if t.support.isNone && t.velocity.dot (over w t) < -6 then return {b with go := way,leap := false}
  if t.support.isNone && b.leap then return b
  let l := legs w b.who
  let foot := t.foot
  if w.time < b.clear && (b.goal - to).length < 1 then return {b with go := way,leap := false}
  -- Somebody in the air comes down again, so look for the ground below.
  let goal := ((({l with drop := 20,jump := 0} : Legs).ground? w to.x to.y (to.z - l.low)).map (·.1)).getD {to with z := to.z - l.low}
  let shun := match b.shun with | some (g,some x) => if (g - goal).length < 3 then some x else none | _ => none
  let blocked : Bool := match shun with
    | some (c,far) => let e := goal - foot; (foot + e.scale (max 0 (min 1 ((c - foot).dot e/max 1e-6 (e.dot e)))) - c).flat.length < far
    | none => false
  if !blocked && l.straight w foot goal p.cell then return {b with go := way,leap := false,way := #[],goal := to,clear := w.time + 0.3}
  let on := t.support.map fun s => root w.things s.on
  let frame : Blockout.Frame := ((on.bind w.thing?).map (·.frame)).getD {}
  let mut b := b
  if b.rests ≤ w.time && (b.way.isEmpty || b.wayEnd ≤ w.time || on != b.on || 1.5 < (b.goal - goal).length) then
    let avoid (x : Option (Vec × Float)) (q : Vec) : Bool := match x with | some (c,far) => (q - c).length < far | none => false
    let mut (way,found) := l.way w foot goal p.cell p.search (avoid shun)
    if 0 < p.around && found && 10 < (goal - foot).length && b.shun.all fun (g,_) => 3 ≤ (g - goal).length then
      let (yes,_) := chance p.around (w.dice s!"around {b.who}")
      let middle := way.getD (way.size/2) goal
      let x := (middle,max 2 (0.15*(goal - foot).length))
      if yes then
        let (other,free) := l.way w foot goal p.cell (2*p.search) (avoid (some x))
        if free then way := other
        b := {b with shun := some (goal,if free then some x else none)}
      else b := {b with shun := some (goal,none)}
    b := {b with way := way.map frame.toLocal,on,wayEnd := w.time + 2,goal,rests := if found then 0 else w.time + 1.5}
  -- Leave out the places that are behind.
  let near (q : Vec) : Bool := let e := frame.toWorld q - foot; e.flat.length ≤ 0.35*p.cell && e.z ≤ l.step
  if let some k := (b.way.extract 0 3).findIdx? near then b := {b with way := b.way.extract (k+1) b.way.size}
  let some q := b.way[0]? | return {b with go := {},leap := false}
  let e := frame.toWorld q - foot
  return {b with go := e.flat.unitOr {},leap := l.step < e.z && e.flat.length < 1.5*p.cell}

/-- The direction nearest to `e` in which the next meter has ground. -/
private def footing (w : World) (t : Thing) (i : Id) (e : Vec) : Vec :=
  if e.length < 0.01 || t.on.isSome || t.legs ≤ 0 || t.support.isNone || !w.wells.isEmpty then e else
  let l := legs w i 1.2
  let foot := t.foot
  (([0,40,-40,80,-80,130,-130] : List Float).findSome? fun a =>
    let v := Blockout.Frame.spin Vec.up a e.unit
    if (l.step? w foot (foot.x + v.x) (foot.y + v.y)).isSome then some (v.scale e.length) else none).getD {}

/-- Keep away from the nearest friend. -/
private def spaced (w : World) (p : Pilot) (i : Id) (t : Thing) (e : Vec) : Vec := Id.run do
  if p.apart ≤ 0 || t.side == "" then return e
  let mut best : Option Vec := none
  for h : j in [0:w.things.size] do
    let u := w.things[j]
    if j == i || u.gone || u.side != t.side || u.legs ≤ 0 then continue
    let d := level (over w t) (t.at_ - u.at_)
    if d.length < p.apart + t.reach + u.reach && best.all (d.length < ·.length) then best := some d
  match best with
  | some d => (e + (d.unitOr (Vec.heading (i.real*77))).scale (if e.length < 0.1 then 0.4 else 0.6)).unitOr e
  | none => e

/-- New plans come from time to time, or when the present one is not open any more. -/
private def choosePlan (w : World) (p : Pilot) (t : Thing) (b : Brain) (d : Lab.Dice) : Brain × Lab.Dice := Id.run do
  let h := share t
  let fits (x : Plan) : Bool := x.health.1 ≤ h && h ≤ x.health.2
  if w.time < b.until_ && (p.plans[b.plan]?).any fits then return (b,d)
  let l := p.plans.zipIdx.filter fun (x,_) => fits x
  let sum := (l.map (·.1.weight)).sum
  if sum == 0 then return (b,d)
  let (n,d) := d.roll sum
  let (_,k) := l.foldl (init := (n,(none : Option Nat))) fun (n,k) (x,i) => if k.isSome then (n,k) else if n < x.weight then (0,some i) else (n-x.weight,none)
  let (left,d) := d.chance 50
  return ({b with plan := k.getD 0,until_ := w.time + p.change,turn := if left then 1 else -1},d)

/-- The aim of a trick with the error of the fighter. -/
private def pointed (w : World) (p : Pilot) (i : Id) (t u : Thing) (at_ : Vec) (k : Trick) (d : Lab.Dice) : Vec × Lab.Dice :=
  let ground : Vec := (t.support.map (·.velocity)).getD {}
  astray (lead t.at_ at_ (u.velocity - ground) k.speed k.drop (over w t)) (p.aim + w.stat i "spread") d (over w t)

/-- Use a trick, if one fits. -/
private def attack (w : World) (p : Pilot) (i : Id) (t : Thing) (b : Brain) (j : Id) (u : Thing) (gap : Float) (clear : Bool) (d : Lab.Dice) : Array Change × Brain × Lab.Dice := Id.run do
  let plan := p.plans.getD b.plan default
  let helpless := w.stat j "act" 1 ≤ 0
  let can := p.tricks.zipIdx.filter fun (k,n) => k.near ≤ gap && gap ≤ k.far && (clear || k.blind) && (plan.verbs.isEmpty || plan.verbs.contains k.verb) && (!k.open_ || helpless) &&
    (!k.air || u.support.isNone) && !b.cools.any (·.1 == n)
  let sum := (can.map (·.1.weight)).sum
  if sum == 0 then return (#[],b,d)
  let (miss,d) := chance p.slip d
  if miss then return (#[],b,d)
  let (n,d) := d.roll sum
  let (_,x) := can.foldl (init := (n,(none : Option (Trick × Nat)))) fun (n,x) (k,i) => if x.isSome then (n,x) else if n < k.weight then (0,some (k,i)) else (n-k.weight,none)
  let some (k,n) := x | return (#[],b,d)
  let (aim,d) := pointed w p i t u u.at_ k d
  let o : Order := {who := i,verb := k.verb,what := k.what,aim,target := some j}
  return (#[.order o],{b with cools := (n,w.time + k.every) :: b.cools,holds := if 0 < k.hold then (w.time + k.hold,o) :: b.holds else b.holds,last := n,row := [],attacks := w.time + 1},d)

/-- Answer a danger that the fighter has noticed. -/
private def defend (w : World) (p : Pilot) (i : Id) (t : Thing) (b : Brain) (from_ : Vec) (flies : Bool) (d : Lab.Dice) : Array Change × Brain × Lab.Dice := Id.run do
  let way := (level (over w t) (from_ - t.at_)).unitOr t.frame.ex
  let (yes,d) := chance p.parry d
  if yes then return (#[.order {who := i,verb := "parry",aim := way}],b,d)
  let (yes,d) := chance p.dodge d
  if yes then
    -- Step out of the line of a shot, and away from a blow.
    let side := ((over w t).cross way).scale b.turn
    return (#[.order {who := i,verb := "dodge",aim := footing w t i (if flies then side else (side - way).unitOr side)}],b,d)
  let (yes,d) := chance p.guard d
  if yes then return (#[],{b with holds := (w.time + 0.5,{who := i,verb := "guard",aim := way}) :: b.holds},d)
  return (#[],b,d)

/-- Look at the harm on its way. What will meet the body soon gets an answer after the time of reaction, at best shortly before it lands. The second result lists what it knows well enough to walk
around it. -/
private def watch (w : World) (p : Pilot) (i : Id) (t : Thing) (b : Brain) : Brain × Array Threat := Id.run do
  let mut known := b.known.filter (w.time < ·.last + 0.3)
  let mut cues := b.cues
  let mut l := #[]
  for x in w.threats do
    if !x.against w i t then continue
    let (gap,time) := approach w t t.velocity 1.5 x
    let meets := gap < 0.3
    let near := match p.weaves with
      | some e => (x.at_ - t.at_).length < x.radius + t.reach + e.margin + (x.velocity.length + 8)*e.ahead
      | none => false
    if !(meets || near) || !x.seen w i t then continue
    let k := known.findIdx? fun k => k.source == x.source && k.kind == x.kind
    let old := (k.bind (known[·]?)).getD {source := x.source,kind := x.kind,first := w.time,last := w.time}
    let mut new := {old with last := w.time}
    let flown := x.flown? w
    -- One answer for each blow, and for a row of shots one from time to time.
    if meets && (if flown.isSome then old.answer + 0.4 ≤ w.time else old.answer < 0) then
      new := {new with answer := w.time}
      let from_ := if flown.isSome then x.at_ else ((x.source.bind w.thing?).map (·.at_)).getD x.at_
      cues := cues ++ [(w.time + max p.delay (time - 0.15),from_,flown.isSome)]
    known := match k with | some k => known.set! k new | none => known.push new
    if near && (match flown with | some s => p.delay ≤ s | none => p.delay ≤ w.time - new.first) then l := l.push x
  return ({b with known,cues},l)

/-- The place that somebody has ordered, from the fact `post`. -/
def posted? (t : Thing) : Option Vec := (t.fact? "post").bind place?

/-- A friend on the floor within reach of the good will of the pilot. -/
private def fallen (w : World) (p : Pilot) (i : Id) (t : Thing) : Option (Id × Thing) := if p.helps ≤ 0 || t.side == "" then none else
  (w.things.zipIdx.find? fun (u,j) => j != i && !u.gone && u.side == t.side && 0 < u.base "downs" && (u.at_ - t.at_).length ≤ p.helps && 0 < w.stat j "downed").map fun (u,j) => (j,u)

/-- Whether the fighter still waits for friends who are on their way. -/
private def alone (w : World) (p : Pilot) (i : Id) (t : Thing) (b : Brain) (enemy : Vec) : Bool := match p.gathers,b.met with
  | some (time,far),some (at_,health) => w.time < at_ + time && health - 0.01 ≤ share t && w.things.zipIdx.any fun (u,k) =>
    k != i && !u.gone && u.side == t.side && t.side != "" && (u.fact? "mind").isSome && let d := (u.at_ - t.at_).length; far < d && d ≤ 4*far && (t.at_ - enemy).length < (u.at_ - enemy).length
  | _,_ => false

/-- What the fighter does when it knows an enemy. -/
private def fight (w : World) (p : Pilot) (crowd : Nat) (i : Id) (t : Thing) (b : Brain) (j : Id) (u : Thing) (at_ : Vec) (age : Float) (d : Lab.Dice) : Array Change × Brain × Lab.Dice := Id.run do
  let way := at_ - t.at_
  let gap := max 0 (way.length - t.reach - u.reach)
  if 0 < age then
    -- Go and look where it was.
    return (#[],if alone w p i t b at_ then {b with go := {},leap := false} else toward w p b t at_,d)
  let plan := p.plans.getD b.plan default
  let clear := w.sees i j
  let waits := p.together ≤ crowd
  -- It goes near enough for the longest trick, whatever the plan says.
  let far := p.tricks.foldl (fun m k => if plan.verbs.isEmpty || plan.verbs.contains k.verb then max m k.far else m) 0
  let (least,most) := if waits then (max plan.least p.ring,max plan.most (p.ring + 1)) else (plan.least,if 0 < far then min plan.most (0.9*far) else plan.most)
  let e := (level (over w t) way).unitOr t.frame.ex
  let b := if share t < p.fear then {b with go := footing w t i (-e),leap := false}
    else if most < gap || !clear then if alone w p i t b at_ then {b with go := {},leap := false} else toward w p b t at_
    else
      let back := if gap < least then -e else {}
      let side := ((over w t).cross e).scale (b.turn*plan.circle)
      {b with go := footing w t i (back + side),leap := false}
  if waits then return (#[],b,d)
  if let some (stat,harm) := p.lasts then if 0 < u.base stat && harm < u.level "health" && u.level "health" ≤ 3*harm then return (#[],b,d)
  if 0 < p.fair && u.frame.ex.dot (-e) < (Angle.radians p.fair).cos then return (#[],b,d)
  return attack w p i t b j u gap clear d

/-- Nobody is known: go on with the patrol or back home. -/
private def wander (w : World) (p : Pilot) (b : Brain) (t : Thing) : Brain :=
  let to := if let some q := posted? t then q else if p.patrol.isEmpty then b.home else p.patrol.getD (b.stop % p.patrol.length) b.home
  if (level (over w t) (to - t.at_)).length < 0.8 then {b with go := {},leap := false,stop := if p.patrol.isEmpty then 0 else b.stop + 1} else
    let b := toward w p b t to
    {b with go := b.go.scale p.stroll}

/-- Computer players for all things whose fact `mind` is the name of a pilot. -/
def fighters (list : List Pilot) : Rule (Array Brain) := .keep "fighters" (fun _ => #[]) fun w brains => Id.run do
  let mut out : Array Change := #[]
  let mut next := #[]
  let mut d := w.dice "fighters"
  let posts := w.things.map fun t => if t.gone then none else posted? t
  -- What somebody on the floor cannot do any more is the same for all.
  let liked (p : Pilot) (u : Thing) : Float := p.likes.foldl (fun s (n,x) => if 0 < u.base n then s + x else s) 0
  let down := w.things.mapIdx fun j u => 0 < u.base "downs" && 0 < w.stat j "downed"
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.facts.isEmpty then continue
    let some p := (t.fact? "mind").bind fun n => list.find? (·.name == n) | continue
    let mut b := (brains.find? (·.who == i)).getD {who := i,home := t.at_}
    if !b.settled && t.support.isSome then
      let on := (t.support.map fun s => root w.things s.on).bind fun j => (w.thing? j).bind fun u => if 0 < u.mass then some (j,u.frame.toLocal t.at_) else none
      b := {b with settled := true,berth := on}
    if let some q := posts.getD i none then b := {b with home := q}
    else if let some (j,q) := b.berth then if let some u := w.thing? j then b := {b with home := u.frame.toWorld q}
    b := {b with cools := b.cools.filter (w.time < ·.2),holds := b.holds.filter (w.time ≤ ·.1)}
    if !able w i || 0 < w.stat i "held" then
      next := next.push {b with holds := [],row := [],go := {}}
      continue
    let think := (w.steps + i) % w.ticks p.every == 0
    let mut harm := #[]
    if think && !w.threats.isEmpty then
      let (s,l) := watch w p i t b
      b := s; harm := l
    let due := b.cues.find? (·.1 ≤ w.time)
    b := {b with cues := b.cues.filter (w.time < ·.1)}
    if let some (_,from_,flies) := due then
      let (c,s,e) := defend w p i t b from_ flies d
      out := out ++ c; b := s; d := e
    -- A row of attacks goes on with its next order until this one has started.
    for e in w.events do
      if e.who != some i then continue
      if e.kind == "landed" && b.row.isEmpty && w.time < b.attacks then
        let (yes,f) := chance p.rows d
        d := f
        if yes then b := {b with row := ((p.tricks[b.last]?).map (·.row)).getD [],rowEnd := w.time + 0.8,last := p.tricks.length}
      else if e.kind == "swing" && !b.row.isEmpty && w.time < b.rowEnd then b := {b with row := b.row.drop 1,rowEnd := w.time + 0.8}
    if b.rowEnd ≤ w.time then b := {b with row := []}
    if think then
      let (s,e) := choosePlan w p t b d
      b := s; d := e
      -- The enemy that it knows best and that is the nearest. The present one is a little nearer for it.
      let mut best : Option (Id × Thing × Vec × Float × Float) := none
      for h' : j in [0:w.things.size] do
        let u := w.things[j]
        if u.gone || u.parts.isEmpty || u.meters.isEmpty || down.getD j false || !w.hostile i j then continue
        -- Without a memory only a nearer one can be better, and a look costs time.
        if t.base "sight" ≤ 0 && best.any (·.2.2.2.2 ≤ (u.at_ - t.at_).length - 1.5 - p.spite*t.tie j "hate" - liked p u) then continue
        let some (q,age) := believed w p b i t j u | continue
        if p.forget < age || p.leash < (q - b.home).length then continue
        let n := (q - t.at_).length + 3*age - (if b.prey == some j then 1.5 else 0) - p.spite*t.tie j "hate" - liked p u
        if best.all (n < ·.2.2.2.2) then best := some (j,u,q,age,n)
      match best with
      | some (j,u,q,age,_) =>
        let crowd := (next ++ brains.filter (i < ·.who)).countP fun o => o.who != i && o.prey == some j && w.time < o.attacks && (w.thing? o.who).any (·.side == t.side)
        let (c,s,e) := fight w p crowd i t {b with prey := some j,met := b.met.or (some (w.time,share t))} j u q age d
        out := out ++ c; b := s; d := e
      | none =>
        b := {b with prey := none,met := none}
        match fallen w p i t with
        | some (j,u) =>
          if (u.at_ - t.at_).length ≤ t.reach + u.reach + 0.5 then b := {b with go := {},leap := false,holds := [(w.time + p.every + w.tick,{who := i,verb := "help",target := some j})]}
          else b := toward w p b t u.at_
        | none => b := wander w p b t
      -- A rider of a plane jumps out where the plane comes nearest to its goal.
      if let some v := (t.on.map (·.1)).bind w.thing? then if 0 < v.base "drops" then if let some q := (posted? t).or (p.patrol[b.stop % max 1 p.patrol.length]?) then
        if (q - t.at_).flat.dot v.velocity ≤ 0 then out := out.push (.order {who := i,verb := "leave"})
      -- Who helps stays close.
      if !b.holds.any (·.2.verb == "help") then b := {b with go := spaced w p i t b.go}
      if let some e := p.weaves then
        let (go,f) := e.way w t harm (w.stat i "walk"*w.stat i "haste" 1) b.go (fun v => (footing w t i v - v).length < 0.1) d
        d := f
        b := {b with go,leap := b.leap && go == b.go}
    if let some v := b.row.head? then
      let aim := ((b.prey.bind w.thing?).map fun u => (u.at_ - t.at_).unitOr t.frame.ex).getD t.frame.ex
      out := out.push (.order {who := i,verb := v,aim,target := b.prey})
    for (_,o) in b.holds do out := out.push (.order o)
    if 0.01 < b.go.length then out := out.push (.order {who := i,verb := "go",aim := b.go})
    if b.leap then out := out.push (.order {who := i,verb := "jump"})
    next := next.push b
  return (out,next)

/-- The order `command` sends `target`, a thing of the same side, to the place `aim` in the axes of the world. Its computer player goes there and fights on the way, as far as its `leash` from
this place allows. `what` is `release` to take the order back. The one who commands needs the stat `commands`. -/
def commands : Rule Unit := .of "commands" fun w => w.orders.flatMap fun o => match o.target with
  | some j => if o.verb == "command" && 0 < w.stat o.who "commands" && (w.thing? o.who).any (fun t => t.side != "" && (w.thing? j).any (·.side == t.side)) then
      #[.learn j "post" (if o.what == "release" then "" else Fight.placed o.aim)] else #[]
  | none => #[]

/-- The tie `hate` grows with the harm that somebody does, times the stat `threat` (1). It loses the part `fades` in a second. The event `taunt`, or an `inflict` of `taunt`, makes `whom` hate
`who` more than anybody else, by its amount or at least by 10. -/
def hates (fades : Float := 0.05) (every : Float := 0.5) : Rule Unit := .of "hates" fun w => Id.run do
  let mut out := #[]
  for h in w.hits do
    if let some i := h.source then if i != h.target && 0 < h.amount then out := out.push (.tie h.target i "hate" (h.amount*w.stat i "threat" 1))
  for e in w.events do
    if !(e.kind == "taunt" || e.kind == "inflict" && e.what == "taunt") then continue
    let (some i,some j) := (e.who,e.whom) | continue
    let some t := w.thing? j | continue
    let most := t.ties.foldl (fun m (_,a,x) => if a == "hate" then max m x else m) 0
    out := out.push (.tie j i "hate" (most + max 10 e.amount - t.tie i "hate"))
  if w.steps % w.ticks every == 0 then
    for h : j in [0:w.things.size] do
      for (i,a,x) in w.things[j].ties do if a == "hate" && 0.01 < x then out := out.push (.tie j i "hate" (-(x*min 1 (fades*every))))
  return out

/-- A thing with the stat `watch` aims and fires by itself at an enemy within so many meters, by the order `fire` with the weapon in its fact `hand`. The fact `aims` chooses the enemy:
`near`, `far`, `strong`, `weak`, `last` or `first`, which is the one nearest to an area of the kind `goal` or to
the own thing with the stat `core`. The fact `layers`, such as `ground, air`, limits it to enemies with such a fact `layer` (`ground` without it). It turns by `turn` degrees in a second and fires
when it points within `exact` degrees.
`least` is the smallest distance. `speed` and `drop` belong to its shots. With the stat `sight` it uses only what it has noticed. -/
def sentries (speed : Float := 0) (drop : Float := 0) (exact : Float := 5) (least : Float := 0) (aim : Float := 0) : Rule (Array (Id × Id)) := .keep "sentries" (fun _ => #[]) fun w l => Id.run do
  let mut out := #[]
  let mut next := #[]
  let mut d := w.dice "sentries"
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.base "watch" ≤ 0 || !able w i then continue
    let far := w.stat i "watch"
    let goal := ((w.areas.find? (·.kind == "goal")).map (·.at_)).orElse fun _ => (w.things.find? fun c => !c.gone && 0 < c.base "core" && c.side == t.side).map (·.at_)
    let layers := (t.fact? "layers").map (·.splitOn ", ")
    let how := (t.fact? "aims").getD "near"
    let rank (u : Thing) : Float := match how with
      | "far" => -(u.at_ - t.at_).length
      | "strong" => -u.level "health"
      | "weak" => u.level "health"
      | "first" => ((goal.getD t.at_) - u.at_).length
      | "last" => -((goal.getD t.at_) - u.at_).length
      | _ => (u.at_ - t.at_).length
    let can (j : Id) (u : Thing) : Bool :=
      let n := (u.at_ - t.at_).length
      least ≤ n && n ≤ far + u.reach && layers.all (·.contains ((u.fact? "layer").getD "ground")) && !u.meters.isEmpty && w.hostile i j && (t.base "sight" ≤ 0 || 1 ≤ t.tie j "notice") && w.sees i j
    -- It keeps its target as long as it can, except for an order of the rank.
    let old := (l.find? (·.1 == i)).map (·.2)
    let mut best : Option (Id × Float) := none
    for h' : j in [0:w.things.size] do
      let u := w.things[j]
      if u.gone || u.parts.isEmpty || u.meters.isEmpty || far + u.reach < (u.at_ - t.at_).length then continue
      let n := rank u - if old == some j then 0.5 else 0
      if best.all (n < ·.2) && can j u then best := some (j,n)
    let some (j,_) := best | continue
    let some u := w.thing? j | continue
    next := next.push (i,j)
    let ground : Vec := (t.support.map (·.velocity)).getD {}
    let want := lead t.at_ u.at_ (u.velocity - ground) speed drop (over w t)
    let rate := w.stat i "turn"
    let mut points := true
    if 0 < rate && 0.01 < (level (over w t) want).length then
      let up := over w t
      let nose := (level up t.frame.ex).unitOr t.frame.ex
      let e := (level up want).unit
      let angle := Angle.degrees (((nose.cross e).dot up).atan2 (nose.dot e))
      let most := rate*w.tick*w.pace i
      let now := World.heading up nose
      if t.upright then out := out.push (.face i (now + max (-most) (min most angle)))
      points := angle.abs ≤ exact + most
    if points then
      let (e,f) := astray want aim d (over w t)
      d := f
      out := out.push (.order {who := i,verb := "fire",aim := e,target := some j})
  return (out,next)

end Gamelib.World.Rules.Fight
