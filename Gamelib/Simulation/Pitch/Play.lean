import Gamelib.Core.Spawn
import Gamelib.Simulation.Pitch.Mind
import Gamelib.Verification.Balance.Match

/-! Play a match. `Match.step` is one tick, `Match.play` is a whole match, and `Match.Report` tells who won and why. The same rules, teams and dice give the same report.

Limits: bodies are circles, and they collide only with `Rules.contact`. Wind and spin do not exist. At a stop, the player who starts play appears at the ball when the time is over. A shootout uses the chances of the rules and no field. Computer players follow a shape and a short list of options,
so their matches compare versions of a design and do not predict people. -/

namespace Gamelib.Pitch
open Lab

instance : Inhabited Rules := ⟨{field := {long := 1,wide := 1},team := 0,odds := default}⟩

/-- The rules and both teams of a match. -/
structure Match where
  rules : Rules
  one : Team
  two : Team
  deriving Inhabited

namespace Match
variable (g : Match)

def team (first : Bool) : Team := if first then g.one else g.two

/-- The tactic of a side now. -/
def tactic (s : State) (first : Bool) : Tactic :=
  let c := (g.team first).coach
  match c.plan with
  | none => c.tactic
  | some f =>
    let t := g.rules.timer
    let lead : Int := (s.tally first).score-(s.tally !first).score
    f lead (permille (1000*(s.period*t.length+s.clock)/max 1 (t.periods*t.length)))

/-! ## The ball changes its owner -/

/-- Send the ball away from a player or a place. -/
def send (s : State) (k : Option Nat) (ball : Ball) (flight : Flight) : State :=
  let r := g.rules
  let s := match k with | some k => s.change k fun m => {m with shy := 4} | none => s
  let first := match k with | some k => s.men[k]!.first | none => s.last
  let offside := match r.offside && !s.set,k,flight with
    | true,some k,.pass _ =>
      let foes := s.men.foldl (init := #[]) fun (out : Array Man) m => if m.first = first || !m.here then out else out.push {m with at_ := m.at_.seen first}
      let line := offsideAt foes (ball.at_.seen first).x
      (List.range s.men.size).filter fun i => let m := s.men[i]!; i != k && m.first = first && line < (m.at_.seen first).x
    | _,_,_ => []
  {s with ball,holder := none,jolt := false,service := false,flight,kicker := k,from_ := ball.at_,last := first,path := r.course ball 90,born := s.tick,touched := s.tick,offside,set := false,bounced := 0}

/-- The side `first` gets the ball after a stop. -/
def stop (s : State) (why : Stop) (first : Bool) (at_ : Spot) : State := Id.run do
  let r := g.rules
  let x := r.restart why
  let q := at_.seen first
  let long : Int := r.field.long
  let place : Spot := match x.place with
    | .center => {}
    | .here => r.field.clamp q
    | .line => ⟨between (-long) long q.x,if q.y < 0 then -r.field.wide else r.field.wide⟩
    | .corner => ⟨long,if q.y < 0 then -r.field.wide else r.field.wide⟩
    | .own d => ⟨d-long,0⟩
    | .mark d => ⟨long-d,0⟩
  let place := place.seen first
  let mut s := {s with holder := none,flight := .free,kicker := none,path := #[],offside := [],spilled := false,jolt := false,ball := {at_ := place}}
  -- Tired players leave.
  let t := s.tally first
  s := s.count first fun t => {t with stops := t.stops.modify ((Stop.all.idxOf why)) (·+1)}
  if 0 < r.changes then
    for k in [0:s.men.size] do
      let m := s.men[k]!
      let cards := r.tackle.elim false fun t => 0 < t.cards && t.cards ≤ m.cards
      if (s.tally m.first).changes < r.changes && !cards && (m.fresh < r.weary || 0 < m.gone) then
        let bench := if m.first then s.benches.1 else s.benches.2
        let score (b : Man) : Nat := (if b.pro.role = m.pro.role then 2000 else 0)+b.fresh
        let pick := (List.range bench.size).foldl (init := (none : Option (Nat × Nat))) fun best i =>
          let b := bench[i]!
          if b.gone = 0 && m.fresh+200 < b.fresh+(if 0 < m.gone then 1000 else 0) && best.all (·.2 < score b) then some (i,score b) else best
        if let some (i,_) := pick then
          let b := bench[i]!
          s := {s with men := s.men.set! k {b with slot := m.slot,at_ := m.at_,vel := {},aim := m.aim,lame := 0,shy := 0,moods := []}}
          let bench := bench.set! i {m with moods := []}
          s := {s with benches := if m.first then (bench,s.benches.2) else (s.benches.1,bench)}
          s := s.count m.first fun t => {t with changes := t.changes+1}
  let near := (List.range s.men.size).foldl (init := (none : Option (Nat × Nat))) fun b k =>
    let m := s.men[k]!
    if m.first != first || !m.here then b else let d := m.at_.far place; if b.all (d < ·.2) then some (k,d) else b
  let wish := if x.turns then some ((t.stops.foldl (·+·) 0)%max 1 r.team) else x.taker
  let taker := match wish.bind fun n => (List.range s.men.size).find? fun k => let m := s.men[k]!; m.first = first && m.slot = n && m.here with
    | some k => k
    | none => (near.map (·.1)).getD ((s.men.findIdx? (·.first = first)).getD 0)
  return {s with halt := some {why,first,at_ := place,left := x.delay,taker}}

/-- Count points and end the match if a race is won. -/
def points (s : State) (first : Bool) (n : Nat) (scorer helper : Option Nat) (far : Nat) (source : Source) : State := Id.run do
  let r := g.rules
  let power := match s.spark with | some (k,p,t) => if (s.men[k]!).first = first && s.tick ≤ t+40 then some p else none | none => none
  let entry : Score := {tick := s.tick,first,points := n,scorer,helper := if helper = scorer then none else helper,far,source,after := s.tick-s.since,power}
  let mut s := {s.count first (fun t => {t with score := t.score+n}) with scores := s.scores.push entry,spark := none}
  let mut gain := n
  let mut races := s.races
  for h : i in [0:r.races.length] do
    let (a,b) := races[i]!
    let (a,b) := if first then (a+gain,b) else (a,b+gain)
    if (if first then r.races[i].wins a b else r.races[i].wins b a) then
      gain := 1
      if i+1 = r.races.length then
        races := races.set! i (a,b)
        s := {s with winner := some first,over := true}
      else races := races.set! i (0,0)
    else
      races := races.set! i (a,b)
      break
  s := {s with races}
  if s.golden then s := {s with winner := some first,over := true}
  return s

def score (s : State) (first : Bool) (n : Nat) (scorer helper : Option Nat) (far : Nat) (source : Source) : State :=
  let s := g.points s first n scorer helper far source
  if s.over then {s with holder := none,path := #[]} else g.stop s .scored (g.rules.serves s first) {}

/-- A side gets the ball. A new spell starts if the other side had it. -/
def gain (s : State) (k : Nat) (source : Source) : State :=
  let first := (s.men[k]!).first
  if s.owner = some first && !s.spilled then {s with touched := s.tick,jolt := false} else
  let source := if s.jolt then .hit else if s.spilled then .rebound else source
  {s.count first (fun t => {t with turns := t.turns+1}) with owner := some first,since := s.tick,source,plays := 0,helper := none,spilled := false,jolt := false,touched := s.tick}

/-! ## Actions with the ball -/

private def random (s : State) (n : Nat) : Int × State := let (x,s) := s.roll (2*n+1); ((x:Int)-n,s)

/-- A place that a kick reaches. A bad kick misses by more. -/
def missed (s : State) (a b : Spot) (clean : Bool) : Spot × State :=
  let k := g.rules.kick
  let n := a.far b*(if clean then k.fine else k.wild)/1000
  let (x,s) := random s n
  let (y,s) := random s n
  -- A bad kick misses by at least a third of the greatest error.
  let y := if clean || n < 3*y.natAbs then y else if y < 0 then y-n/3 else y+n/3
  (b.add ⟨x/2,y⟩,s)

/-- The player `k` does this with the ball. -/
def act (s : State) (k : Nat) (a : Act) : State := Id.run do
  let r := g.rules
  let me := s.men[k]!
  let first := me.first
  let here := me.at_.seen first
  let foes := s.men.foldl (init := #[]) fun (out : Array Man) m => if m.first = first || !m.here then out else out.push {m with at_ := m.at_.seen first}
  let press := r.pressAt foes here
  let z : Int := if r.strike then s.ball.z else if s.set then min 1000 me.pro.tall else 0
  let set := s.set
  let pass : Case := {who := me.pro,press,energy := me.fresh,set,skill := me.skill}
  match a with
  | .wait =>
    if r.strike then
      -- The touch only slows the ball.
      let (x,s) := random s 200
      let (y,s) := random s 200
      return g.send s (some k) {s.ball with vel := (s.ball.vel.scale 300).add ⟨x,y⟩,up := 300} .free
    else return s.change k fun m => {m with aim := m.at_,fast := false}
  | .carry to =>
    if r.strike then return g.send s (some k) {s.ball with vel := r.rollTo me.at_ to me.pro.pace,up := 0} .free
    else return s.change k fun m => {m with aim := to,fast := true}
  | .clear =>
    let (y,s) := random s r.field.wide
    let to : Spot := ⟨here.x+r.kick.reach,y⟩
    let time := max 10 (here.far to*1000/(max 1 r.kick.shot*700))
    let (vel,up) := r.flyTo me.at_ z (to.seen first) 0 time
    return g.send s (some k) {at_ := me.at_,z,vel,up} .free
  | .pass to air =>
    let mate := s.men[to]!
    let speed := if air then (r.kick.arc.map (·.1)).getD 1000 else (r.kick.roll.map (·*3/2)).getD 1000
    let time := max ((r.kick.arc.map (·.2)).getD 1) (me.at_.far mate.at_/max 1 speed)
    -- Lead a running team mate.
    let goal := if r.field.net.isSome then mate.aim else r.field.clamp (mate.at_.add ((mate.vel.scale 700).scale (1000*time)))
    let (ok,s) := s.chance (r.odds.pass {pass with far := me.at_.far goal,air})
    let (goal,s) := g.missed s me.at_ goal ok
    let mark := r.zone first me.at_*(r.zones.1*r.zones.2)+r.zone first goal
    let s := {s.count first (fun t => {t with passes := t.passes.modify mark (·+1)}) with pair := mark}
    let ball : Ball :=
      if air then
        let (vel,up) := r.flyTo me.at_ z goal (if r.field.net.isSome then mate.pro.tall else 1000) time
        {at_ := me.at_,z,vel,up}
      else {at_ := me.at_,vel := r.rollTo me.at_ goal ((r.kick.roll).getD 0)}
    return g.send s (some k) ball (.pass to)
  | .attack aim =>
    let time := r.over here z aim (r.kick.shot*me.kick/1000)
    let far := here.far aim
    let (ok,s) := s.chance (r.odds.shot {pass with far := here.x.natAbs,speed := far/time})
    let (aim,s) := g.missed s here aim ok
    -- A bad ball flies into the net in one of three cases.
    let (low,s) := s.roll 3
    let (vel,up) := r.flyTo me.at_ z (aim.seen first) 0 time
    let up := if !ok && low = 0 then up/2 else up
    let s := s.count first fun t => {t with shots := t.shots+1,onGoal := t.onGoal+(if ok then 1 else 0)}
    return {g.send s (some k) {at_ := me.at_,z,vel,up} (.shot 0 1 far ok 0) with service := set}
  | .shoot n =>
    let goal := (r.field.goals[n]?).getD default
    let center := r.field.target goal
    let far := here.far center
    let keeper := if r.keeper then foes.find? (·.slot = 0) else none
    let (value,p) := r.look me.pro here press me.fresh me.skill me.kick set goal keeper
    let (ok,s) := s.chance p
    let gives := r.value far*goal.worth
    let s := s.count first fun t => {t with shots := t.shots+1,onGoal := t.onGoal+(if ok then 1 else 0),hope := t.hope+value}
    let time := max 1 (far*1000/(max 1 r.kick.shot*max 1 me.kick))
    match goal.frame with
    | .hoop height =>
      let time := max 6 time
      let z := max z (me.pro.tall*8/10)
      let (vel,up) := r.flyTo me.at_ z (center.seen first) height time
      return g.send s (some k) {at_ := me.at_,z,vel,up} (.shot n gives far ok (s.tick+time))
    | .mouth half height =>
      let aim := r.corner here goal (keeper.map (·.at_))
      let (x,s) := random s (half/5)
      let (h,s) := s.roll (height*6/10)
      let (side,s) := s.roll 3
      let (wide,s) := s.roll (max 1 (half+far*r.kick.wild/2000))
      let (aim,h) : Spot × Int := if ok then (⟨aim.x,aim.y+x⟩,h+height/10) else if side = 0 then (aim,height+300+wide/2) else (⟨aim.x,goal.y+(if side = 1 then 1 else -1)*((half+400+wide : Nat) : Int)⟩,h)
      -- The ball must pass the line in the last tick.
      let aim : Spot := ⟨aim.x+300,aim.y⟩
      let (vel,up) := r.flyTo me.at_ z (aim.seen first) h time
      return g.send s (some k) {at_ := me.at_,z,vel,up} (.shot n gives far ok 0)
    | .zone _ => return s

/-- Ask the player with the ball for a decision. -/
def decide_ (s : State) (k : Nat) : State :=
  let first := (s.men[k]!).first
  let c := (g.team first).coach
  let opening := if s.set then s.opening else .any
  let (a,dice) := match c.mind with
    | some f => let (n,d) := s.dice.roll (2^53); (f (.of s k) (.ofSeed n),d)
    | none => g.rules.think (g.tactic s first) c.wits (.of s k) opening s.dice
  g.act {s with dice} k a

/-- The player `k` gets the ball in the field. -/
def take (s : State) (k : Nat) (source : Source) : State :=
  let m := s.men[k]!
  let first := m.first
  if s.last = first && s.offside.contains k then g.stop s .offside (!first) m.at_ else
  let s := match s.flight with
    | .pass _ => if s.last = first && s.kicker != some k then
        {s.count first (fun t => {t with good := t.good.modify s.pair (·+1)}) with helper := s.kicker} else s
    | _ => if s.last = first then s else {s with helper := none}
  let s := gain s k source
  if g.rules.strike then g.decide_ {s with plays := s.plays+1,last := first,ball := {s.ball with at_ := m.at_}} k
  else {s with holder := some k,got := s.tick,plays := s.plays+1,last := first,flight := .free,offside := [],set := false}

/-! ## One tick -/

/-- A free ball that rolls away from a contact. -/
def spill (s : State) (at_ : Spot) (z : Int) (speed : Nat) (vel : Spot := {}) : State :=
  let (x,s) := random s speed
  let (y,s) := random s speed
  {g.send s none {at_,z,vel := vel.add ⟨x,y⟩} .free with kicker := none}

/-- The players try to reach the ball on its way in this tick. The first one on the way tries first. -/
def contact (s : State) (a : Ball) : State × Bool := Id.run do
  let r := g.rules
  let b := s.ball
  let mut s := s
  let mut near : List (Nat × Nat × Nat) := []
  for k in [0:s.men.size] do
    let m := s.men[k]!
    if m.able && m.shy = 0 && min a.z b.z ≤ m.pro.tall then
      let allowed := match r.field.net with
        | none => true
        | some n => 0 ≤ -(b.at_.seen m.first).x && (n.twice || s.kicker != some k || s.last != m.first) && !(s.last = m.first && ((s.flight matches .shot ..) || n.touches ≤ s.plays))
      if allowed then
        let (d,t) := m.at_.off a.at_ b.at_
        if d ≤ m.pro.reach && a.z+(b.z-a.z)*t/1000 ≤ m.pro.tall then near := (t,d,k) :: near
  -- The order of the players must not help a side.
  let (flip,s') := s.roll 2
  s := s'
  if flip = 0 then near := near.reverse
  for (_,d,k) in near.mergeSort fun x y => x.1 < y.1 || (x.1 = y.1 && x.2.1 ≤ y.2.1) do
    let m := s.men[k]!
    let speed := b.vel.size
    let c : Case := {who := m.pro,far := d,energy := m.fresh,speed,air := 0 < b.z,skill := m.skill}
    let shot := s.flight matches .shot ..
    let foe := s.last != m.first
    if shot && !foe then continue
    let keeps := r.keeper && m.slot = 0
    let (p,source) : Nat × Source :=
      if r.field.net.isSome || r.strike then (r.odds.control c,if foe then .cut else .loose)
      else if shot then (if keeps then r.odds.save c else r.odds.block c,if keeps then .save else .cut)
      else match s.flight with
        | .pass _ => if foe then (if keeps then r.odds.save c else r.odds.cut c,.cut) else (r.odds.control c,.loose)
        | _ => (r.odds.control c,.loose)
    let (ok,s') := s.chance p
    s := s'
    if ok then
      if shot && !r.strike && r.field.net.isNone then
        s := s.count m.first fun t => if keeps then {t with saves := t.saves+1} else {t with blocks := t.blocks+1}
        let (loose,s') := s.chance (if keeps then r.spill else 700)
        s := s'
        -- A stopped shot jumps back.
        if loose then return ({g.spill s m.at_ 0 350 (b.vel.scale (-250)) with last := m.first,spilled := true},true)
      else if source == .cut then s := s.count m.first fun t => {t with cuts := t.cuts+1}
      return (g.take s k source,true)
    s := s.change k fun m => {m with shy := 6}
  return (s,false)

/-- Players at the net try to stop a hard ball that crosses the net in this tick. The nearest one tries first. -/
def blocks (s : State) (a : Ball) (net : Net) (x : Block) : State := Id.run do
  let r := g.rules
  let b := s.ball
  if !(s.flight matches .shot ..) || (s.service && !x.serves) || (a.at_.x < 0) = (b.at_.x < 0) then return s
  let t := 1000*a.at_.x.natAbs/max 1 (a.at_.x-b.at_.x).natAbs
  let z := a.z+(b.z-a.z)*t/1000
  let y := a.at_.y+(b.at_.y-a.at_.y)*t/1000
  if z < net.height then return s
  let foe := s.kicker.bind fun k => (s.men[k]?).map (·.pro)
  let near := (List.range s.men.size).filterMap fun k => let m := s.men[k]!; if m.first != s.last && m.shy = 0 && x.reaches m y z then some ((m.at_.y-y).natAbs,k) else none
  let mut s := s
  for (d,k) in near.mergeSort fun p q => p.1 ≤ q.1 do
    let m := s.men[k]!
    let (ok,s') := s.chance (r.odds.block {who := m.pro,foe,far := d,energy := m.fresh,speed := b.vel.size,air := true,skill := m.skill})
    s := s'
    if ok then
      let (soft,s') := s.chance x.soft
      s := gain s' k .block
      s := s.count m.first fun t => {t with blocks := t.blocks+1}
      let own : Int := if m.first then -1 else 1
      let (w,s') := random s (b.vel.size/4)
      let ball : Ball := if soft then {at_ := ⟨own*400,y⟩,z,vel := ⟨own*(b.vel.size/8 : Nat),w/2⟩,up := 700} else {at_ := ⟨-own*300,y⟩,z,vel := ⟨-own*((b.vel.x.natAbs*x.keeps/1000 : Nat) : Int),w⟩,up := -300}
      -- A block that is no touch leaves its player free to play on.
      return {g.send s' (if x.counts then some k else none) ball .free with last := m.first,plays := if x.counts then 1 else 0}
    s := s.change k fun m => {m with shy := 4}
  return s

/-- The ball goes over a line, into a goal or to the ground. The answer says that play has changed. -/
def lines (s : State) (a : Ball) : State × Bool := Id.run do
  let r := g.rules
  let b := s.ball
  let f := r.field
  let (points,far) := match s.flight with | .shot _ p far .. => (p,far) | _ => (r.value 0,0)
  -- A shot at a hoop.
  if let .shot n p far made lands := s.flight then
    if let some {frame := .hoop height,..} := f.goals[n]? then
      if lands ≤ s.tick then
        if made then return (g.score s s.last p s.kicker s.helper far s.source,true)
        let at_ := (f.target f.goals[n]!).seen s.last
        return ({g.spill s at_ height 260 with spilled := true},true)
      return (s,false)
  if let some net := f.net then
    if (a.at_.x < 0) != (b.at_.x < 0) then
      let z := a.z+(b.z-a.z)*a.at_.x.natAbs/max 1 (a.at_.x-b.at_.x).natAbs
      if z < net.height then return (g.score s (!s.last) 1 none none 0 s.source,true)
      return ({s with bounced := 0},false)
    if b.z = 0 && (0 < a.z || a.up > 0) then
      let side := b.at_.x < 0
      let lost := if s.bounced = 0 then
          -- Out, or on the own side.
          if !f.holds b.at_ || side = s.last then some s.last else if net.bounces = 0 then some side else none
        else if net.bounces ≤ s.bounced then some side else none
      match lost with
      | some first =>
        let own := first != s.last
        return (g.score s (!first) 1 (if own then s.kicker else none) (if own then s.helper else none) 0 s.source,true)
      | none => return ({s with bounced := s.bounced+1},false)
    -- A slow ball on the ground ends the rally.
    if b.z = 0 && b.vel == {} then return (g.score s (!(b.at_.x < 0)) 1 none none 0 s.source,true)
    return (s,false)
  for goal in f.goals do
    if let .mouth half height := goal.frame then
      for first in [true,false] do
        let p := a.at_.seen first
        let q := b.at_.seen first
        let x := (f.target goal).x
        if p.x ≤ x && x < q.x then
          let t := 1000*(x-p.x)/(q.x-p.x)
          let y := p.y+(q.y-p.y)*t/1000
          let z := a.z+(b.z-a.z)*t/1000
          if (y-goal.y).natAbs ≤ half && z ≤ height then
            let own := s.last = first
            return (g.score s first (if own then points else r.value 0*goal.worth) (if own then s.kicker else none) (if own then s.helper else none) far s.source,true)
  -- A ball that hits a post comes back.
  if f.long < b.at_.x.natAbs && f.ends != .out then
    let ball := {b with at_ := f.clamp b.at_,vel := ⟨-b.vel.x/2,b.vel.y⟩}
    return ({s with ball,path := r.course ball 90,born := s.tick,flight := .free,spilled := true},false)
  if b.at_.y.natAbs > f.wide && f.sides == .out then return (g.stop s .side (!s.last) b.at_,true)
  if b.at_.x.natAbs > f.long && f.ends == .out then
    let defends := decide (b.at_.x < 0)
    return (g.stop s (if s.last = defends then .corner else .end_) (!s.last) b.at_,true)
  if r.drops && b.z = 0 && 0 < a.z && s.flight != .free then return (g.stop s .ground (!s.last) b.at_,true)
  return (s,false)

/-- A foul of the player `j` against the player `k`. -/
def punish (s : State) (j k : Nat) : State :=
  let r := g.rules
  let t := r.tackle.getD {}
  let m := s.men[j]!
  let me := s.men[k]!
  let (card,s) := s.chance t.card
  let fouls := m.fouls+1
  let cards := m.cards+(if card then 1 else 0)
  let sent := (0 < t.cards && t.cards ≤ cards && card) || (0 < t.fouls && fouls = t.fouls)
  let s := s.change j fun m => {m with fouls,cards,shy := t.every,gone := if sent then t.out else m.gone}
  let s := s.count m.first fun t => {t with fouls := t.fouls+1,sent := t.sent+(if sent then 1 else 0)}
  let q := me.at_.seen m.first
  let inBox := r.field.box.any fun (depth,half) => q.x ≤ (depth : Int)-r.field.long && q.y.natAbs ≤ half
  g.stop s (if inBox then .penalty else .foul) me.first me.at_

/-- Bodies that meet push each other, and hard hits have their effects. `old` holds the players before their last step. -/
def bump (s : State) (old : Array Man) (c : Contact) : State := Id.run do
  let r := g.rules
  let n := s.men.size
  let mut s := s
  for x in [0:n] do
    for y in [x+1:n] do
      -- The sides go first in turn.
      let (i,j) := if s.tick%2 = 0 then (x,y) else (n-1-x,n-1-y)
      let a := s.men[i]!
      let b := s.men[j]!
      let size : Int := (a.pro.girth+b.pro.girth : Nat)
      let p := old[i]!
      let q := old[j]!
      if a.here && b.here && !(Momentum.apart size (q.at_.x-p.at_.x) (b.at_.x-a.at_.x) || Momentum.apart size (q.at_.y-p.at_.y) (b.at_.y-a.at_.y)) then
        if let some (a',b',da,db) := r.push c old[i]!.at_ old[j]!.at_ a b then
          s := {s with men := (s.men.set! i a').set! j b'}
          if a.first != b.first && s.halt.isNone && c.hard ≤ max da db then
            let way := b'.at_.sub a'.at_
            let runs (m : Man) : Int := m.vel.x*way.x+m.vel.y*way.y
            -- The faster one gives the hit.
            let gives : Bool := if runs a = -(runs b) then decide (s.tick%2 = 0) else decide (-(runs b) < runs a)
            for (v,h,dv,made) in [(j,i,db,gives),(i,j,da,!gives)] do
              let m := s.men[v]!
              let foe := s.men[h]!
              let holds := s.holder == some v
              if c.hard ≤ dv && !(holds && s.set) then
                let (ok,s') := s.chance (c.hold {who := m.pro,foe := some foe.pro,energy := m.fresh,speed := dv,skill := m.skill})
                s := s'
                if !ok then
                  let out := c.wreck.any (·.1 ≤ dv)
                  s := s.count (!m.first) fun t => {t with hits := t.hits+1,wrecks := t.wrecks+(if out then 1 else 0)}
                  s := s.change v fun m => {m with lame := max m.lame c.lame,shy := max m.shy (c.lame+2)}
                  if holds then
                    let (drop,s') := s.chance c.lose
                    s := s'
                    if out || (drop && !m.firm) then s := {g.spill s m.at_ 0 350 (foe.vel.scale 300) with last := foe.first,spilled := true,jolt := true}
                  if out then s := s.change v fun m => {m with gone := (c.wreck.map (·.2)).getD 0,at_ := (⟨-r.field.long,0⟩ : Spot).seen m.first,vel := {},lame := 0,shy := 0}
                if made && c.clean.any (· < m.at_.far s.ball.at_) then return g.punish s h v
  return s

/-- Opponents try to take the ball from the player who has it. -/
def fight (s : State) (k : Nat) : State := Id.run do
  let r := g.rules
  let some t := r.tackle | return s
  let me := s.men[k]!
  if me.firm || s.set then return s
  let mut s := s
  for j in [0:s.men.size] do
    let m := s.men[j]!
    if m.first != me.first && m.able && m.shy = 0 then
      let far := m.at_.far me.at_
      if far ≤ t.reach then
        let c : Case := {who := m.pro,foe := some me.pro,far,press := 1000-me.fresh,energy := m.fresh,speed := (m.vel.sub me.vel).size,skill := m.skill-me.skill}
        s := s.count m.first fun t => {t with tries := t.tries+1}
        let (bad,s') := s.chance (r.odds.foul c)
        s := s'
        if bad then
          return g.punish s j k
        let (ok,s') := s.chance (r.odds.tackle c)
        s := s'
        if ok then
          s := s.count m.first fun t => {t with tackles := t.tackles+1}
          s := s.change k fun m => {m with lame := t.lost,shy := t.lost+2}
          let (clean,s') := s.chance t.clean
          s := s'
          if clean then return g.take s j .tackle
          return {g.spill s me.at_ 0 350 with last := m.first}
        s := s.change j fun m => {m with lame := t.miss,shy := t.miss+t.every}
  return s

/-- Players use their powers. -/
def sparks (s : State) : State := Id.run do
  let mut s := s
  for i in [0:s.men.size] do
    -- The sides go first in turn.
    let k := if s.tick%2 = 0 then i else s.men.size-1-i
    let m := s.men[k]!
    if m.able && !m.pro.powers.isEmpty && (s.tick+k)%max 1 (g.team m.first).coach.wits.react = 0 then
      for i in [0:m.pro.powers.size] do
        let n := m.pro.powers[i]!
        if let some p := g.rules.powers[n]? then
          if m.cool.getD i 0 = 0 && 100*p.cost ≤ m.energy && p.moment.holds (.of s k) then
            s := s.change k fun m => {m with energy := m.energy-100*p.cost,cool := m.cool.set! i p.cool}
            s := {s.count m.first (fun t => {t with used := t.used.modify n (·+1)}) with spark := some (k,n,s.tick)}
            for d in p.deeds do
              let me := s.men[k]!
              let circle (foes : Bool) (radius : Nat) (f : Man → Man) (s : State) : State :=
                {s with men := s.men.map fun m => if (m.first != me.first) = foes && m.here && m.at_.far me.at_ ≤ radius then f m else m}
              s := match d with
                | .dash speed => s.change k fun m => {m with vel := (m.aim.sub m.at_).sized speed}
                | .gain mood n => s.change k fun m => {m with moods := (mood,n) :: m.moods}
                | .team radius mood n => circle false radius (fun m => {m with moods := (mood,n) :: m.moods}) s
                | .foes radius mood n => circle true radius (fun m => {m with moods := (mood,n) :: m.moods}) s
                | .shock radius push lame =>
                  let had := s.holder.any fun h => let m := s.men[h]!; m.first != me.first && m.at_.far me.at_ ≤ radius
                  let s := circle true radius (fun m => {m with vel := (m.at_.sub me.at_).sized push,lame := max m.lame lame,shy := max m.shy lame}) s
                  if had && !g.rules.strike then g.spill s s.ball.at_ 0 350 else s
                | .pull radius speed =>
                  if s.holder.isNone && s.halt.isNone && !(s.flight matches .shot ..) && s.ball.at_.far me.at_ ≤ radius then
                    g.send s none {s.ball with vel := (me.at_.sub s.ball.at_).sized speed,up := 0,z := min s.ball.z 500} .free
                  else s
                | .other f => f s k
  return s

/-- Set all players on their spots. -/
def line_ (s : State) (starts : Bool) : State :=
  let r := g.rules
  let men := s.men.map fun m =>
    let t := g.tactic s m.first
    let p := r.spot t m.slot (m.first = starts) {}
    let p := if r.field.net.isSome then p else ⟨min p.x (-500),p.y⟩
    let p := p.seen m.first
    {m with at_ := p,aim := p,vel := {},lame := 0,shy := 0}
  {s with men}

/-- The state before the first tick. `opener` starts play. -/
def begin_ (dice : Dice) (opener : Bool := true) : State :=
  let r := g.rules
  let n := (r.zones.1*r.zones.2)*(r.zones.1*r.zones.2)
  let make (first : Bool) : List Man := ((g.team first).squad.toList.zipIdx).map fun (p,i) =>
    let p := if first then r.home p else p
    {first,who := i,slot := i,pro := p,at_ := {},energy := 100*min 1000 p.fresh,cool := p.powers.map fun _ => 0}
  let tally : Tally := {passes := .replicate n 0,good := .replicate n 0,used := .replicate r.powers.size 0,stops := .replicate Stop.all.length 0}
  let men := ((make true).take r.team ++ (make false).take r.team).toArray
  let s : State := {men,benches := (((make true).drop r.team).toArray,((make false).drop r.team).toArray),opener,one := tally,two := tally,races := .replicate r.races.length (0,0),pads := r.field.pads.map fun _ => 0,dice}
  g.stop (g.line_ s opener) .start opener {}

/-- The end of a period: the next one, a tie break or the end of the match. -/
def close (s : State) : State := Id.run do
  let r := g.rules
  let t := r.timer
  let lead := (s.races.toList.reverse.find? fun p => p.1 != p.2).map fun p => decide (p.2 < p.1)
  let lead := lead <|> if s.one.score = s.two.score then none else some (decide (s.two.score < s.one.score))
  let next (s : State) (golden : Bool) : State :=
    let period := s.period+1
    let starts := if period%2 = 0 then s.opener else !s.opener
    let s := {s with period,clock := 0,golden,owner := none,holder := none,men := s.men.map fun m => {m with energy := min 100000 (m.energy+100*r.stamina.pause)}}
    g.stop (g.line_ s starts) .start starts {}
  if s.period+1 < t.periods then return next s false
  if lead.isSome then return {s with winner := lead,over := true,holder := none}
  match t.ties[s.period+1-t.periods]? with
  | none => return {s with over := true,holder := none}
  | some (.extra _ golden) => return next s golden
  | some (.shots rounds far) =>
    let goal := (r.field.goals[0]?).getD default
    let from_ : Spot := ⟨(r.field.target goal).x-far,goal.y⟩
    let mut s := s
    let mut a := 0
    let mut b := 0
    for i in [0:rounds+50] do
      for first in [s.opener,!s.opener] do
        let men := s.men.filter fun m => m.first = first && m.here
        let keeper := if r.keeper then (s.men.find? fun m => m.first != first && m.slot = 0).map fun m => {m with at_ := r.field.target goal} else none
        let m := (men[i%max 1 men.size]?).getD default
        let (value,_) := r.look m.pro from_ 0 m.fresh 0 1000 true goal keeper
        let (ok,s') := s.chance (value/max 1 (r.value far*goal.worth))
        s := s'
        if ok then if first then a := a+1 else b := b+1
      if rounds ≤ i+1 && a != b then break
    return {s with winner := if a = b then none else some (decide (b < a)),over := true,holder := none}

/-- The length of the present period. -/
def lasts (s : State) : Nat := let t := g.rules.timer; if s.period < t.periods then t.length else match t.ties[s.period-t.periods]? with | some (.extra n _) => n | _ => t.length

/-- New aims for the sides whose players think in this tick. -/
def coach (s : State) : State := [true,false].foldl (init := s) fun s first =>
  if s.tick%max 1 (g.team first).coach.wits.react = 0 then {s with men := g.rules.orders s (g.tactic s first) first} else s

/-- One tick of a match. A finished match does not change. -/
def step (s : State) : State := Id.run do
  if s.over then return s
  let r := g.rules
  let t := r.timer
  let mut s := g.coach s
  if 0 < r.powers.size && s.halt.isNone then s := g.sparks s
  let pay := s.tick%5 = 0
  let old := if r.contact.isSome then s.men else #[]
  s := {s with men := s.men.map fun m => if m.gone = 0 then r.walk m pay else {m with gone := m.gone-1},tick := s.tick+1,clock := if s.halt.isSome && t.stops then s.clock else s.clock+1}
  if let some c := r.contact then s := g.bump s old c
  if !r.field.pads.isEmpty then
    for h : i in [0:r.field.pads.size] do
      let pad := r.field.pads[i]
      if s.pads[i]! = 0 then
        if let some k := s.men.findIdx? fun m => m.here && m.energy < 90000 && m.at_.far pad.at_ ≤ pad.radius then
          s := {s.change k (fun m => {m with energy := min 100000 (m.energy+100*pad.gives)}) with pads := s.pads.set! i pad.rest}
      else s := {s with pads := s.pads.modify i (·-1)}
  if s.tick%50 = 0 && 0 < r.changes then
    let rest (l : Array Man) := l.map fun m => {m with energy := min 100000 (m.energy+50*r.stamina.gain m.pro),gone := m.gone-50}
    s := {s with benches := (rest s.benches.1,rest s.benches.2)}
  -- A period ends when no shot is on its way.
  if 0 < t.length && g.lasts s ≤ s.clock && !(s.flight matches .shot ..) then return g.close s
  match s.halt with
  | some h =>
    if 1 < h.left then return {s with halt := some {h with left := h.left-1}}
    let x := r.restart h.why
    s := {s with owner := none,spilled := false,men := s.men.map fun m =>
      let d := m.at_.far h.at_
      if m.first != h.first && d < x.away then {m with at_ := r.field.clamp (h.at_.add ((if d = 0 then ⟨if m.first then -1 else 1,0⟩ else m.at_.sub h.at_).sized x.away))} else m}
    -- Without holding, a stop in the middle leaves a free ball.
    if r.strike && r.field.net.isNone && h.why matches .start | .scored | .stuck then return {g.send {s with halt := none} none {at_ := h.at_} .free with owner := none}
    let tall := (s.men[h.taker]!).pro.tall
    s := {s with halt := none,opening := x.opening}
    s := s.change h.taker fun m => {m with at_ := h.at_,vel := {},lame := 0,shy := 0}
    s := {gain s h.taker (.stop h.why) with last := h.first,plays := 0,set := true,ball := {at_ := h.at_,z := if r.strike then tall else 0},got := s.tick,flight := .free}
    if r.strike then return g.decide_ s h.taker
    return {s with holder := some h.taker}
  | none =>
  if let some owner := s.owner then s := s.count owner fun t => {t with held := t.held+1}
  -- The clock of one attack.
  if let some n := t.shot then
    if let some owner := s.owner then
      if n ≤ s.tick-s.since && !(s.flight matches .shot ..) then return g.stop s .late (!owner) s.ball.at_
  match s.holder with
  | some k =>
    let m := s.men[k]!
    if !m.here then return g.spill s s.ball.at_ 0 200
    s := {s with ball := {at_ := m.at_}}
    -- The ball in a zone at the end is a score.
    if let some z := r.field.goals.find? fun z => match z.frame with | .zone d => (r.field.long : Int)-d ≤ (m.at_.seen m.first).x | _ => false then
      return g.score s m.first (r.value 0*z.worth) (some k) s.helper (s.from_.far m.at_) s.source
    if let some n := t.hold then
      if n ≤ s.tick-s.got then return g.stop s .late (!m.first) m.at_
    let react := max 1 (g.team m.first).coach.wits.react
    if m.able && (s.set || (s.tick-s.got)%react = react-1) then
      s := g.decide_ s k
      if s.holder.isNone then return s
      s := {s with set := false}
      if !r.carry then s := s.change k fun m => {m with aim := m.at_,vel := {}}
    return g.fight s k
  | none =>
    let a := s.ball
    s := {s with ball := r.roll a}
    -- A shot is over when the ball comes back from a wall or rolls slowly.
    if r.field.net.isNone && (s.flight matches .shot _ _ _ _ 0) then
      let v := s.ball.vel
      if v.x*a.vel.x < 0 || v.y*a.vel.y < 0 || (s.ball.z = 0 && v.size < 300) then s := {s with flight := .free,spilled := true}
    if let some net := r.field.net then
      if let some x := net.block then s := g.blocks s a net x
    let (s1,done) := g.contact s a
    if done then return s1
    let (s2,done) := g.lines s1 a
    if done then return s2
    if r.stall ≤ s2.tick-s2.touched then return g.stop s2 .stuck (!s2.last) s2.ball.at_
    return s2

/-! ## The report -/

/-- What a designer asks about one match. `winner` is `none` for a draw and for a match that the limit stopped, and `ended` separates them. `fresh` holds the energy at the end for each player of the first and of the second side who is on the field. -/
structure Report where
  winner : Option Bool
  ended : Bool
  opener : Bool
  ticks : Nat
  one : Tally
  two : Tally
  scores : Array Score
  fresh : List Nat × List Nat
  /-- The player of the squad behind each number of a player in `scores` at the end of the match. -/
  men : Array (Bool × Nat)
  races : Array (Nat × Nat)
  deriving Repr, Inhabited

def report (s : State) : Report :=
  let fresh (first : Bool) := (s.men.toList.filter (·.first = first)).map (·.fresh)
  {winner := s.winner,ended := s.over,opener := s.opener,ticks := s.tick,one := s.one,two := s.two,scores := s.scores,fresh := (fresh true,fresh false),men := s.men.map fun m => (m.first,m.who),races := s.races}

/-- Play at most `limit` ticks from a state. -/
def run (limit : Nat) (s : State) : State := Id.run do
  let mut s := s
  for _ in [0:limit] do
    if s.over then break
    s := g.step s
  return s

/-- The same match in new memory. Matches of a trial run at the same time, and each one counts the readers of its data. With shared data, eight workers would be as slow as one. -/
def copy (g : Match) : Match := anew g

theorem copy_eq (g : Match) : g.copy = g := rfl

/-- Play a whole match. -/
def play (dice : Dice) (opener : Bool := true) (limit : Nat := 60000) : Report := let g := g.copy; report (g.run limit (g.begin_ dice opener))

/-- Play many matches. Each second match changes the side that starts. -/
def trial (runs : Nat) (first : Nat := 0) (tasks : Nat := 8) (limit : Nat := 60000) : List Report := sweep runs (fun k => g.play (.ofSeed (first+k)) (k%2 = 0) limit) tasks

theorem step_over (s : State) (h : s.over = true) : g.step s = s := by simp [step,h]

end Match

namespace Match.Report
variable (r : Match.Report)
@[inline] def tally (first : Bool) : Tally := if first then r.one else r.two
def total : Nat := r.one.score+r.two.score
/-- The lead of the first side after each score. -/
def leads : List Int := (r.scores.toList.foldl (init := (0,[])) fun ((n,out) : Int × List Int) s => let n := if s.first then n+s.points else n-s.points; (n,n :: out)).2.reverse
/-- The greatest lead that the winner made up. -/
def comeback : Nat := match r.winner with
  | none => 0
  | some w => r.leads.foldl (fun n x => max n (if w then (-x).toNat else x.toNat)) 0
/-- Points for each spell with the ball, in thousandths. -/
def perTurn : Nat := 1000*r.total/max 1 (r.one.turns+r.two.turns)
/-- The share of the time with an owner that the first side had the ball, in thousandths. -/
def held : Nat := 1000*r.one.held/max 1 (r.one.held+r.two.held)
end Match.Report

instance : Lab.Match Match.Report := {won := (·.winner),began := (·.opener),course := fun r => ⟨r.leads,r.winner⟩}

end Gamelib.Pitch
