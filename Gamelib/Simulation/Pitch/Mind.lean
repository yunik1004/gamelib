import Gamelib.Simulation.Pitch.Motion

/-! Computer players: the worth of a place, the decision with the ball and the ways without the ball.

A player with the ball compares shots, passes and runs by one number: the expected points of the own side less the expected points of the other side after a loss. All values are thousandths of a point.
The players read places, speeds, the score and the clock. They do not read the energy of opponents, the dice or the end of a shot. -/

namespace Gamelib.Pitch
open Lab

namespace Rules
variable (r : Rules)

/-- The number of the zone of a place in the eyes of a side. Zones count along the field first. -/
def zone (first : Bool) (p : Spot) : Nat :=
  let q := p.seen first
  let cut (x : Int) (half n : Nat) : Nat := min (n-1) ((between 0 (2*half) (x+half)).toNat*n/(2*half+1))
  cut q.x r.field.long r.zones.1*r.zones.2 + cut q.y r.field.wide r.zones.2

/-- The worth of the ball at a place in the eyes of the side, without a shot. It is `hope` in the middle and grows toward the goal. -/
def ground (p : Spot) : Nat :=
  let q := permille (1000*(p.x+r.field.long)/(2*r.field.long+1))
  let deep := r.field.goals.foldl (fun n g => match g.frame with | .zone d => if (r.field.long : Int)-d ≤ p.x then max n (1000*g.worth*r.value 0) else n | _ => n) 0
  max deep (r.hope*(400+2400*q*q/1000000)/1000)

/-- The point of a goal at which a player shoots: the part that is farther from the keeper. All places are in the eyes of the side. -/
def corner (from_ : Spot) (g : Goal) (keeper : Option Spot) : Spot :=
  let c := r.field.target g
  match g.frame with
  | .mouth half _ => match keeper with
    | some k =>
      let left : Spot := ⟨c.x,c.y-half*7/10⟩
      let right : Spot := ⟨c.x,c.y+half*7/10⟩
      if (k.off from_ left).1 < (k.off from_ right).1 then right else left
    | none => c
  | _ => c

/-- The chance that the keeper stops a clean ball to this point. The keeper moves while the ball flies. -/
def stopped (from_ aim : Spot) (keeper : Option Man) (kick : Nat := 1000) : Nat := match keeper with
  | none => 0
  | some k =>
    let speed := max 1 (r.kick.shot*kick/1000)
    let (d,t) := k.at_.off from_ aim
    -- The keeper needs about four ticks before the first step.
    let left := d - k.pro.pace*(t*from_.far aim/1000/speed-4)/2
    if k.pro.reach < left then 0 else min 1000 (r.odds.save {who := k.pro,far := left,speed})

/-- The expected points of a shot from a place in the eyes of the side, in thousandths, and the chance of a clean ball. -/
def look (who : Pro) (from_ : Spot) (press energy : Nat) (skill : Int) (kick : Nat) (set : Bool) (g : Goal) (keeper : Option Man) : Nat × Nat := match g.frame with
  | .zone _ => (0,0)
  | _ =>
    let c := r.field.target g
    -- Nobody scores from behind the goal.
    if c.x ≤ from_.x then (0,0) else
    let far := from_.far c
    let p := min 1000 (r.odds.shot {who,far,press,energy,skill,set,speed := r.kick.shot*kick/1000}*g.ease/1000)
    let open_ := 1000-r.stopped from_ (r.corner from_ g (keeper.map (·.at_))) keeper kick
    (p*open_/1000*(r.value far*g.worth),p)

/-- The time of a ball from height `z` over the net to a place on the ground. A low ball needs a higher and slower way. -/
def over (a : Spot) (z : Int) (b : Spot) (speed : Nat) : Nat :=
  let first := max 3 (a.far b/max 1 speed)
  match r.field.net with
  | none => first
  | some n =>
    -- `c` is the part of the way before the net. The height there is `z*(1-c) + fall*t*t*c*(1-c)/2`.
    let c := permille (1000*a.x.natAbs/max 1 (a.x-b.x).natAbs)
    let more : Int := (n.height : Int)+250-z*(1000-c)/1000
    max first (root (2000*more.toNat*1000/max 1 (r.motion.fall*c*(1000-c)/1000)/1000)+1)

/-- The spots at which a player aims behind the net, in the eyes of the side. -/
def courts : Array Spot := #[(300,-700),(300,0),(300,700),(600,-750),(600,750),(850,-700),(850,0),(850,700)].map fun (x,y) => r.field.of ⟨x,y⟩

end Rules

/-- The opponents that a player sees, in the eyes of the side. -/
def View.others (v : View) : Array Man := (List.range v.players).foldl (init := #[]) fun out k =>
  let m := v.man k
  if m.first = v.first || !m.here then out else out.push {m with at_ := m.at_.seen v.first,vel := m.vel.seen v.first}

/-- The pressure at a place. -/
def Rules.pressAt (r : Rules) (foes : Array Man) (p : Spot) : Nat :=
  let (d,n) := foes.foldl (init := (1000000,0)) fun (d,n) m => let x := m.at_.far p; (min d x,if x ≤ r.odds.near then n+1 else n)
  if n = 0 then 0 else min 1000 (r.odds.pressure d n)

/-- How free the line of a ball is, in thousandths. `speed` is the speed of the ball. A ball through the air meets opponents at its end only. -/
def Rules.lane (_ : Rules) (foes : Array Man) (a b : Spot) (speed : Nat) (air : Bool) : Nat :=
  let way := a.far b
  foes.foldl (init := 1000) fun n m =>
    let (d,t) := m.at_.off a b
    if air && t < 850 then n else
    let cover := m.pro.reach+m.pro.pace*(t*way/1000/max 1 speed)*6/10
    min n (permille (500+(d-cover : Int)/3))

/-- The place behind the second last opponent, in the eyes of the side. A team mate must not stand past it. -/
def offsideAt (foes : Array Man) (ball : Int) : Int :=
  let (a,b) := foes.foldl (init := ((-1000000 : Int),(-1000000 : Int))) fun (a,b) m => if a < m.at_.x then (m.at_.x,a) else if b < m.at_.x then (a,m.at_.x) else (a,b)
  max 0 (max ball (if b < -900000 then a else b))

/-- What the player with the ball sees: itself, its opponents, and how near they stand. -/
private structure Eye where
  me : Man
  here : Spot
  foes : Array Man
  press : Nat
private def View.eye (v : View) (r : Rules) : Eye := let here := v.self.at_.seen v.first; let foes := v.others; {me := v.self,here,foes,press := r.pressAt foes here}

/-- The best act so far with its worth. -/
private structure Choice where
  best : Act := .wait
  top : Int := -1000000000
  dice : Dice
private def Choice.offer (c : Choice) (x : Int) (a : Act) : Choice := if c.top < x then {c with top := x,best := a} else c
private def Choice.roll (c : Choice) (n : Nat) : Nat × Choice := let (k,dice) := c.dice.roll n; (k,{c with dice})
/-- An error of the player, up to its noise in both directions. -/
private def Choice.slip (c : Choice) (w : Wits) : Int × Choice := let (n,c) := c.roll (2*w.noise+1); ((n : Int)-w.noise,c)

/-- The price of a ball that the other side gets here. -/
private def Rules.loss (r : Rules) (p : Spot) : Int := r.ground ⟨-p.x,-p.y⟩
/-- With little time left, only a shot has its full worth. -/
private def left (limit : Option Nat) (gone : Nat) : Nat := limit.elim 1000 fun n => permille (3000*(n-gone : Nat)/(max 1 n))
private def Rules.rush (r : Rules) (v : View) : Nat := min (left r.timer.shot v.spell) 1000

/-- The chance to win the rally with a hard ball over the net. -/
private def Rules.hit (r : Rules) (net : Net) (v : View) (e : Eye) (who : Man) (from_ : Spot) (z : Int) (press : Nat) (set : Bool) (aim : Spot) : Int :=
  let time := r.over from_ z aim (r.kick.shot*who.kick/1000)
  let p := min 1000 (r.odds.shot {who := who.pro,far := from_.x.natAbs,press,energy := v.self.fresh,speed := from_.far aim/time,set,skill := who.skill})
  let back := e.foes.foldl (init := 0) fun n m =>
    let d := m.at_.far aim-m.pro.pace*time*8/10
    if m.pro.reach < d then n else max n (r.odds.control {who := m.pro,far := d,speed := from_.far aim/time,air := true})
  let free := match net.block with
    | none => 1000
    | some b => if set && !b.serves then 1000 else
      let (y,height) := r.crossing from_ z aim time
      e.foes.foldl (init := 1000) fun n m => if b.reaches m y height then n*(1000-min 1000 (r.odds.block {who := m.pro,far := (m.at_.y-y).natAbs,speed := from_.far aim/time,air := true}))/1000 else n
  p*(1000-min 1000 back*6/10)/1000*free/1000

/-- At a net: a hard ball to a place on the other side, or a ball to a partner who then plays one. -/
private def Rules.rally (r : Rules) (net : Net) (t : Tactic) (w : Wits) (v : View) (e : Eye) (opening : Opening) (c : Choice) : Choice := Id.run do
  let mut c := c
  if opening != .pass then
    for aim in r.courts do
      let (n,d) := c.slip w
      c := d.offer (r.hit net v e e.me e.here v.ball.z e.press v.set aim*t.shoot/1000*(1000+n)/1000) (.attack aim)
  if opening != .shot && v.plays < net.touches then
    for k in [0:v.players] do
      let m := v.man k
      if k != v.me && m.first = v.first && m.able then
        let (b,d) := c.roll 1000
        let (n,d) := d.slip w
        c := d
        if w.blind ≤ b then
          let to := m.aim.seen v.first
          let p := min 1000 (r.odds.pass {who := e.me.pro,far := e.here.far to,press := e.press,energy := e.me.fresh,air := true,skill := e.me.skill})
          let next := r.courts.foldl (fun n aim => max n (r.hit net v e m to m.pro.tall (r.pressAt e.foes to) false aim)) 0
          c := c.offer (p*next/1000*(1000+n)/1000) (.pass k true)
  return c

/-- A shot at each goal. -/
private def Rules.shots (r : Rules) (t : Tactic) (w : Wits) (v : View) (e : Eye) (c : Choice) : Choice := Id.run do
  let mut c := c
  let keeper := if r.keeper then e.foes.find? (·.slot = 0) else none
  for h : i in [0:r.field.goals.size] do
    let g := r.field.goals[i]
    let (value,p) := r.look e.me.pro e.here e.press e.me.fresh e.me.skill e.me.kick v.set g keeper
    if 0 < p then
      let (n,d) := c.slip w
      let free := match g.frame with | .mouth .. => 500+r.lane (e.foes.filter fun m => !r.keeper || m.slot != 0) e.here (r.field.target g) r.kick.shot false/2 | _ => 1000
      c := d.offer ((value*free/1000*t.shoot/1000 : Nat)*(1000+n)/1000) (.shoot i)
  return c

/-- The worth of a pass to a teammate. The ball goes to the place where the teammate will be. -/
private def Rules.passWorth (r : Rules) (t : Tactic) (v : View) (e : Eye) (m : Man) (far rush : Nat) (air : Bool) (speed : Nat) : Int :=
  let to := r.field.clamp ((m.at_.seen v.first).add (((m.vel.seen v.first).scale 700).scale (1000*far/max 1 speed)))
  let far := e.here.far to
  let near := r.pressAt e.foes to
  let p := min 1000 (r.odds.pass {who := e.me.pro,far,press := e.press,energy := e.me.fresh,air,set := v.set,skill := e.me.skill})*r.lane e.foes e.here to speed air/1000
  let shot := r.field.goals.foldl (fun n g => max n (r.look m.pro to near 1000 0 1000 false g none).1) 0
  let worth := max (shot*7/10) (r.ground to*(1000-near/3)/1000)
  let worth := if r.kick.reach < 2*far then worth*t.long/1000 else worth
  (p*worth*rush/1000/1000 : Nat)-(1000-p)*r.loss to/1000*t.risk/1000

/-- A pass to each teammate, along the ground and through the air. -/
private def Rules.passes (r : Rules) (t : Tactic) (w : Wits) (v : View) (e : Eye) (c : Choice) : Choice := Id.run do
  let mut c := c
  let rush := r.rush v
  let line := if r.offside then offsideAt e.foes e.here.x else 1000000000
  for k in [0:v.players] do
    let m := v.man k
    if k != v.me && m.first = v.first && m.able then
      let (b,d) := c.roll 1000
      c := d
      let at_ := m.at_.seen v.first
      let far := e.here.far at_
      if w.blind ≤ b && far ≤ r.kick.reach && 2000 ≤ far && (at_.x ≤ line || w.blind ≥ b*2) then
        for (air,speed) in [(false,r.kick.roll.map (·*3/2)),(true,r.kick.arc.map (·.1))] do
          if let some speed := speed then
            let (n,d) := c.slip w
            let x := r.passWorth t v e m far rush air speed
            c := d.offer (x+x.natAbs*n/1000) (.pass k air)
  return c

/-- A run with the ball in one of six directions. -/
private def Rules.carries (r : Rules) (t : Tactic) (w : Wits) (v : View) (e : Eye) (c : Choice) : Choice := Id.run do
  let mut c := c
  let step : Int := e.me.pro.pace*8
  let rushed := min (r.rush v) (left r.timer.hold v.kept)
  for (x,y) in [((1000:Int),(0:Int)),(800,600),(800,-600),(0,1000),(0,-1000),(-900,0)] do
    let (n,d) := c.slip w
    c := d
    let to := e.here.add ⟨part step x,part step y⟩
    if to.x.natAbs+500 ≤ r.field.long && to.y.natAbs+500 ≤ r.field.wide then
      let near := r.pressAt e.foes to
      let rival := e.foes.foldl (init := (none : Option (Man × Nat))) fun b m => let d := m.at_.far to; if b.all (d < ·.2) then some (m,d) else b
      let take := rival.elim 0 fun (m,_) => min 1000 (r.odds.tackle {who := m.pro,foe := some e.me.pro,far := 500,speed := m.pro.pace})
      let safe := 1000-near*take/1000
      let shot := r.field.goals.foldl (fun n g => max n (r.look e.me.pro to near e.me.fresh 0 1000 false g none).1) 0
      let worth := max (shot*7/10) (r.ground to)
      let x := (safe*worth/1000*rushed/1000*t.carry/1000 : Nat)-(1000-safe : Nat)*r.loss to/1000*t.risk/1000
      c := c.offer (x+x.natAbs*n/1000) (.carry (to.seen v.first))
  return c

/-- Keep the ball where it is. -/
private def Rules.keeps (r : Rules) (v : View) (e : Eye) (c : Choice) : Choice :=
  let near := r.pressAt e.foes e.here
  let rushed := min (r.rush v) (left r.timer.hold v.kept)
  c.offer (r.ground e.here*(if r.carry then 1000-near/2 else 1000)/1000*9/10*rushed/1000) .wait

/-- Compare all options of the player who plays the ball. -/
def Rules.think (r : Rules) (t : Tactic) (w : Wits) (v : View) (opening : Opening) (dice : Dice) : Act × Dice :=
  let e := v.eye r
  let c : Choice := {dice}
  if let some net := r.field.net then let c := r.rally net t w v e opening c; (c.best,c.dice) else
  let c := if opening != .pass then r.shots t w v e c else c
  if opening == .shot && c.best != .wait then (c.best,c.dice) else
  let c := r.passes t w v e c
  if opening == .pass && c.best != .wait then (c.best,c.dice) else
  let c := if r.carry && opening == .any then r.carries t w v e c else c
  let c := if r.strike then c else r.keeps v e c
  -- A long ball away from the own goal.
  let clears := r.kick.arc.isSome && e.here.x < 0 && (r.strike || 600 < e.press) && c.top < (r.ground {} : Int)*3/10-(r.loss {})*5/10
  (if clears then .clear else c.best,c.dice)

/-! ## Ways without the ball -/

/-- The spot of a player in the shape of the side, in the eyes of the side. -/
def Rules.spot (r : Rules) (t : Tactic) (slot : Nat) (attack : Bool) (ball : Spot) : Spot :=
  let shape := if attack || t.guard.isEmpty then t.shape else t.guard
  let base := r.field.of ((shape[slot]?).getD {})
  r.field.clamp (base.add ⟨part ball.x t.follow,part ball.y t.slide⟩)

/-- The player of the side who reaches the free ball first, with the time and the place. -/
private def Rules.chaser (r : Rules) (s : State) (first : Bool) : Option (Nat × Nat × Spot) := Id.run do
  let men := s.men
  let mut chase : Option (Nat × Nat × Spot) := none
  let now := s.tick-s.born
  let mine := match r.field.net with
    | none => true
    -- The ball comes down on this side, and the side may touch it.
    | some n => ((s.path.back?).elim false fun b => (b.at_.seen first).x < 0) && !((s.flight matches .shot ..) && s.last = first) && (s.last != first || s.plays < n.touches)
  if s.holder.isNone && s.halt.isNone && mine then
    for k in [0:men.size] do
      let m := men[k]!
      if m.first = first && m.able && !(r.field.net.any (!·.twice) && s.kicker == some k && s.last = first) then
        let (n,p) := r.meet m s.path now
        -- A pass has an owner.
        let n := if s.flight == .pass k then n-4 else n
        if chase.all (n < ·.2.1) then chase := some (k,n,p)
  return chase

/-- The place at the net where the next hard ball of the other side comes. Players at the net wait there. -/
private def Rules.wall (r : Rules) (s : State) (first : Bool) : Option (Block × Int) :=
  let ball := s.ball.at_.seen first
  match r.field.net with
  | some {block := some b,..} =>
    if s.halt.isSome || s.last = first then none else
    let v := s.ball.vel.seen first
    if s.flight matches .shot .. then
      -- The ball comes. Go to the place where it crosses the net.
      if (s.service && !b.serves) || ball.x ≤ 0 || 0 ≤ v.x then none else some (b,(ball.y+v.y*ball.x/(-v.x) : Int))
    else (s.path.back?).bind fun e =>
      -- Stand between the ball and the middle of the own half.
      let p := e.at_.seen first
      if p.x ≤ 0 then none else some (b,(p.y*(r.field.long/2 : Nat)/(p.x+(r.field.long/2 : Nat)) : Int))
  | _ => none

/-- The players who go to a rival with the ball or to the place of the next hard ball. -/
private def Rules.pressers (r : Rules) (s : State) (t : Tactic) (first : Bool) (rival : Option Man) (wall : Option (Block × Int)) : List Nat :=
  let near (who : Nat → Option Nat) : List Nat := ((((List.range s.men.size).filterMap fun k => (who k).map (·,k)).mergeSort fun a b => a.1 ≤ b.1).take t.press).map (·.2)
  match wall,rival with
  | some (_,y),_ => near fun k => let m := s.men[k]!; if m.first = first && m.able then some ((r.spot t m.slot false {}).far ⟨0,y⟩) else none
  | none,some h => if (t.block : Int)*2*r.field.long/1000-r.field.long < (s.ball.at_.seen first).x then [] else
    near fun k => let m := s.men[k]!; if m.first = first && m.able && (!r.keeper || m.slot != 0) then some (m.at_.far h.at_) else none
  | none,none => []

/-- The place of a player who neither chases nor presses. In attack it looks for a free place near its spot. In defense it stands between an opponent and the own goal. -/
private def Rules.standAt (r : Rules) (s : State) (t : Tactic) (foes : Array Man) (m : Man) (attack : Bool) (ball : Spot) (line : Int) : Spot := Id.run do
  let mut p := r.spot t m.slot attack ball
  if r.field.net.isNone then
    if attack then
      -- Look for a free place near the spot.
      let step : Int := r.field.wide/6
      let mut free := 0
      let mut best := p
      for (x,y) in [((0:Int),(0:Int)),(0,step),(0,-step),(step,0)] do
        let q := r.field.clamp (p.add ⟨x,y⟩)
        let d := foes.foldl (fun n f => min n (f.at_.far q)) (2*r.odds.near)
        if free+r.odds.near/4 < d then
          free := d
          best := q
      p := ⟨min best.x line,best.y⟩
    else
      -- Stand between the nearest opponent and the own goal.
      let f := foes.foldl (init := (none : Option (Spot × Nat))) fun b f => if r.keeper && f.slot = 0 then b else let d := f.at_.far p; if b.all (d < ·.2) then some (f.at_,d) else b
      if let some (q,_) := f then p := p.mix (q.mix ⟨-r.field.long,0⟩ 100) t.mark
    if s.halt.any fun h => h.why matches .start | .scored then p := ⟨min p.x (-500),p.y⟩
  return p

/-- The nearest opponent whom the rules allow to hit. A player runs through this place. -/
private def quarry? (c : Contact) (t : Tactic) (foes : Array Man) (first : Bool) (ball at_ : Spot) : Option Spot :=
  (foes.foldl (init := (none : Option (Spot × Nat))) fun b f =>
    let d := f.at_.far at_
    if t.hunt < d || c.clean.any (· < f.at_.far ball) then b else if b.all (d < ·.2) then some (f.at_.add (f.vel.seen first),d) else b).map (·.1)

/-- The aims of all players of a side without the ball. Only places, speeds and the course of the ball count. -/
def Rules.orders (r : Rules) (s : State) (t : Tactic) (first : Bool) : Array Man := Id.run do
  let ball := s.ball.at_.seen first
  let mut men := s.men
  let foes := men.foldl (init := #[]) fun (out : Array Man) m => if m.first = first || !m.here then out else out.push {m with at_ := m.at_.seen first}
  let attack := match s.halt with | some h => h.first = first | none => s.owner == some first
  let chase := r.chaser s first
  let holder := s.holder.bind fun k => men[k]?
  let rival := holder.filter (·.first != first)
  let block := r.wall s first
  let press := r.pressers s t first rival block
  let line := if r.offside && attack then offsideAt foes ball.x-300 else 1000000000
  for k in [0:men.size] do
    let m := men[k]!
    if m.first = first && m.here && s.holder != some k then
      let at_ := m.at_.seen first
      let mut aim : Spot := {}
      let mut fast := false
      if chase.any (·.1 = k) then
        aim := (chase.map (·.2.2)).getD {}
        fast := true
      else if let (some (b,y),true) := (block,press.contains k) then
        -- The second player stands beside the first one.
        let n : Int := press.idxOf k
        let side : Int := if 0 < y then -1 else 1
        aim := (⟨-(b.near/2 : Nat),y+side*n*m.pro.reach⟩ : Spot).seen first
        fast := true
      else if press.contains k then
        let h := holder.getD default
        let goal : Spot := ⟨-r.field.long,0⟩
        let p := (h.at_.add (h.vel.scale 3000)).seen first
        aim := if r.contact.isSome && at_.far p ≤ t.hunt then (p.add ((p.sub at_).sized 3000)).seen first else (p.add ((goal.sub p).capped (m.pro.reach/2))).seen first
        fast := true
      else if r.keeper && m.slot = 0 then
        let goal : Spot := ⟨-r.field.long,0⟩
        let out := ball.sub goal
        aim := (goal.add (out.capped (min (out.size/7) (r.field.long/8)))).seen first
        fast := s.owner != some first
      else
        let p := r.standAt s t foes m attack ball line
        aim := p.seen first
        fast := t.sprint < m.fresh && 3*m.pro.reach < p.far at_
        if let some c := r.contact then
          if 0 < t.hunt && !attack && s.halt.isNone then
            if let some q := quarry? c t foes first ball at_ then
              aim := (q.add ((q.sub at_).sized 3000)).seen first
              fast := true
        -- A tired player takes energy on the way.
        if m.fresh < 350 && !(r.field.pads.isEmpty) then
          let pad := (r.field.pads.zip s.pads).foldl (init := (none : Option (Spot × Nat))) fun b (q,n) => let d := q.at_.far m.at_; if n = 0 && b.all (d < ·.2) then some (q.at_,d) else b
          if let some (q,_) := pad then aim := q
      men := men.modify k fun m => {m with aim := aim,fast := fast}
  return men

end Gamelib.Pitch
