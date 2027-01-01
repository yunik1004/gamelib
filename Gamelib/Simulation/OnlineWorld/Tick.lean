import Gamelib.Simulation.OnlineWorld.Raid

/-! One tick of a group battle: conditions, the acts of the players in the order of the group, the enemies, and then the zones that end now. -/

namespace Gamelib.OnlineWorld
open FlatGround (Point)

/-- The start of a battle. The group stands in rows around `start`. -/
def Raid.begin_ (r : @& Raid) (f : @& Fight) (team : Array Seat) (dice : Lab.Dice) : Battle :=
  let heroes := team.mapIdx fun i s =>
    let c := r.classes[s.cls]!
    let most := c.health*r.body s.gear/100
    let (x,y) := FlatGround.heading (1370*i) (60+25*i)
    {cls := s.cls, role := c.role, most, power := r.power s.gear, habits := s.habits, at_ := f.ground.clamp (f.start.1+x) (f.start.2+y) 40, health := most, pool := c.pool
     ready := .replicate c.skills.size 0 : Hero}
  let foes := f.foes.toArray.zipIdx.filterMap fun (n,i) => (r.kinds.findIdx? (·.name == n)).map fun k =>
    let kind := r.kinds[k]!
    let side : Int := (if i%2 = 0 then 1 else -1)*(200*((i+1)/2) : Nat)
    {kind := k, most := kind.health, at_ := (f.lair.1,f.lair.2+side), face := 1800, health := kind.health, threat := .replicate team.size 0, next := kind.moves.map (·.first) : Foe}
  {heroes, foes, raises := f.raises, dice}

namespace Battle

/-- Take health from a player. The armor of the class and the conditions count. -/
def hurt (r : @& Raid) (b : Battle) (i n : Nat) (cause : String) (bare : Bool := false) : Battle :=
  let h := b.heroes[i]!
  if !h.alive then b else
  let n := if bare then n else Condition.over h.states (·.takes) (n*(r.classes[h.cls]!).armor/100)
  if n < h.health then {b with heroes := b.heroes.modify i fun h => {h with health := h.health-n}} else
  {b with heroes := b.heroes.modify i (fun h => {h with health := 0, states := [], casting := none, falls := h.falls+1})
          foes := b.foes.map fun e => {e with threat := e.threat.set! i 0, target := if e.target == some i then none else e.target},
          falls := b.falls.push ⟨i,b.now,cause⟩}

/-- Take health from an enemy. -/
def strike (r : @& Raid) (b : Battle) (i j n threat : Nat) : Battle :=
  let e := b.foes[j]!
  if !e.alive then b else
  let n := min e.health (Condition.over e.states (·.takes) (n*(r.kinds[e.kind]!).armor/100))
  let more := n*threat*(r.classes[(b.heroes[i]!).cls]!).threat/10000
  {b with foes := b.foes.modify j (fun e => {e with health := e.health-n, threat := e.threat.modify i (·+more)}), heroes := b.heroes.modify i fun h => {h with dealt := h.dealt+n}}

/-- Give health to a friend. Half of what the friend needed counts as threat for each enemy. -/
def mend (r : @& Raid) (b : Battle) (i t n threat : Nat) : Battle :=
  let h := b.heroes[t]!
  if !h.alive then b else
  let n := min n (h.most-h.health)
  let more := n*threat*(r.classes[(b.heroes[i]!).cls]!).threat/20000
  let b := {b with heroes := (b.heroes.modify t fun h => {h with health := h.health+n}).modify i fun h => {h with healed := h.healed+n}}
  if more = 0 then b else {b with foes := b.foes.map fun e => if e.alive && e.target.isSome then {e with threat := e.threat.modify i (·+more)} else e}

/-- A condition of a player with the power of the gear in its pulse. A pulse of one player does not end the pulse of another one. -/
def given (h : Hero) (i : Nat) (c : Condition) : Condition := if c.pulse = 0 then c else {c with name := s!"{c.name} {i}", pulse := c.pulse*h.power/100}

/-- The effect of a skill. The caller has checked the reach and the cost. -/
def effect (r : @& Raid) (b : Battle) (i : Nat) (s : Skill) (t : Nat) : Battle := Id.run do
  let h := b.heroes[i]!
  let (roll,dice) := b.dice.roll 11
  let scale (n : Nat) := Condition.over h.states (·.deals) (n*h.power*(95+roll)/10000)
  let mut b := {b with dice}
  match s.aim with
  | .foe =>
    let some e := b.foes[t]? | return b
    for j in [0:b.foes.size] do
      let o := b.foes[j]!
      if o.alive && (j = t || s.splash != 0 && Point.far e.at_ o.at_ ≤ s.splash) then
        if s.harm != 0 then b := b.strike r i j (scale s.harm) s.threat
        if let some c := s.gives then b := {b with foes := b.foes.modify j fun o => {o with states := Condition.add o.states (given h i c) i}}
        if s.taunts then b := {b with foes := b.foes.modify j fun o => {o with target := some i, threat := o.threat.set! i (o.threat.foldl max 0*r.pull/100+1)}}
    if s.stops then b := {b with zones := b.zones.filter fun z => !(z.foe = t && z.burns.isNone && ((r.kinds[e.kind]!).moves[z.move]!).stops)}
  | .friend | .self | .friends =>
    let mid := h.at_
    for j in [0:b.heroes.size] do
      let o := b.heroes[j]!
      if o.alive && (match s.aim with | .self => j = i | .friend => j = t | _ => Point.far mid o.at_ ≤ s.splash) then
        if s.heal != 0 then b := b.mend r i j (scale s.heal) s.threat
        if let some c := s.gives then b := {b with heroes := b.heroes.modify j fun o => {o with states := Condition.add o.states (given h i c) i}}
  | .fallen =>
    if b.raises != 0 && (b.heroes[t]?).any (!·.alive) then
      b := {b with raises := b.raises-1, heroes := b.heroes.modify t fun o => {o with health := max 1 (o.most*s.raises/100), at_ := h.at_, busy := b.now+r.second}}
  return b

/-- A target for this skill that is near enough. -/
def allows (b : @& Battle) (i : Nat) (s : Skill) (t : Nat) : Bool :=
  let h := b.heroes[i]!
  match s.aim with
  | .foe => (b.foes[t]?).any fun e => e.alive && Point.far h.at_ e.at_ ≤ s.reach
  | .friend => (b.heroes[t]?).any fun o => o.alive && Point.far h.at_ o.at_ ≤ s.reach
  | .fallen => b.raises != 0 && (b.heroes[t]?).any fun o => !o.alive && Point.far h.at_ o.at_ ≤ s.reach
  | .self | .friends => true

/-- The act of one player. An act against the rules does nothing. -/
def act (r : @& Raid) (f : @& Fight) (b : Battle) (i : Nat) (a : Act) : Battle := Id.run do
  let h := b.heroes[i]!
  let c := r.classes[h.cls]!
  if Condition.held h.states then return {b with heroes := b.heroes.modify i fun h => {h with casting := none}}
  let mut b := b
  let mut moved := false
  if let some p := a.go then
    let step := FlatGround.part c.speed (Condition.over h.states (·.speed) 100)
    let (dx,dy) := (p.1-h.at_.1,p.2-h.at_.2)
    let (dx,dy) := if FlatGround.square dx dy ≤ step*step then (dx,dy) else FlatGround.scaled dx dy step
    if dx != 0 || dy != 0 then
      let q := f.ground.walk h.at_.1 h.at_.2 dx dy 40
      if q != h.at_ then
        moved := true
        b := {b with heroes := b.heroes.modify i fun h => {h with at_ := q, casting := none}}
  let h := b.heroes[i]!
  if let some (k,t,done) := h.casting then
    if b.now < done then return b
    let s := c.skills[k]!
    b := {b with heroes := b.heroes.modify i fun h => {h with casting := none}}
    if h.pool < s.cost || !b.allows i s t then return b
    b := {b with heroes := b.heroes.modify i fun h => {h with pool := h.pool-s.cost, ready := h.ready.set! k (b.now+s.rest), busy := b.now}}
    return b.effect r i s t
  let some (k,t) := a.use | return b
  let some s := c.skills[k]? | return b
  if b.now < h.busy || b.now < h.ready[k]! || h.pool < s.cost || !b.allows i s t || (s.cast != 0 && moved) then return b
  let hold := s.hold*100/max 1 (Condition.over h.states (·.pace) 100)+a.late
  if s.cast != 0 then return {b with heroes := b.heroes.modify i fun h => {h with casting := some (k,t,b.now+s.cast), busy := b.now+hold}}
  b := {b with heroes := b.heroes.modify i fun h => {h with pool := h.pool-s.cost, ready := h.ready.set! k (b.now+s.rest), busy := b.now+hold}}
  return b.effect r i s t

/-- Conditions of all bodies: pulses, and then one tick less. Mana comes back in each second. -/
private def wear (r : @& Raid) (b : Battle) : Battle := Id.run do
  let mut b := b
  let full := b.now%r.second = 0
  for i in [0:b.heroes.size] do
    let h := b.heroes[i]!
    if h.alive then
      if !h.states.isEmpty then
        for (who,n) in Condition.pulses h.states do
          b := if 0 ≤ n then b.mend r who i n.toNat 100 else b.hurt r i n.natAbs "a condition" true
        b := {b with heroes := b.heroes.modify i fun h => {h with states := Condition.next h.states}}
      if full then
        let c := r.classes[h.cls]!
        if h.pool < c.pool then b := {b with heroes := b.heroes.modify i fun h => {h with pool := min c.pool (h.pool+c.gain)}}
  for j in [0:b.foes.size] do
    let e := b.foes[j]!
    if e.alive && !e.states.isEmpty then
      for (who,n) in Condition.pulses e.states do
        if n < 0 && who < b.heroes.size then b := b.strike r who j n.natAbs 100
      b := {b with foes := b.foes.modify j fun e => {e with states := Condition.next e.states}}
  return b

/-- `n` different living players, by chance. -/
private def pick (b : @& Battle) (n : Nat) : Array Nat × Lab.Dice := Id.run do
  let mut pool := (Array.range b.heroes.size).filter fun i => (b.heroes[i]!).alive
  let mut dice := b.dice
  let mut out := #[]
  for _ in [0:min n pool.size] do
    let (k,d) := dice.roll pool.size
    dice := d
    out := out.push pool[k]!
    pool := pool.eraseIdx! k
  return (out,dice)

/-- The warning of a move. -/
private def warn (b : Battle) (j k : Nat) (m : Move) : Battle :=
  let e := b.foes[j]!
  let base : Zone := {no := b.count, foe := j, move := k, shape := m.shape, at_ := e.at_, face := e.face, radius := m.radius, width := m.width, start := b.now, ends := b.now+m.warn}
  let b := {b with foes := b.foes.modify j fun e => {e with next := e.next.set! k (b.now+max 1 m.every)}, count := b.count+max 1 m.count}
  match m.shape with
  | .mark | .carry | .share =>
    let (l,dice) := b.pick m.count
    l.zipIdx.foldl (init := {b with dice}) fun b (i,n) =>
      {b with zones := b.zones.push {base with no := base.no+n, at_ := (b.heroes[i]!).at_, on := if m.shape == .mark then none else some i}}
  | .blow => {b with zones := b.zones.push {base with on := e.target}}
  | _ => {b with zones := b.zones.push base}

/-- One tick of an enemy: phase, target, moves, walk and attack. -/
private def foeTick (r : @& Raid) (f : @& Fight) (b : Battle) (j : Nat) : Battle := Id.run do
  let e := b.foes[j]!
  if !e.alive then return b
  let kind := r.kinds[e.kind]!
  let mut b := b
  if b.now = f.limit then b := {b with foes := b.foes.modify j fun e => {e with states := Condition.add e.states f.rage 0}}
  if let some (low,c) := kind.phases[e.phase]? then
    if e.health*100 ≤ e.most*low then
      let phase := e.phase+1
      b := {b with foes := b.foes.modify j fun e => {e with phase, states := match c with | some c => Condition.add e.states c 0 | none => e.states
                                                            next := kind.moves.mapIdx fun k m => if m.phases.1 = phase then b.now+m.first else e.next[k]!}}
  -- The enemy looks for the greatest threat, and changes only for a clear one.
  let e := b.foes[j]!
  let best := e.threat.size.fold (init := (none : Option Nat)) fun i _ m =>
    if !(b.heroes[i]!).alive then m else match m with | some k => if e.threat[k]! < e.threat[i]! then some i else m | none => some i
  let some best := best | return b
  let target := match e.target with | some t => if (b.heroes[t]!).alive && e.threat[best]!*100 ≤ e.threat[t]!*r.pull then t else best | none => best
  if e.target != some target then b := {b with foes := b.foes.modify j fun e => {e with target := some target}}
  if Condition.held e.states then return b
  for k in [0:kind.moves.size] do
    let m := kind.moves[k]!
    if m.phases.1 ≤ e.phase && e.phase ≤ m.phases.2 && (b.foes[j]!).next[k]! ≤ b.now then b := b.warn j k m
  -- An enemy stands still while it warns of a slice or of a circle around it.
  if b.zones.any fun z => z.foe = j && z.burns.isNone && (z.shape == .front || z.shape == .around) then return b
  let p := (b.heroes[target]!).at_
  let (dx,dy) := (p.1-e.at_.1,p.2-e.at_.2)
  let far := FlatGround.length dx dy
  let face := FlatGround.angle dx dy
  if kind.reach < far then
    let step := FlatGround.part kind.speed (Condition.over e.states (·.speed) 100)
    let (sx,sy) := FlatGround.scaled dx dy (min step (far-kind.reach*8/10))
    let q := f.ground.walk e.at_.1 e.at_.2 sx sy kind.radius
    return {b with foes := b.foes.modify j fun e => {e with at_ := q, face}}
  b := {b with foes := b.foes.modify j fun e => {e with face}}
  if e.swing ≤ b.now then
    b := {b with foes := b.foes.modify j fun e => {e with swing := b.now+kind.every*100/max 1 (Condition.over e.states (·.pace) 100)}}
    b := b.hurt r target (Condition.over e.states (·.deals) kind.hit) kind.name
  return b

/-- The end of a warning. -/
private def burst (r : @& Raid) (b : Battle) (z : Zone) : Battle := Id.run do
  let some e := b.foes[z.foe]? | return b
  if !e.alive then return b
  let kind := r.kinds[e.kind]!
  let some m := kind.moves[z.move]? | return b
  let harm := Condition.over e.states (·.deals) m.harm
  let anchor := b.anchor z
  let hit (b : Battle) (i n : Nat) : Battle :=
    let b := b.hurt r i n m.name
    match m.gives with
    | some c => if (b.heroes[i]!).alive then {b with heroes := b.heroes.modify i fun h => {h with states := Condition.add h.states c i}} else b
    | none => b
  let mut b := b
  match m.shape with
  | .call =>
    for (n,count) in m.calls do
      if let some k := r.kinds.findIdx? (·.name == n) then
        let kind := r.kinds[k]!
        for q in [0:count] do
          let (dx,dy) := FlatGround.heading (3600*q/max 1 count+450) 500
          b := {b with foes := b.foes.push {kind := k, chief := false, most := kind.health, at_ := (e.at_.1+dx,e.at_.2+dy), health := kind.health, threat := .replicate b.heroes.size 0
                                            next := kind.moves.map (b.now+·.first)}}
  | .blow => if let some i := z.on then b := hit b i harm
  | .all => for i in [0:b.heroes.size] do b := hit b i harm
  | .share =>
    let inside := (Array.range b.heroes.size).filter fun i => (b.heroes[i]!).alive && z.hits anchor (b.heroes[i]!).at_
    for i in inside do b := hit b i (harm/max 1 inside.size)
  | _ => for i in [0:b.heroes.size] do if z.hits anchor (b.heroes[i]!).at_ then b := hit b i harm
  if let some (ticks,burns) := m.pool then
    b := {b with zones := b.zones.push {z with no := b.count, at_ := anchor.getD z.at_, on := none, shape := .mark, start := b.now, ends := b.now+ticks, burns := some burns}, count := b.count+1}
  return b

/-- One tick. `brain` gives the act of each living player. It sees the battle as it is after the acts of the players before. -/
@[specialize] def tick (r : @& Raid) (f : @& Fight) (brain : Battle → Nat → Lab.Dice → Act × Lab.Dice) (b : Battle) : Battle := Id.run do
  let mut b := b.wear r
  for i in [0:b.heroes.size] do
    if (b.heroes[i]!).alive then
      let (a,dice) := brain b i b.dice
      b := {b with dice}.act r f i a
  for j in [0:b.foes.size] do b := b.foeTick r f j
  let now := b.now
  if !b.zones.isEmpty then
    let ends := b.zones.filter fun z => z.ends ≤ now && z.burns.isNone
    b := {b with zones := b.zones.filter fun z => now < z.ends}
    for z in ends do b := b.burst r z
    if now%r.second = 0 then
      for z in b.zones do
        if let some n := z.burns then
          let name := (((r.kinds[(b.foes[z.foe]!).kind]!).moves[z.move]?).map (·.name)).getD ""
          for i in [0:b.heroes.size] do if (b.heroes[i]!).alive && z.hits none (b.heroes[i]!).at_ then b := b.hurt r i n name
  return {b with now := now+1}

def won (b : @& Battle) : Bool := b.foes.all fun e => !e.chief || !e.alive
def lost (b : @& Battle) : Bool := b.heroes.all (!·.alive)
/-- Percent of the health of the main enemies that is left. -/
def left (b : @& Battle) : Nat := let l := b.foes.filter (·.chief); (l.map (·.health)).sum*100/max 1 (l.map (·.most)).sum

end Battle
end Gamelib.OnlineWorld
