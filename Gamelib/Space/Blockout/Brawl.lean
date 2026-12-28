import Gamelib.Core.Decimal
import Gamelib.Space.Blockout.Brawl.Ground
import Gamelib.Space.Blockout.Brawl.Rules
import Gamelib.Verification.Balance.Lab

/-! Fights of one hero against waves of enemies in a room: announced attacks with an area, dashes with safe time, pits, traps and curses.

Lengths are meters and times are seconds. The model looks at the room from above. All places of a fight count without their height. `Brawl.ground` reads the
floor, the pits and the walls from the solids once, and all fights in the room share the result. -/

namespace Gamelib.Blockout.Brawl

open Angle (radians)

/-- The ground of the room, from its start and from the places of all enemies. Compute it once for many fights.
Floor that nobody can reach from these places is missing. So compute the ground again after a fighter moves to another island. -/
def ground (b : Brawl) : Ground := survey b.level (b.start :: b.waves.flatMap fun w => w.foes.map (·.2)) b.radius

/-! ## Checks before a fight -/

inductive Issue where
  /-- The start has no floor below it. -/
  | noStart
  | noWave
  /-- An enemy starts at a place without a floor. -/
  | noFloor (foe : String)
  /-- An enemy whose strikes all need a way over the ground has none. -/
  | noWay (foe : String)
  /-- The attack hits the target sooner than `react` after its start. Nobody can answer it. -/
  | sudden (foe strike : String)
  /-- An enemy starts nearer to the start of the player than `gap`. -/
  | close (foe : String)
  /-- A trap warns for a shorter time than `react`, or for longer than its period. -/
  | trap (name : String)
  /-- An enemy without a strike or a number that must be greater than zero. -/
  | invalid (name : String)
  deriving Repr, BEq, DecidableEq

/-- List the problems of a room that no fight needs to find. Only the first wave counts for `gap`. -/
def issues (b : Brawl) (g : Ground) (react : Float := 0.3) (gap : Float := 4) : List Issue :=
  let foes := b.waves.flatMap (·.foes)
  let kinds := foes.map (·.1)
  let names (l : List Enemy) := (l.map (·.name)).eraseDups
  let strikes (f : Enemy) := f.strikes ++ f.phases.flatMap (·.2)
  let far (s : Strike) : Bool := match s.area with | .shot .. => true | .blast .. => true | _ => false
  (if g.floor b.start then [] else [.noStart]) ++
  (if foes.isEmpty || b.waves.any (·.foes.isEmpty) then [.noWave] else []) ++
  (names ((foes.filter fun (_,p) => !g.floor p).map (·.1))).map .noFloor ++
  (names ((foes.filter fun (f,p) => g.floor p && !(strikes f).any far && g.cell p != g.cell b.start && (g.next? p b.start).isNone).map (·.1))).map .noWay ++
  ((kinds.flatMap fun f => (strikes f).filterMap fun s => if s.windup < react then some (Issue.sudden f.name s.name) else none).eraseDups) ++
  (names (((b.waves.take 1).flatMap (·.foes)).filterMap fun (f,p) => if (p - b.start).flat.length < gap then some f else none)).map .close ++
  (b.traps.filterMap fun t => if t.warn < react || t.every < t.warn || !(0 < t.every) then some (.trap t.name) else none) ++
  (names (kinds.filter fun f => (strikes f).isEmpty || !(0 < f.health) || !(0 < f.speed) || f.phases.any (·.2.isEmpty))).map .invalid

/-- Seconds that the player has to leave the area of an attack after its aim is fixed and after the reaction, minus the seconds that the player needs for it on foot. The player
stands at the worst place. A negative number means that this attack needs a dash. `none` stands for missiles. -/
def Strike.slack (s : Strike) (speed react : Float) (radius : Float := 0.35) : Option Float :=
  -- A ring has no aim, so the time runs from the start of the attack.
  let locked := if s.area matches .ring _ then s.windup else min s.locks s.windup
  let away := match s.area with
    | .arc reach degrees => some (if degrees < 180 then min reach (reach*(radians (degrees/2)).sin) else reach)
    | .ring r => some r
    | .blast _ r => some r
    | .line length width _ => some (min length (width/2))
    | .shot .. => none
  away.map fun d => min locked (s.windup - react) - (d + radius)/speed

/-! ## Fight -/

/-- A curse, its stacks and its end. -/
private abbrev Curses := List (Curse × Nat × Float)

private def total (l : Curses) (f : Curse → Float) : Float := l.foldl (fun s (c,n,_) => s + n.real*f c) 0
private def curse (l : Curses) (now : Float) (c : Curse) : Curses :=
  let n := ((l.find? (·.1.name == c.name)).map (·.2.1)).getD 0
  (c,min (max 1 c.most) (n+1),now + c.lasts) :: l.filter (·.1.name != c.name)

private inductive Mood where
  | free
  /-- The attack, the time until the hit, the aim and the time at which the player sees it. -/
  | windup (strike : Strike) (left : Float) (aim : Vec) (seen : Option Float)
  | rest (left : Float)
  deriving Inhabited

private structure Beast where
  foe : Enemy
  at_ : Vec
  health : Float
  shell : Float
  wakes : Float
  mood : Mood := .free
  phase : Nat := 0
  ready : Array Float
  curses : Curses := []
  deriving Inhabited

private structure Missile where
  at_ : Vec
  velocity : Vec
  left : Float
  strike : Strike
  /-- The factor from the state of the shooter. -/
  factor : Float
  enemy : Bool
  source : String
  /-- The time at which the player sees the missile. -/
  seen : Option Float := none
  deriving Inhabited

private def add (l : List (String × Float)) (name : String) (x : Float) : List (String × Float) :=
  if l.any (·.1 == name) then l.map fun (n,y) => if n == name then (n,y+x) else (n,y) else (name,x) :: l

/-- The enemies of a wave that starts now, each at its place or some random steps away. -/
private def arrival (b : Brawl) (g : Ground) (w : Wave) (now : Float) (dice : Lab.Dice) : Array Beast × Lab.Dice := Id.run do
  let mut pack := #[]
  let mut dice := dice
  for (foe,p) in w.foes do
    let mut p := p.flat
    for _ in [0:b.scatter] do
      let (k,d) := dice.roll 5
      dice := d
      let q := p + (#[⟨1,0,0⟩,⟨-1,0,0⟩,⟨0,1,0⟩,⟨0,-1,0⟩].getD k {})
      if g.floor q then p := q
    let first := (foe.strikes.map fun s => now + b.arrive + s.first).toArray
    pack := pack.push {foe,at_ := p,health := foe.health,shell := foe.shell,wakes := now + b.arrive,ready := first}
  return (pack,dice)

private def Enemy.moves (f : Enemy) (phase : Nat) : List Strike :=
  if phase = 0 then f.strikes else ((f.phases[phase-1]?).map (·.2)).getD f.strikes

/-- The missiles of a shot from `p` to the aim. -/
private def salvo (s : Strike) (p aim : Vec) (factor : Float) (enemy : Bool) (seen : Option Float) : Array Missile :=
  match s.area with
  | .shot range speed count spread =>
    let e := (aim - p).flat.unitOr ⟨1,0,0⟩ 1e-6
    (Array.range count).map fun i =>
      let turn := (i.real - (count.real-1)/2)*spread
      {at_ := p,velocity := (Vec.veer e turn).scale speed,left := range/(max 0.1 speed),strike := s,factor,enemy,source := s.name,seen}
  | _ => #[]

/-- The side step of a hero at `p` out of the way of a missile that the player sees and that arrives within 0.35 seconds. -/
private def Missile.aside? (m : Missile) (p : Vec) (now : Float) : Option Vec :=
  if !m.enemy || !m.seen.any (· ≤ now) then none else
    let d := p - m.at_
    let e := m.velocity.unit
    let along := d.dot e
    let side := d - e.scale along
    if 0 < along && along < 0.35*m.velocity.length + 0.5 && side.length < 0.9 then some (side.unitOr ⟨-e.y,e.x,0⟩ 0.05) else none

/-- The area of a trap: a line along the longer side of its zone, with its start and its aim. -/
private def Trap.line (t : Trap) : Area × Vec × Vec :=
  let (x,y) := (t.zone.size.x,t.zone.size.y)
  let c := t.zone.at_.flat
  let half : Vec := if x < y then ⟨0,y/2,0⟩ else ⟨x/2,0,0⟩
  (.line (max x y) (min x y),c - half,c + half)

/-- The enemies that a strike of the hero hits, each with its share of the damage. `only` is the target of a missile. A chain goes on to the nearest enemy that it has not hit. -/
private def victims (g : Ground) (pack : Array Beast) (now : Float) (s : Strike) (from_ aim : Vec) (only : Option Nat) : Array (Nat × Float) := Id.run do
  let mut struck : Array (Nat × Float) := #[]
  match only with
  | some i => struck := #[(i,1)]
  | none =>
    for i in [0:pack.size] do
      if let some e := pack[i]? then
        if e.wakes ≤ now && s.area.covers from_ aim e.at_ e.foe.radius && g.sees from_ e.at_ then struck := struck.push (i,1)
  if 0 < s.chain then
    if let some (i,_) := struck[0]? then
      let mut last := ((pack[i]?).map (·.at_)).getD from_
      for _ in [0:s.chain] do
        let mut best : Option (Nat × Float) := none
        for j in [0:pack.size] do
          if let some e := pack[j]? then
            let d := (e.at_ - last).flat.length
            if e.wakes ≤ now && d ≤ 5 && !struck.any (·.1 == j) && best.all (d < ·.2) then best := some (j,d)
        if let some (j,_) := best then
          struck := struck.push (j,0.5)
          last := ((pack[j]?).map (·.at_)).getD last
  return struck

/-- Move enemies apart that stand in each other. -/
private def apart (g : Ground) (pack : Array Beast) : Array Beast := Id.run do
  let mut pack := pack
  for i in [0:pack.size] do
    for j in [i+1:pack.size] do
      let (some x,some y) := (pack[i]?,pack[j]?) | continue
      let d := (y.at_ - x.at_).flat
      if d.length < x.foe.radius + y.foe.radius then
        let e := d.unitOr ⟨1,0,0⟩
        let (p,q) := (x.at_ - e.scale 0.1,y.at_ + e.scale 0.1)
        if !x.foe.steady && g.floor p then pack := pack.set! i {x with at_ := p}
        if !y.foe.steady && g.floor q then pack := pack.set! j {y with at_ := q}
  return pack

/-! ## State of play -/

/-- Everything that stays the same during a fight. -/
private structure Arena where
  b : Brawl
  ground : Ground
  hero : Hero
  strikes : Array Strike
  pilot : Pilot
  traps : Array Trap

/-- Seconds of one tick. -/
private def dt : Float := 0.05

/-- A fight while it runs. -/
private structure Game where
  dice : Lab.Dice
  out : Fight
  life : Float
  at_ : Vec
  /-- The time at which each strike of the hero is ready again. -/
  ready : Array Float
  curses : Curses := []
  /-- Nothing hurts the hero until this time. -/
  safe : Float := 0
  charges : Nat
  refill : Float := 0
  /-- A dash in progress: its velocity and its time. -/
  dash : Option (Vec × Float) := none
  mood : Mood := .free
  pack : Array Beast := #[]
  missiles : Array Missile := #[]
  waves : List Wave
  /-- The start of the next wave. -/
  next : Option Float := none
  /-- The next time of each trap. -/
  armed : Array Float
  /-- Hits of the hero in this tick: the strike, its start, its aim and a target of a missile. -/
  hits : Array (Strike × Vec × Vec × Option Nat) := #[]
  /-- Hits on the hero in this tick: the source, the strike and the factor of its damage. -/
  wounds : Array (String × Strike × Float) := #[]

variable (r : @& Arena) (now : Float)

namespace Game
/-- The share of the damage that the curses leave to the hero. -/
private def power (x : Game) : Float := max 0.2 (1 - total x.curses (·.weak))
/-- Meters that the hero walks in one tick. -/
private def pace (x : Game) (hero : Hero) : Float := hero.speed*max 0.2 (1 - total x.curses (·.slow))
@[inline] private def save (x : Game) (i : Nat) (e : Beast) : Game := {x with pack := x.pack.set! i e}
@[inline] private def wound (x : Game) (source : String) (s : Strike) (factor : Float) : Game := {x with wounds := x.wounds.push (source,s,factor)}
end Game

/-! ## The hero -/

/-- The next wave comes `pause` seconds after enough enemies are gone. -/
private def wave (x : Game) : Game :=
  match x.waves with
  | w :: rest =>
    if w.after < x.pack.size then x else
    let start := x.next.getD (now + w.pause)
    if now < start then {x with next := some start} else
    let (more,dice) := arrival r.b r.ground w now x.dice
    {x with pack := x.pack ++ more,dice,waves := rest,next := none}
  | [] => x

/-- Curses end, and charges of the dash return. -/
private def refresh (x : Game) : Game :=
  let x := {x with curses := x.curses.filter (now < ·.2.2)}
  if r.hero.dash.charges ≤ x.charges then x else
  let refill := x.refill - dt
  if refill ≤ 0 then {x with charges := x.charges+1,refill := r.hero.dash.refill} else {x with refill}

/-- The areas that the player sees, each with its start, its aim and the time until the hit. -/
private def dangers (x : Game) : Array (Area × Vec × Vec × Float) := Id.run do
  let mut out := #[]
  for e in x.pack do
    if let .windup s left aim (some seen) := e.mood then
      if seen ≤ now then out := out.push (s.area,e.at_,aim,left)
  for i in [0:r.traps.size] do
    if let some t := r.traps[i]? then
      let left := x.armed.getD i 0 - now
      if left ≤ t.warn - r.pilot.react then
        let (area,from_,aim) := t.line
        out := out.push (area,from_,aim,left)
  return out

/-- The time until the first hit at a place, or a billion seconds without a danger. -/
private def risk (dangers : Array (Area × Vec × Vec × Float)) (p : Vec) : Float :=
  dangers.foldl (init := 1e9) fun m (a,from_,aim,left) => if left < m && a.covers from_ aim p 0.5 then left else m

/-- The end of a dash out of the danger. Prefer a place outside all areas and far from the enemies. -/
private def escape? (seen : Array (Area × Vec × Vec × Float)) (x : Game) : Option Vec :=
  let score (d : Vec) : Float :=
    let p := r.ground.leap x.at_ d r.hero.dash.length
    (if 1e8 < risk seen p then 100 else 0) + x.pack.foldl (init := 6) fun m e => min m (e.at_ - p).length
  let best := Vec.compass.foldl (init := (none : Option (Vec × Float))) fun best d =>
    let s := score d
    if best.all (·.2 < s) then some (d,s) else best
  best.map fun (d,_) => r.ground.leap x.at_ d r.hero.dash.length

/-- The answer of the hero to a danger: a direction to walk, or the end of a dash. The hero walks out of an area if the time is enough and the hands are free.
Otherwise the dash starts so late that its safe time covers the hit. -/
private def dodge (seen : Array (Area × Vec × Vec × Float)) (x : Game) : Option Vec × Option Vec := Id.run do
  let free := x.mood matches .free
  let left := risk seen x.at_
  let mut walk := none
  if left < 1e8 then
    let flee := Vec.compass.find? fun d => 1e8 < risk seen (r.ground.slide x.at_ d (x.pace r.hero*max dt (left-dt)))
    if flee.isSome && free then walk := flee
    else if left ≤ max dt (r.hero.dash.safe - 2*dt) && 0 < x.charges then return (none,escape? r seen x)
  -- The last missile on its way to the hero counts.
  if let some side := x.missiles.foldl (init := none) fun side m => m.aside? x.at_ now <|> side then
    if 0 < x.charges then return (walk,some (r.ground.leap x.at_ side r.hero.dash.length)) else if free then walk := some side
  return (walk,none)

/-- Attack the nearest enemy or go to it. An enemy in sight comes first. The answer also holds the end of a dash over a pit without a way around. -/
private def hunt (seen : Array (Area × Vec × Vec × Float)) (x : Game) : Game × Option Vec := Id.run do
  let g := r.ground
  let mut target : Option (Vec × Float × Bool) := none
  for e in x.pack do
    if e.wakes ≤ now then
      let d := (e.at_ - x.at_).flat.length
      let s := g.sees x.at_ e.at_
      if target.all fun (_,far,seen) => (s && !seen) || (s == seen && d < far) then target := some (e.at_,d,s)
  let some (aim,d,sees) := target | return (x,none)
  let i? := (List.range r.strikes.size).find? fun i => (r.strikes[i]?).any fun s => sees && x.ready.getD i 0 ≤ now && d ≤ s.area.range
  if let some (i,s) := i?.bind fun i => (r.strikes[i]?).map (i,·) then
    return ({x with ready := x.ready.set! i (now + s.every),mood := .windup s s.windup aim none},none)
  if d ≤ 1 then return (x,none)
  -- Go nearer, but do not walk into a danger.
  let to := match g.next? x.at_ aim with | some q => q - x.at_ | none => aim - x.at_
  let q := g.step x.at_ to (x.pace r.hero*dt)
  let x := if 1e8 < risk seen q then {x with at_ := q} else x
  if (g.next? x.at_ aim).isNone && 0 < x.charges then
    let to := g.leap x.at_ (aim - x.at_) (min d r.hero.dash.length)
    if (aim - to).flat.length + 1.5 < d then return (x,some to)
  return (x,none)

/-- Finish a strike of the hero: send its missiles or hit its area. -/
private def release (s : Strike) (aim : Vec) (x : Game) : Game :=
  let x := if s.area matches .shot .. then {x with missiles := x.missiles ++ salvo s x.at_ aim x.power false none}
    else {x with hits := x.hits.push (s,x.at_,aim,none)}
  let at_ := match s.area with | .line length _ true => r.ground.slide x.at_ (aim - x.at_) length | _ => x.at_
  {x with at_,mood := .rest (s.recover + r.pilot.pause)}

/-- Start a dash to `to`. Its strike hits at once. -/
private def startDash (to : Vec) (x : Game) : Game :=
  let d := r.hero.dash
  let time := max dt d.time
  {x with
    dash := some ((to - x.at_).scale (1/time),time)
    refill := if x.charges = d.charges then d.refill else x.refill
    charges := x.charges-1, safe := now + d.safe, mood := .free
    out := {x.out with dashes := x.out.dashes+1}
    hits := match d.strike with | some s => x.hits.push (s,x.at_,to,none) | none => x.hits}

/-- The hero dashes on, dodges, goes on with a strike or looks for an enemy. The path of a dash can cross a pit, because its end is a place on the floor. -/
private def act (x : Game) : Game :=
  if let some (v,left) := x.dash then {x with at_ := x.at_ + v.scale (min dt left),dash := if left ≤ dt then none else some (v,left-dt)} else
  let seen := dangers r now x
  let (walk,leap) := dodge r now seen x
  let (x,leap) := if leap.isSome then (x,leap) else
    match x.mood with
    | .windup s left aim _ => (if left ≤ dt then release r s aim x else {x with mood := .windup s (left-dt) aim none},none)
    | .rest left => ({x with mood := if left ≤ dt then .free else .rest (left-dt)},none)
    | .free => match walk with
      | some d => ({x with at_ := r.ground.step x.at_ d (x.pace r.hero*dt)},none)
      | none => hunt r now seen x
  match leap with
  | some to => startDash r now to x
  | none => x

/-- Missiles fly on. A missile hits the first opponent near its way, and a wall stops it. -/
private def fly (x : Game) : Game := Id.run do
  let mut flying := #[]
  let mut x := x
  for m in x.missiles do
    let to := m.at_ + m.velocity.scale dt
    if m.left ≤ 0 || r.ground.wall to then continue
    -- The nearest distance between the way of the missile and a body.
    let near (p : Vec) : Float :=
      let d := to - m.at_
      let k := max 0 (min 1 ((p - m.at_).flat.dot d/(max 1e-9 (d.dot d))))
      (m.at_ + d.scale k - p).flat.length
    if m.enemy then
      if near x.at_ < 0.5 then x := x.wound m.source m.strike m.factor
      else flying := flying.push {m with at_ := to,left := m.left-dt}
    else match x.pack.findIdx? fun e => e.wakes ≤ now && near e.at_ < 0.2 + e.foe.radius with
      | some i => x := {x with hits := x.hits.push ({m.strike with damage := m.strike.damage*m.factor/x.power},m.at_,to,some i)}
      | none => flying := flying.push {m with at_ := to,left := m.left-dt}
  return {x with missiles := flying}

/-- A strike of the hero hits enemy `i` with a share of its damage. A push and a stagger do not move a steady enemy or a shell. Damage breaks the shell first. -/
private def hit (s : Strike) (from_ aim : Vec) (i : Nat) (share : Float) (x : Game) : Game := Id.run do
  let some e := x.pack[i]? | return x
  let mut x := x
  let mut e := e
  let mut big := false
  if s.crit != 0 then
    let (yes,dice) := x.dice.chance s.crit
    big := yes
    x := {x with dice}
  let factor := s.against.foldl (fun f (name,k) => if e.curses.any (·.1.name == name) then f*k else f) 1
  let mut harm := s.damage*share*factor*x.power*(if big then 3 else 1)*(1 + total e.curses (·.soft))
  let firm := e.foe.steady || 0 < e.shell
  if 0 < s.push && !firm then
    let away := if s.area matches .blast .. then e.at_ - aim else e.at_ - from_
    let (p,wall,pit) := r.ground.shove e.at_ away s.push
    e := {e with at_ := p}
    if wall then harm := harm + r.hero.slam
    if pit then
      harm := harm + r.b.fall
      x := {x with out := {x.out with falls := x.out.falls+1}}
  if 0 < s.stagger && !firm then
    e := {e with mood := match e.mood with | .rest left => .rest (max left s.stagger) | _ => .rest s.stagger}
  let real := min harm (e.shell + e.health)
  let onShell := min e.shell harm
  e := {e with shell := e.shell - onShell,health := e.health - (harm - onShell),curses := s.curses.foldl (curse · now ·) e.curses}
  x := {x with life := min r.hero.health (x.life + real*r.hero.leech),out := {x.out with dealt := add x.out.dealt s.name real}}
  return x.save i e

/-- All strikes of the hero in this tick hit their targets. -/
private def land (x : Game) : Game := Id.run do
  let mut x := x
  for (s,from_,aim,only) in x.hits do
    for (i,share) in victims r.ground x.pack now s from_ aim only do x := hit r now s from_ aim i share x
  return x

/-! ## Enemies and traps -/

/-- An enemy burns, and it changes its strikes below a share of its health. -/
private def smolder (e : Beast) (x : Game) : Beast × Game := Id.run do
  let mut e := e
  let mut x := x
  let burn := total e.curses (·.burn)
  if 0 < burn then
    x := {x with out := {x.out with dealt := add x.out.dealt "curses" (min e.health (burn*dt))}}
    e := {e with health := e.health - burn*dt}
  -- The last phase whose share of health is reached.
  let phase := (List.range e.foe.phases.length).foldl (init := 0) fun k i =>
    if (e.foe.phases[i]?).any fun (share,_) => e.health ≤ share*e.foe.health then i+1 else k
  if phase != e.phase then
    e := {e with phase,ready := ((e.foe.moves phase).map fun s => now + s.first).toArray}
  return (e,x)

/-- The attack of an enemy comes to its end and hits the hero in its area. -/
private def attack (s : Strike) (aim : Vec) (seen : Option Float) (e : Beast) (x : Game) : Beast × Game :=
  let force := max 0.2 (1 - total e.curses (·.weak))
  let source := e.foe.name ++ ": " ++ s.name
  let x := if s.area matches .shot .. then {x with missiles := x.missiles ++ (salvo s e.at_ aim force true seen).map ({· with source})}
    else if s.area.covers e.at_ aim x.at_ && r.ground.sees e.at_ x.at_ then x.wound source s force else x
  let at_ := match s.area with | .line length _ true => r.ground.slide e.at_ (aim - e.at_) length | _ => e.at_
  ({e with at_,mood := .rest s.recover},x)

/-- An enemy starts a ready strike that reaches the hero, unless too many others prepare one. Otherwise it goes nearer or keeps its distance. -/
private def stalk (e : Beast) (x : Game) : Beast × Game :=
  let g := r.ground
  let moves := e.foe.moves e.phase
  let d := (x.at_ - e.at_).flat.length
  let sees := g.sees e.at_ x.at_
  let busy := x.pack.countP fun e => e.mood matches .windup ..
  let choice := if busy < r.b.together && sees then moves.zipIdx.find? fun (s,i) => e.ready.getD i 0 ≤ now && d ≤ 0.9*s.area.range + 0.35 else none
  if let some (s,i) := choice then
    let (notice,dice) := x.dice.chance r.pilot.notice
    let (jitter,dice) := dice.roll 31
    -- The pause between two attacks changes by up to fifteen percent, so enemies do not keep one beat.
    ({e with ready := e.ready.set! i (now + s.every*(0.85 + jitter.real/100))
             mood := .windup s s.windup x.at_ (if notice then some (now + r.pilot.react) else none)},{x with dice})
  else
    let pace := e.foe.speed*max 0.2 (1 - total e.curses (·.slow))*dt
    let least := moves.foldl (fun m s => min m (0.8*s.area.range)) 1e9
    if d < e.foe.keep then ({e with at_ := g.step e.at_ (e.at_ - x.at_) pace},x)
    else if !sees || (max least e.foe.keep) + 0.2 < d then
      let to := match g.next? e.at_ x.at_ with | some q => q - e.at_ | none => x.at_ - e.at_
      ({e with at_ := g.step e.at_ to pace},x)
    else (e,x)

/-- Everything that enemy `i` does in one tick. -/
private def enemy (i : Nat) (x : Game) : Game :=
  match x.pack[i]? with
  | none => x
  | some e =>
    if e.health ≤ 0 || now < e.wakes then x else
    let e := if e.curses.isEmpty then e else {e with curses := e.curses.filter (now < ·.2.2)}
    let (e,x) := smolder now e x
    let (e,x) := match e.mood with
      | .windup s left aim seen => if left ≤ dt then attack r s aim seen e x else ({e with mood := .windup s (left-dt) (if s.locks < left then x.at_ else aim) seen},x)
      | .rest left => ({e with mood := if left ≤ dt then .free else .rest (left-dt)},x)
      | .free => stalk r now e x
    x.save i e

/-- Traps hit everybody in their zones. -/
private def spring (x : Game) : Game := Id.run do
  let mut x := x
  for i in [0:r.traps.size] do
    let some t := r.traps[i]? | continue
    if x.armed.getD i 0 ≤ now then
      let inside (p : Vec) : Bool := (p.x - t.zone.at_.x).abs ≤ t.zone.size.x/2 && (p.y - t.zone.at_.y).abs ≤ t.zone.size.y/2
      if inside x.at_ then x := x.wound t.name {name := t.name,area := .ring 0,damage := t.damage} 1
      x := {x with armed := x.armed.set! i (now + max dt t.every)
                   pack := x.pack.map fun e => if e.wakes ≤ now && inside e.at_ then {e with health := e.health - t.damage} else e}
  return x

/-! ## Losses -/

/-- The hero burns and takes the wounds of this tick. Nothing hurts the hero in the safe time of a dash. -/
private def suffer (x : Game) : Game := Id.run do
  let mut x := x
  let burn := total x.curses (·.burn)
  if 0 < burn then x := {x with life := x.life - burn*dt,out := {x.out with lost := add x.out.lost "curses" (burn*dt)}}
  for (source,s,factor) in x.wounds do
    if now < x.safe then x := {x with out := {x.out with dodged := x.out.dodged+1}}
    else
      let harm := s.damage*factor*(1 + total x.curses (·.soft))*(1 - r.hero.armor)
      x := {x with life := x.life - harm,out := {x.out with lost := add x.out.lost source harm},curses := s.curses.foldl (curse · now ·) x.curses}
  return x

/-- Dead enemies vanish, and each one feeds the hero. -/
private def bury (x : Game) : Game :=
  let before := x.pack.size
  let x := {x with pack := x.pack.filter (0 < ·.health)}
  let killed := before - x.pack.size
  if killed = 0 then x else
  {x with out := {x.out with kills := x.out.kills + killed},life := if 0 < x.life then min r.hero.health (x.life + killed.real*r.hero.feast) else x.life}

/-- The hero stands up again after a defeat if one of the `revive` entries is left. -/
private def rise? (x : Game) : Option Game :=
  match x.out.revive with
  | more :: rest => some {x with life := min r.hero.health more,safe := now + 1,curses := [],out := {x.out with revive := rest}}
  | [] => none

/-- Play one fight. The hero starts with `health` or with the full health. The hero walks out of an area if the time is enough. Otherwise the hero dashes just before the hit.
Without a danger the hero goes to the nearest enemy and uses the first ready strike that reaches it. The player does not plan ahead, hide or lead enemies into traps. The same dice give the same fight. -/
def fight (b : Brawl) (g : Ground) (hero : Hero) (pilot : Pilot := {}) (dice : Lab.Dice := .ofSeed 1) (health : Float := hero.health) : Fight := Id.run do
  -- Use an own copy of the ground and of the enemies. Tasks that share the counters of one object wait for each other.
  let r : Arena := {b := b.scale 1 1,ground := {g with low := g.low.flat},hero,strikes := hero.strikes.toArray,pilot,traps := b.traps.toArray}
  let mut x : Game := {
    dice,out := {revive := hero.revive},life := min health hero.health,at_ := b.start.flat,ready := r.strikes.map (·.first)
    charges := hero.dash.charges,waves := r.b.waves,armed := r.traps.map (·.first)}
  for n in [0:parts (b.time/dt)] do
    let now := n.real*dt
    if x.waves.isEmpty && x.pack.isEmpty then return {x.out with won := true,health := x.life,time := now}
    x := wave r now {x with hits := #[],wounds := #[]}
    x := act r now (refresh r now x)
    x := land r now (fly r now x)
    for i in [0:x.pack.size] do x := enemy r now i x
    x := {x with pack := apart r.ground x.pack}
    x := bury r (suffer r now (spring r now x))
    if x.life ≤ 0 then
      let some y := rise? r now x | return {x.out with time := now}
      x := y
  return {x.out with health := x.life,time := b.time}

end Gamelib.Blockout.Brawl
