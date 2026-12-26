import Gamelib.Core.Spawn
import Gamelib.Space.Blockout.Fight
import Gamelib.Verification.Balance.Lab

/-! Fights of one hero against waves of enemies in a room: announced attacks with an area, dashes with safe time, pits, traps and curses.

Lengths are meters and times are seconds. The model looks at the room from above. All places of a fight count without their height. `Brawl.ground` reads the
floor, the pits and the walls from the solids once, and all fights in the room share the result. -/

namespace Gamelib.Blockout

/-! ## Rules of a fight -/

/-- The places that an attack hits. `arc` covers `degrees` in front of the fighter, and `ring` covers all sides. `blast` hits around the
place of the target, up to `range` away. `line` runs from the fighter through the aim. With `moves` the fighter runs along the line.
`shot` sends `count` missiles, which lie `spread` degrees apart. A missile hits the first opponent on its way. -/
inductive Brawl.Area where
  | arc (reach degrees : Float)
  | ring (radius : Float)
  | blast (range radius : Float)
  | line (length width : Float) (moves : Bool := false)
  | shot (range speed : Float) (count : Nat := 1) (spread : Float := 0)
  deriving Repr, BEq, Inhabited

/-- A state that a hit leaves on its target for `lasts` seconds. A new hit adds a stack, up to `most`, and starts the time again. Each stack burns
`burn` health per second, takes the share `slow` of the speed and the share `weak` of the damage that the target deals, and
adds the share `soft` to the damage that the target takes. Speed and dealt damage never fall below a fifth. -/
structure Brawl.Curse where
  name : String
  lasts : Float := 4
  most : Nat := 1
  burn : Float := 0
  slow : Float := 0
  weak : Float := 0
  soft : Float := 0
  deriving Repr, BEq, Inhabited

/-- One attack. It hits `windup` seconds after its start, and the fighter rests for `recover` seconds afterwards. It is ready again `every`
seconds after its start and first ready at `first`. An enemy turns its aim after the target until `locks` seconds before the hit. A player can leave the area in
the rest of the time.
`push` moves the target away. `stagger` stops the target and breaks its attack. `against` multiplies the damage for a target with a
curse of that name. `crit` of 100 hits deal three times the damage. A hit jumps to `chain` more enemies within five meters and deals half the damage there. -/
structure Brawl.Strike where
  name : String
  area : Area
  damage : Float
  windup : Float := 0.5
  recover : Float := 0.5
  every : Float := 0
  first : Float := 0
  locks : Float := 0.3
  push : Float := 0
  stagger : Float := 0
  curses : List Curse := []
  against : List (String × Float) := []
  crit : Nat := 0
  chain : Nat := 0
  deriving Repr, BEq, Inhabited

/-- A dash crosses pits but no walls. If it would end over a pit, it ends at the last floor before. Nothing hurts the hero during the first `safe` seconds.
Each of the `charges` returns `refill` seconds after the last one. `strike` hits at the start of the dash, without a windup. -/
structure Brawl.Dash where
  length : Float := 4
  time : Float := 0.2
  safe : Float := 0.3
  charges : Nat := 1
  refill : Float := 1
  strike : Option Strike := none
  deriving Repr, BEq, Inhabited

/-- The hero prefers the first ready strike of the list that reaches an enemy. `armor` is the share of damage that it absorbs.
`leech` is the share of dealt damage that returns as health, and `feast` is the health for each kill. An enemy that a push throws against a wall takes `slam` damage. Each entry of `revive`
is the health after one defeat. -/
structure Brawl.Hero where
  health : Float := 100
  speed : Float := 6
  strikes : List Strike
  dash : Dash := {}
  armor : Float := 0
  leech : Float := 0
  feast : Float := 0
  slam : Float := 0
  revive : List Float := []
  deriving Repr, BEq, Inhabited

/-- An enemy. While it has `shell` or if it is `steady`, nothing pushes it or stops it. Damage breaks the shell first. With `keep` it walks away from a player who
comes nearer. Below a share of its health it uses the strikes of the last matching entry of `phases`. -/
structure Brawl.Enemy where
  name : String
  health : Float
  speed : Float := 4
  strikes : List Strike
  radius : Float := 0.5
  shell : Float := 0
  steady : Bool := false
  keep : Float := 0
  phases : List (Float × List Strike) := []
  deriving Repr, BEq, Inhabited

/-- Enemies that come together. The wave starts `pause` seconds after at most `after` enemies are left of the waves before. -/
structure Brawl.Wave where
  foes : List (Brawl.Enemy × Vec)
  after : Nat := 0
  pause : Float := 0.5
  deriving Repr, Inhabited

/-- A trap in the floor. It hits everybody in its zone at `first` and then each `every` seconds, also enemies. The player sees it for `warn` seconds before. -/
structure Brawl.Trap where
  name : String
  zone : Zone
  damage : Float
  every : Float := 4
  warn : Float := 1
  first : Float := 2
  deriving Repr, BEq, Inhabited

/-- A room with its fights. At most `together` enemies prepare an attack at the same time. New enemies stand still for `arrive` seconds and nobody can hit them.
An enemy that a push throws into a pit takes `fall` damage and climbs back. Each enemy starts at a random place up to `scatter` steps of one meter from its place. A fight ends after `time`
as a defeat. The room reaches `radius` meters from the start. -/
structure Brawl where
  name : String
  level : Blockout
  start : Vec
  waves : List Brawl.Wave
  traps : List Brawl.Trap := []
  together : Nat := 3
  arrive : Float := 0.8
  fall : Float := 30
  scatter : Nat := 1
  time : Float := 120
  radius : Float := 40
  deriving Repr, Inhabited

/-- A player. The player sees `notice` of 100 attacks coming and answers `react` seconds after their start. `pause` is a wait after each own strike.
This is a rule for choices and not a model of a real person. -/
structure Brawl.Pilot where
  react : Float := 0.3
  notice : Nat := 70
  pause : Float := 0
  deriving Repr, BEq, Inhabited

/-- The result of a fight. `lost` holds the damage from each kind of attack or trap, and `dealt` the damage of each own strike. `dodged` counts the hits
during a safe time, and `falls` counts the enemies in pits. -/
structure Brawl.Fight where
  won : Bool := false
  health : Float := 0
  time : Float := 0
  kills : Nat := 0
  lost : List (String × Float) := []
  dealt : List (String × Float) := []
  dashes : Nat := 0
  dodged : Nat := 0
  falls : Nat := 0
  /-- The entries of `Hero.revive` that are left. -/
  revive : List Float := []
  deriving Repr, Inhabited

namespace Brawl

/-- The greatest distance at which the area can hit. -/
def Area.range : Area → Float
  | .arc r _ => r
  | .ring r => r
  | .blast r _ => r
  | .line l _ _ => l
  | .shot r _ _ _ => r

/-- An attack from `from_` with its aim at `aim` hits a body of this radius at `p`. Missiles are not part of this test. -/
def Area.covers (a : Area) (from_ aim p : Vec) (radius : Float := 0.35) : Bool :=
  let d := (p - from_).flat
  match a with
  | .arc reach degrees =>
    let far := d.length
    far ≤ reach + radius && (far ≤ radius || (radians (degrees/2)).cos ≤ d.unit.dot (aim - from_).flat.unit)
  | .ring r => d.length ≤ r + radius
  | .blast _ r => (p - aim).flat.length ≤ r + radius
  | .line length width _ =>
    let e := (aim - from_).flat
    let e := if e.length < 1e-6 then ⟨1,0,0⟩ else e.unit
    let along := d.dot e
    0 ≤ along + radius && along ≤ length + radius && (d - e.scale along).length ≤ width/2 + radius
  | .shot .. => false

/-- The same enemy with more or less health and damage, also in its later phases. The shell counts as health. -/
def Enemy.scale (f : Enemy) (health damage : Float) : Enemy :=
  let strikes (l : List Strike) := l.map fun s => {s with damage := s.damage*damage}
  {f with health := f.health*health,shell := f.shell*health,strikes := strikes f.strikes,phases := f.phases.map fun (share,l) => (share,strikes l)}

/-- The same room with stronger or weaker enemies. The traps keep their damage. -/
def scale (b : Brawl) (health damage : Float) : Brawl :=
  {b with waves := b.waves.map fun w => {w with foes := w.foes.map fun (f,p) => (f.scale health damage,p)}}

/-! ## Ground -/

/-- The room from above in cells of one meter: walls, edges, pits and floor, the next step of the shortest way between all cells and the free lines
of sight between them. An edge is a place beside a wall where nobody can stand. -/
structure Ground where
  low : Vec := {}
  wide : Nat := 0
  deep : Nat := 0
  kind : ByteArray := .empty
  /-- For a goal and a cell: zero without a way, or the number of the direction plus one. -/
  turn : ByteArray := .empty
  sight : ByteArray := .empty
  deriving Inhabited

namespace Ground
variable (g : Ground)

/-- The number of cells. -/
def size : Nat := g.wide*g.deep

/-- The cell of a place. The result is `size` outside the room. -/
def cell (p : Vec) : Nat :=
  let x := p.x - g.low.x + 0.5
  let y := p.y - g.low.y + 0.5
  if x < 0 || y < 0 then g.size else
    let (i,j) := (x.toUInt64.toNat,y.toUInt64.toNat)
    if i < g.wide && j < g.deep then j*g.wide + i else g.size

def middle (k : Nat) : Vec := ⟨g.low.x + (k % g.wide).toFloat,g.low.y + (k / g.wide).toFloat,0⟩

private def byte (a : ByteArray) (i : Nat) : UInt8 := if h : i < a.size then a[i] else 0

/-- A body can stand here. -/
def floor (p : Vec) : Bool := byte g.kind (g.cell p) == 3
/-- Nothing is below this place, but a dash or a missile can cross it. -/
def pit (p : Vec) : Bool := byte g.kind (g.cell p) == 2
/-- A missile stops here. Places outside the room are walls too. -/
def wall (p : Vec) : Bool := byte g.kind (g.cell p) == 0
/-- A free line of sight between two places on the floor. -/
def sees (a b : Vec) : Bool := byte g.sight (g.cell a*g.size + g.cell b) == 1

private def ways : Array (Int × Int) := #[(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)]

/-- The next place on the shortest way over the floor, or `none` without a way or at the goal. -/
def next? (from_ goal : Vec) : Option Vec :=
  let k := g.cell from_
  match byte g.turn (g.cell goal*g.size + k) with
  | 0 => none
  | n => (ways[n.toNat-1]?).map fun (x,y) => g.middle k + ⟨.ofInt x,.ofInt y,0⟩

/-- Go straight for this distance and stop before the first place without a floor. -/
def slide (p dir : Vec) (length : Float) : Vec := Id.run do
  let e := dir.flat
  if e.length < 1e-6 then return p
  let e := e.unit
  let mut last := p
  let count := parts (length/0.25) 400
  for i in [0:count] do
    let q := p + e.scale (min length ((i+1).toFloat*0.25))
    if !g.floor q then return last
    last := q
  return last

/-- Take one step. Beside a wall the step keeps the part along the wall. -/
def step (p dir : Vec) (length : Float) : Vec :=
  let d := dir.flat
  if d.length < 1e-6 then p else
  let d := d.unit.scale length
  if g.floor (p + d) then p + d
  else if g.floor (p + ⟨d.x,0,0⟩) then p + ⟨d.x,0,0⟩
  else if g.floor (p + ⟨0,d.y,0⟩) then p + ⟨0,d.y,0⟩
  else p

/-- The end of a dash. It crosses pits, stops before walls and ends on a floor. -/
def leap (p dir : Vec) (length : Float) : Vec := Id.run do
  let e := dir.flat
  if e.length < 1e-6 then return p
  let e := e.unit
  let mut last := p
  for i in [0:parts (length/0.25) 400] do
    let q := p + e.scale (min length ((i+1).toFloat*0.25))
    if g.floor q then last := q else if !g.pit q then return last
  return last

/-- The end of a push, and whether it met a wall or a pit. -/
def shove (p dir : Vec) (length : Float) : Vec × Bool × Bool := Id.run do
  let e := dir.flat
  if e.length < 1e-6 then return (p,false,false)
  let e := e.unit
  let mut last := p
  for i in [0:parts (length/0.25) 400] do
    let q := p + e.scale (min length ((i+1).toFloat*0.25))
    if g.pit q then return (last,false,true)
    if !g.floor q then return (last,true,false)
    last := q
  return (last,false,false)

/-- The share of floor cells from which nobody sees a player who stands at `p`. Without a floor the share is zero. -/
def cover (p : Vec) : Float :=
  let cells := (List.range g.size).filter fun k => g.floor (g.middle k)
  if cells.isEmpty then 0 else (cells.countP fun k => !g.sees (g.middle k) p).toFloat/cells.length.toFloat
end Ground

/-- Read the ground of a level from above. Each of the `seeds` starts a search for the floor, so list a place on each island. A person can stand on a cell if the body fits
in its middle, so make each passage and each pit at least two meters wide. A smaller pit is no pit here. The lines of sight need time and memory with the square of the number of cells. A room of 20 by 20 meters is no problem. -/
def survey (level : Blockout) (seeds : List Vec) (radius : Float := 40) : Ground := Id.run do
  let some origin := seeds.head? | return {}
  let first := level.nav origin radius
  let mut nav := first
  for s in seeds.drop 1 do
    let k := nav.key s
    if !nav.floor.contains k then
      let more := level.nav ⟨origin.x + .ofInt k.1,origin.y + .ofInt k.2,s.z⟩ radius
      for (q,z) in more.floor.toList do
        let to := (k.1+q.1,k.2+q.2)
        if !nav.floor.contains to then nav := {nav with floor := nav.floor.insert to z}
      for (a,b) in more.shut.toList do
        nav := {nav with shut := nav.shut.insert ((k.1+a.1,k.2+a.2),(k.1+b.1,k.2+b.2))}
  let keys := nav.floor.toList.map (·.1)
  let some one := keys.head? | return {}
  let (x0,x1,y0,y1) := keys.foldl (init := (one.1,one.1,one.2,one.2)) fun (a,b,c,d) (x,y) => (min a x,max b x,min c y,max d y)
  let (x0,y0) := (x0-1,y0-1)
  let wide := (x1+2-x0).toNat
  let deep := (y1+2-y0).toNat
  let size := wide*deep
  let low : Vec := ⟨origin.x + .ofInt x0,origin.y + .ofInt y0,0⟩
  let at_ (k : Nat) : Int × Int := (x0 + (k % wide : Nat),y0 + (k / wide : Nat))
  let number (k : Int × Int) : Nat := (k.2-y0).toNat*wide + (k.1-x0).toNat
  let mut kind := ByteArray.emptyWithCapacity size
  for k in [0:size] do
    let q := at_ k
    let p := nav.place q
    kind := kind.push <|
      if nav.floor.contains q then 3
      else if !level.sees (p + ⟨0,0,1⟩) (p + ⟨0,0,1.06⟩) then 0
      else if level.sees (p + ⟨0,0,1⟩) (p - ⟨0,0,1.5⟩) then 2 else 1
  -- The ways: spread from each goal over the links of the floor.
  let dirs := Ground.ways
  let links : Array (Array (Nat × Nat × Float)) := (Array.range size).map fun k =>
    let q := at_ k
    if !nav.floor.contains q then #[] else
    let near := nav.links q
    dirs.zipIdx.filterMap fun ((x,y),i) =>
      let to := (q.1+x,q.2+y)
      let free := if x = 0 || y = 0 then near.contains to else
        near.contains (q.1+x,q.2) && near.contains (q.1,q.2+y) &&
          (nav.links (q.1+x,q.2)).contains to && (nav.links (q.1,q.2+y)).contains to
      -- The way back from `to` has the opposite direction.
      let back := (dirs.findIdx? (· == (-x,-y))).getD 0
      if free then some (number to,back+1,if x = 0 || y = 0 then 1 else 1.4142135623730951) else none
  let row (scene : Array Scene) (goal : Nat) : ByteArray × ByteArray := Id.run do
    let mut turn : ByteArray := ⟨Array.replicate size 0⟩
    let mut sight : ByteArray := ⟨Array.replicate size 0⟩
    if Ground.byte kind goal != 3 then return (turn,sight)
    let mut far : FloatArray := ⟨Array.replicate size 1e9⟩
    far := far.set! goal 0
    let mut queue := #[goal]
    let mut i := 0
    while h : i < queue.size do
      let k := queue[i]
      let d := far.get! k
      for (to,back,way) in links.getD k #[] do
        if d + way + 1e-6 < far.get! to then
          far := far.set! to (d + way)
          turn := turn.set! to back.toUInt8
          queue := queue.push to
      i := i+1
    -- A line of sight has no direction, so half of them are enough.
    let p := nav.place (at_ goal) + ⟨0,0,1.2⟩
    for k in [goal:size] do
      if Ground.byte kind k == 3 && Scene.clear scene p (nav.place (at_ k) + ⟨0,0,1.2⟩) then sight := sight.set! k 1
    return (turn,sight)
  -- Each task has its own copy of the solids.
  let rows := ((List.range 8).map fun part => spawn fun _ =>
    let scene := Scene.blocks level
    ((List.range size).filter (· % 8 = part)).map (row scene)).map fun t => t.get.toArray
  let rows := rows.toArray
  let mut turn := ByteArray.emptyWithCapacity (size*size)
  let mut sight := ByteArray.emptyWithCapacity (size*size)
  for goal in [0:size] do
    let (a,b) := (rows.getD (goal % 8) #[]).getD (goal/8) default
    turn := turn ++ a
    sight := sight ++ b
  for a in [0:size] do
    for b in [a+1:size] do
      if Ground.byte sight (a*size+b) == 1 then sight := sight.set! (b*size+a) 1
  return {low,wide,deep,kind,turn,sight}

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

private def total (l : Curses) (f : Curse → Float) : Float := l.foldl (fun s (c,n,_) => s + n.toFloat*f c) 0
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

private def Enemy.moves (f : Enemy) (phase : Nat) : List Strike :=
  if phase = 0 then f.strikes else ((f.phases[phase-1]?).map (·.2)).getD f.strikes

private def compass : Array Vec := (Array.range 12).map fun i => let a := radians (30*i.toFloat); ⟨a.cos,a.sin,0⟩

/-- Rotate a direction on the floor. -/
private def veer (d : Vec) (degrees : Float) : Vec :=
  let a := radians degrees
  ⟨d.x*a.cos - d.y*a.sin,d.x*a.sin + d.y*a.cos,0⟩

/-- The missiles of a shot from `p` to the aim. -/
private def salvo (s : Strike) (p aim : Vec) (factor : Float) (enemy : Bool) (seen : Option Float) : Array Missile :=
  match s.area with
  | .shot range speed count spread =>
    let e := (aim - p).flat
    let e := if e.length < 1e-6 then ⟨1,0,0⟩ else e.unit
    (Array.range count).map fun i =>
      let turn := (i.toFloat - (count.toFloat-1)/2)*spread
      {at_ := p,velocity := (veer e turn).scale speed,left := range/(max 0.1 speed),strike := s,factor,enemy,source := s.name,seen}
  | _ => #[]

/-- Play one fight. The hero starts with `health` or with the full health. The hero walks out of an area if the time is enough. Otherwise the hero dashes just before the hit.
Without a danger the hero goes to the nearest enemy and uses the first ready strike that reaches it. The player does not plan ahead, hide or lead enemies into traps. The same dice give the same fight. -/
def fight (b : Brawl) (g : Ground) (hero : Hero) (pilot : Pilot := {}) (dice : Lab.Dice := .ofSeed 1) (health : Float := hero.health) : Fight := Id.run do
  let dt : Float := 0.05
  -- Use an own copy of the ground and of the enemies. Tasks that share the counters of one object wait for each other.
  let b := b.scale 1 1
  let g := {g with low := g.low.flat}
  let strikes := hero.strikes.toArray
  let mut out : Fight := {revive := hero.revive}
  let mut dice := dice
  let mut life := min health hero.health
  let mut at_ := b.start.flat
  let mut ready := strikes.map (·.first)
  let mut curses : Curses := []
  let mut safe : Float := 0
  let mut charges := hero.dash.charges
  let mut refill : Float := 0
  -- A dash in progress: its velocity and its time.
  let mut dash : Option (Vec × Float) := none
  let mut mood : Mood := .free
  let mut pack : Array Beast := #[]
  let mut missiles : Array Missile := #[]
  let mut waves := b.waves
  let mut next : Option Float := none
  let traps := b.traps.toArray
  let mut armed := traps.map (·.first)
  for n in [0:parts (b.time/dt)] do
    let now := n.toFloat*dt
    -- Waves.
    if let w :: rest := waves then
      if pack.size ≤ w.after then
        let start := next.getD (now + w.pause)
        next := some start
        if start ≤ now then
          for (foe,p) in w.foes do
            let mut p := p.flat
            for _ in [0:b.scatter] do
              let (k,d) := dice.roll 5
              dice := d
              let q := p + (#[⟨1,0,0⟩,⟨-1,0,0⟩,⟨0,1,0⟩,⟨0,-1,0⟩].getD k {})
              if g.floor q then p := q
            let first := (foe.strikes.map fun s => now + b.arrive + s.first).toArray
            pack := pack.push {foe,at_ := p,health := foe.health,shell := foe.shell,wakes := now + b.arrive,ready := first}
          waves := rest
          next := none
    else if pack.isEmpty then
      return {out with won := true,health := life,time := now}
    -- The states of the hero.
    curses := curses.filter fun c => now < c.2.2
    if charges < hero.dash.charges then
      refill := refill - dt
      if refill ≤ 0 then
        charges := charges+1
        refill := hero.dash.refill
    let speed := hero.speed*max 0.2 (1 - total curses (·.slow))
    -- Hits of the hero in this moment: the strike, its start, its aim and a target of a missile.
    let mut hits : Array (Strike × Vec × Vec × Option Nat) := #[]
    let power := max 0.2 (1 - total curses (·.weak))
    -- The areas that the player sees, with the time until the hit.
    let mut dangers : Array (Area × Vec × Vec × Float) := #[]
    for e in pack do
      if let .windup s left aim (some seen) := e.mood then
        if seen ≤ now then dangers := dangers.push (s.area,e.at_,aim,left)
    for i in [0:traps.size] do
      if let some t := traps[i]? then
        let left := armed.getD i 0 - now
        if left ≤ t.warn - pilot.react then
          -- A trap is a line along its longer side.
          let (x,y) := (t.zone.size.x,t.zone.size.y)
          let c := t.zone.at_.flat
          let half : Vec := if x < y then ⟨0,y/2,0⟩ else ⟨x/2,0,0⟩
          dangers := dangers.push (.line (max x y) (min x y),c - half,c + half,left)
    let risk (p : Vec) : Float := dangers.foldl (init := 1e9) fun m (a,from_,aim,left) => if left < m && a.covers from_ aim p 0.5 then left else m
    if let some (v,left) := dash then
      at_ := at_ + v.scale (min dt left)
      dash := if left ≤ dt then none else some (v,left-dt)
      -- The path of a dash can cross a pit, so its end is a place that the start computed.
    else
      -- A missile on its way to the hero.
      let mut shot : Option Vec := none
      for m in missiles do
        if m.enemy && m.seen.any (· ≤ now) then
          let d := at_ - m.at_
          let e := m.velocity.unit
          let along := d.dot e
          let side := d - e.scale along
          if 0 < along && along < 0.35*m.velocity.length + 0.5 && side.length < 0.9 then
            shot := some (if side.length < 0.05 then ⟨-e.y,e.x,0⟩ else side.unit)
      let left := risk at_
      let mut walk : Option Vec := none
      let mut leap : Option Vec := none
      if left < 1e8 then
        let flee := compass.find? fun d => 1e8 < risk (g.slide at_ d (speed*max dt (left-dt)))
        let free := match mood with | .free => true | _ => false
        if flee.isSome && free then walk := flee
        else if left ≤ max dt (hero.dash.safe - 2*dt) && 0 < charges then
          -- The safe time covers the hit. Prefer a place outside all areas and far from the enemies.
          let score (d : Vec) : Float :=
            let p := g.leap at_ d hero.dash.length
            (if 1e8 < risk p then 100 else 0) + pack.foldl (init := 6) fun m e => min m (e.at_ - p).length
          leap := compass.foldl (init := (none : Option (Vec × Float))) (fun best d =>
            let x := score d
            if best.all (·.2 < x) then some (d,x) else best) |>.map (·.1)
      if leap.isNone then
        if let some side := shot then
          if 0 < charges then leap := some side else if mood matches .free then walk := some side
      if let some d := leap then
        let to := g.leap at_ d hero.dash.length
        let time := max dt hero.dash.time
        dash := some ((to - at_).scale (1/time),time)
        if charges = hero.dash.charges then refill := hero.dash.refill
        charges := charges-1
        safe := now + hero.dash.safe
        mood := .free
        out := {out with dashes := out.dashes+1}
        if let some s := hero.dash.strike then hits := hits.push (s,at_,to,none)
      else
        match mood with
        | .windup s left aim _ =>
          if left ≤ dt then
            if s.area matches .shot .. then missiles := missiles ++ salvo s at_ aim power false none
            else hits := hits.push (s,at_,aim,none)
            if let .line length _ true := s.area then at_ := g.slide at_ (aim - at_) length
            mood := .rest (s.recover + pilot.pause)
          else mood := .windup s (left-dt) aim none
        | .rest left => mood := if left ≤ dt then .free else .rest (left-dt)
        | .free =>
          if let some d := walk then at_ := g.step at_ d (speed*dt)
          else
            -- The nearest enemy. An enemy in sight comes first.
            let mut target : Option (Vec × Float × Bool) := none
            for e in pack do
              if e.wakes ≤ now then
                let d := (e.at_ - at_).flat.length
                let s := g.sees at_ e.at_
                if target.all fun (_,far,seen) => (s && !seen) || (s == seen && d < far) then target := some (e.at_,d,s)
            if let some (aim,d,sees) := target then
              let i? := (List.range strikes.size).find? fun i => (strikes[i]?).any fun s => sees && ready.getD i 0 ≤ now && d ≤ s.area.range
              match i?.bind fun i => (strikes[i]?).map (i,·) with
              | some (i,s) =>
                ready := ready.set! i (now + s.every)
                mood := .windup s s.windup aim none
              | none =>
                -- Go nearer, but do not walk into a danger or into another body.
                if 1 < d then
                  let to := match g.next? at_ aim with | some q => q - at_ | none => aim - at_
                  let q := g.step at_ to (speed*dt)
                  if 1e8 < risk q then at_ := q
                  -- Without a way over the ground, a dash can cross a pit.
                  if (g.next? at_ aim).isNone && 0 < charges then
                    let to := g.leap at_ (aim - at_) (min d hero.dash.length)
                    if (aim - to).flat.length + 1.5 < d then
                      let time := max dt hero.dash.time
                      dash := some ((to - at_).scale (1/time),time)
                      if charges = hero.dash.charges then refill := hero.dash.refill
                      charges := charges-1
                      safe := now + hero.dash.safe
                      out := {out with dashes := out.dashes+1}
    -- Missiles.
    let mut flying := #[]
    let mut wounds : Array (String × Strike × Float) := #[]
    for m in missiles do
      let to := m.at_ + m.velocity.scale dt
      if m.left ≤ 0 || g.wall to then continue
      -- The nearest distance between the way of the missile and a body.
      let near (p : Vec) : Float :=
        let d := to - m.at_
        let k := max 0 (min 1 ((p - m.at_).flat.dot d/(max 1e-9 (d.dot d))))
        (m.at_ + d.scale k - p).flat.length
      if m.enemy then
        if near at_ < 0.5 then wounds := wounds.push (m.source,m.strike,m.factor)
        else flying := flying.push {m with at_ := to,left := m.left-dt}
      else match pack.findIdx? fun e => e.wakes ≤ now && near e.at_ < 0.2 + e.foe.radius with
        | some i => hits := hits.push ({m.strike with damage := m.strike.damage*m.factor/power},m.at_,to,some i)
        | none => flying := flying.push {m with at_ := to,left := m.left-dt}
    missiles := flying
    -- The hits of the hero.
    for (s,from_,aim,only) in hits do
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
      for (i,share) in struck do
        let some e := pack[i]? | continue
        let (big,d) := if s.crit = 0 then (false,dice) else dice.chance s.crit
        dice := d
        let factor := s.against.foldl (fun x (name,k) => if e.curses.any (·.1.name == name) then x*k else x) 1
        let mut harm := s.damage*share*factor*power*(if big then 3 else 1)*(1 + total e.curses (·.soft))
        let firm := e.foe.steady || 0 < e.shell
        let mut e := e
        if 0 < s.push && !firm then
          let away := if s.area matches .blast .. then e.at_ - aim else e.at_ - from_
          let (p,wall,pit) := g.shove e.at_ away s.push
          e := {e with at_ := p}
          if wall then harm := harm + hero.slam
          if pit then
            harm := harm + b.fall
            out := {out with falls := out.falls+1}
        if 0 < s.stagger && !firm then
          e := {e with mood := match e.mood with | .rest left => .rest (max left s.stagger) | _ => .rest s.stagger}
        let real := min harm (e.shell + e.health)
        let onShell := min e.shell harm
        e := {e with shell := e.shell - onShell,health := e.health - (harm - onShell),curses := s.curses.foldl (curse · now ·) e.curses}
        life := min hero.health (life + real*hero.leech)
        out := {out with dealt := add out.dealt s.name real}
        pack := pack.set! i e
    -- Enemies.
    let mut busy := pack.countP fun e => match e.mood with | .windup .. => true | _ => false
    for i in [0:pack.size] do
      let some e := pack[i]? | continue
      let mut e := {e with curses := if e.curses.isEmpty then e.curses else e.curses.filter fun c => now < c.2.2}
      if e.health ≤ 0 || now < e.wakes then continue
      let burn := total e.curses (·.burn)
      if 0 < burn then
        let real := min e.health (burn*dt)
        e := {e with health := e.health - burn*dt}
        out := {out with dealt := add out.dealt "curses" real}
      -- The last phase whose share of health is reached.
      let phase := (List.range e.foe.phases.length).foldl (init := 0) fun k i =>
        if (e.foe.phases[i]?).any fun (share,_) => e.health ≤ share*e.foe.health then i+1 else k
      if phase != e.phase then
        e := {e with phase,ready := ((e.foe.moves phase).map fun s => now + s.first).toArray}
      let moves := e.foe.moves phase
      let slow := max 0.2 (1 - total e.curses (·.slow))
      let force := max 0.2 (1 - total e.curses (·.weak))
      match e.mood with
      | .windup s left aim seen =>
        if left ≤ dt then
          if s.area matches .shot .. then missiles := missiles ++ (salvo s e.at_ aim force true seen).map ({· with source := e.foe.name ++ ": " ++ s.name})
          else if s.area.covers e.at_ aim at_ && g.sees e.at_ at_ then wounds := wounds.push (e.foe.name ++ ": " ++ s.name,s,force)
          if let .line length _ true := s.area then e := {e with at_ := g.slide e.at_ (aim - e.at_) length}
          e := {e with mood := .rest s.recover}
          busy := busy-1
        else e := {e with mood := .windup s (left-dt) (if s.locks < left then at_ else aim) seen}
      | .rest left => e := {e with mood := if left ≤ dt then .free else .rest (left-dt)}
      | .free =>
        let d := (at_ - e.at_).flat.length
        let sees := g.sees e.at_ at_
        let choice := if busy < b.together && sees then moves.zipIdx.find? fun (s,i) => e.ready.getD i 0 ≤ now && d ≤ 0.9*s.area.range + 0.35 else none
        if let some (s,i) := choice then
          let (notice,d1) := dice.chance pilot.notice
          let (jitter,d2) := d1.roll 31
          dice := d2
          -- The pause between two attacks changes by up to fifteen percent, so enemies do not keep one beat.
          e := {e with ready := e.ready.set! i (now + s.every*(0.85 + jitter.toFloat/100))
                       mood := .windup s s.windup at_ (if notice then some (now + pilot.react) else none)}
          busy := busy+1
        else
          let pace := e.foe.speed*slow*dt
          let least := moves.foldl (fun m s => min m (0.8*s.area.range)) 1e9
          if d < e.foe.keep then e := {e with at_ := g.step e.at_ (e.at_ - at_) pace}
          else if !sees || (max least e.foe.keep) + 0.2 < d then
            let to := match g.next? e.at_ at_ with | some q => q - e.at_ | none => at_ - e.at_
            e := {e with at_ := g.step e.at_ to pace}
      pack := pack.set! i e
    -- Bodies do not stand in each other.
    for i in [0:pack.size] do
      for j in [i+1:pack.size] do
        let (some x,some y) := (pack[i]?,pack[j]?) | continue
        let d := (y.at_ - x.at_).flat
        let gap := x.foe.radius + y.foe.radius
        if d.length < gap then
          let e := if d.length < 0.01 then ⟨1,0,0⟩ else d.unit
          let (p,q) := (x.at_ - e.scale 0.1,y.at_ + e.scale 0.1)
          if !x.foe.steady && g.floor p then pack := pack.set! i {x with at_ := p}
          if !y.foe.steady && g.floor q then pack := pack.set! j {y with at_ := q}
    -- Traps.
    for i in [0:traps.size] do
      let some t := traps[i]? | continue
      if armed.getD i 0 ≤ now then
        armed := armed.set! i (now + max dt t.every)
        let inside (p : Vec) : Bool := (p.x - t.zone.at_.x).abs ≤ t.zone.size.x/2 && (p.y - t.zone.at_.y).abs ≤ t.zone.size.y/2
        if inside at_ then wounds := wounds.push (t.name,{name := t.name,area := .ring 0,damage := t.damage},1)
        pack := pack.map fun e => if e.wakes ≤ now && inside e.at_ then {e with health := e.health - t.damage} else e
    -- Wounds of the hero.
    let burn := total curses (·.burn)
    if 0 < burn then
      life := life - burn*dt
      out := {out with lost := add out.lost "curses" (burn*dt)}
    for (source,s,factor) in wounds do
      if now < safe then out := {out with dodged := out.dodged+1}
      else
        let harm := s.damage*factor*(1 + total curses (·.soft))*(1 - hero.armor)
        life := life - harm
        out := {out with lost := add out.lost source harm}
        curses := s.curses.foldl (curse · now ·) curses
    let living := pack.filter fun e => 0 < e.health
    let killed := pack.size - living.size
    if 0 < killed then
      pack := living
      out := {out with kills := out.kills + killed}
      if 0 < life then life := min hero.health (life + killed.toFloat*hero.feast)
    if life ≤ 0 then
      match out.revive with
      | more :: rest =>
        life := min hero.health more
        safe := now + 1
        curses := []
        out := {out with revive := rest}
      | [] => return {out with time := now}
  return {out with health := life,time := b.time}

end Gamelib.Blockout.Brawl
