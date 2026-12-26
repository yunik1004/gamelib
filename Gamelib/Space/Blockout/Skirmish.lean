import Gamelib.Core.Spawn
import Gamelib.Space.Blockout.Fight
import Gamelib.Verification.Balance.Sample

/-! Rounds of two teams with guns on a map: ways, first contacts, a bomb and its fuse. -/

namespace Gamelib.Blockout

namespace Nav
/-- Next places with their distances. A walker crosses a cell diagonally only if both ways around its corner are free. -/
def steps (n : Nav) (k : Int × Int) : List ((Int × Int) × Float) :=
  let near := n.links k
  near.map (·,1) ++ [(1,1),(1,-1),(-1,1),(-1,-1)].filterMap fun ((x,y) : Int × Int) =>
    let (a,b,q) := ((k.1+x,k.2),(k.1,k.2+y),(k.1+x,k.2+y))
    if near.contains a && near.contains b && (n.links a).contains q && (n.links b).contains q then some (q,1.4142135623730951) else none

/-- Meters to a place from all places of the map up to `within` meters away. -/
def meters (n : Nav) (goal : Int × Int) (within : Float := 1e9) : Std.HashMap (Int × Int) Float := Id.run do
  if !n.floor.contains goal then return ∅
  let mut far : Std.HashMap (Int × Int) Float := .ofList [(goal,0)]
  let mut queue := #[goal]
  let mut i := 0
  while h : i < queue.size do
    let k := queue[i]
    let d := far.getD k 0
    for (q,way) in n.steps k do
      if d + way ≤ within && (far[q]?).all (d + way + 1e-6 < ·) then
        far := far.insert q (d + way)
        queue := queue.push q
    i := i+1
  return far

/-- The next place on the shortest way. The place itself is the result at the goal or without a way. -/
def toward (n : Nav) (far : Std.HashMap (Int × Int) Float) (k : Int × Int) : Int × Int :=
  match far[k]? with
  | none => k
  | some d => ((n.steps k).foldl (init := (d,k)) fun (best,to) (q,way) =>
      let e := far.getD q 1e9 + way*1e-6
      if e < best then (e,q) else (best,to)).2
end Nav

/-- A gun. A shot hits with the chance `hit` up to `near` meters. Farther away the chance falls with the distance, and at `far` meters it is zero.
A shooter who has just moved multiplies the chance by `moving`. `every` is the time between two shots. -/
structure Gun where
  name : String
  damage : Float
  every : Float
  hit : Float
  near : Float
  far : Float := 80
  moving : Float := 0.3
  deriving Repr, BEq, Inhabited

def Gun.chance (g : Gun) (distance : Float) (moves : Bool) : Float :=
  (if g.far ≤ distance then 0 else if distance ≤ g.near then g.hit else g.hit*g.near/distance*(g.far-distance)/(g.far-g.near)) *
    if moves then g.moving else 1

/-- A player of a team. The player walks to each of the `stops` and waits there for some seconds. `react` is the time between the
first sight of an enemy and the first shot. A player who has not moved for a second needs only `still` seconds. `armor` is the part of the damage that it absorbs. -/
structure Soldier where
  start : Vec
  stops : List (Vec × Float)
  gun : Gun
  health : Float := 100
  armor : Float := 0
  react : Float := 0.35
  still : Float := 0.25
  deriving Repr, Inhabited

/-- A ball of smoke that nobody sees through from `from_` to `until_`. -/
structure Smoke where
  at_ : Vec
  radius : Float := 3
  from_ : Float
  until_ : Float
  deriving Repr, Inhabited

/-- A plan of the attackers with its smokes. -/
structure Raid where
  name : String
  team : List Soldier
  smokes : List Smoke := []
  deriving Repr, Inhabited

/-- One round. The attackers plant a bomb in one of the `sites` and win when its `fuse` ends. The defenders win if no attacker is left before
the plant, if they defuse the bomb or if the `time` ends without a plant. The team wins that kills everybody else first, but a planted bomb
must still be defused. The first attacker carries the bomb. After the death of the carrier the nearest attacker
fetches it. Defenders come to a site `call` seconds after an attacker enters it, after a plant, or after one
defender sees `crowd` attackers at once within `warn` meters of the site. A defender within `post` meters of the site keeps the
own place until the plant.

This is a plan of a fight and not a game with aim. Everybody looks in all directions, shoots at the nearest visible enemy. A player stands still for it if
a shot then hits with a chance of at least `stand`. Otherwise the player walks on and shoots on the way.
A player who has reached the last stop goes to the nearest teammate who fights within `help` meters.
Nobody stops at exactly the same place twice: each stop moves by `scatter` steps of one meter in random directions. Without them, a rate can
depend on a single meter of a plan. -/
structure Skirmish where
  level : Blockout
  sites : Array Zone
  attack : List Soldier
  defend : List Soldier
  smokes : List Smoke := []
  time : Float := 115
  plant : Float := 3
  fuse : Float := 40
  defuse : Float := 7
  call : Float := 1
  crowd : Nat := 3
  warn : Float := 25
  post : Float := 12
  stand : Float := 0.1
  scatter : Nat := 3
  help : Float := 12
  /-- The map reaches this far from the start of the first attacker. -/
  radius : Float := 100
  deriving Repr, Inhabited

/-- How a round ended. `plant` holds the site and the time. `deaths` lists the time, the place and the side of each death. -/
structure Bout where
  attack : Bool
  time : Float
  plant : Option (Nat × Float) := none
  contact : Option Float := none
  deaths : List (Float × Vec × Bool) := []
  deriving Repr, Inhabited

/-- One number for two places of a map. Each coordinate has 16 bits, so a map can reach 32 kilometers from its origin. -/
def Nav.pair (a b : Int × Int) : UInt64 :=
  let part (x : Int) : UInt64 := (x + 32768).toNat.toUInt64 &&& 0xFFFF
  part a.1 <<< 48 ||| part a.2 <<< 32 ||| part b.1 <<< 16 ||| part b.2

/-- A map with everything that many rounds share: distances to goals, the next place on a way to a goal, and lines of sight. -/
structure Skirmish.Ground where
  nav : Nav
  far : Std.HashMap (Int × Int) (Std.HashMap (Int × Int) Float) := ∅
  /-- Distances up to `2*help` meters around a fighting teammate. -/
  close : Std.HashMap (Int × Int) (Std.HashMap (Int × Int) Float) := ∅
  turn : Std.HashMap UInt64 (Int × Int) := ∅
  sight : Std.HashMap UInt64 Bool := ∅
  deriving Inhabited

namespace Skirmish
variable (m : Skirmish)

def ground : Ground := {nav := m.level.nav ((m.attack.head?).map (·.start) |>.getD {}) m.radius}

/-- Eyes are 1.5 meters above the ground, and a shot aims at 1.1 meters. One free line in one of the two directions is enough. -/
private def look (g : Ground) (a b : Int × Int) : Bool × Ground :=
  let key := if a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2) then (a,b) else (b,a)
  let id := Nav.pair key.1 key.2
  match g.sight[id]? with
  | some s => (s,g)
  | none =>
    let (p,q) := (g.nav.place key.1,g.nav.place key.2)
    let s := m.level.sees (p + ⟨0,0,1.5⟩) (q + ⟨0,0,1.1⟩) || m.level.sees (q + ⟨0,0,1.5⟩) (p + ⟨0,0,1.1⟩)
    (s,{g with sight := g.sight.insert id s})

/-- The next place on the shortest way to a goal. With `local_` the way must be shorter than `2*help` meters. -/
private def turn (g : Ground) (goal k : Int × Int) (local_ : Bool := false) : (Int × Int) × Ground :=
  let id := Nav.pair goal k
  match g.turn[id]? with
  | some q => (q,g)
  | none =>
    let (far,g) := match g.far[goal]? with
      | some f => (f,g)
      | none => if local_ then
          match g.close[goal]? with
          | some f => (f,g)
          | none => let f := g.nav.meters goal (2*m.help); (f,{g with close := g.close.insert goal f})
        else let f := g.nav.meters goal; (f,{g with far := g.far.insert goal f})
    let q := g.nav.toward far k
    -- A place outside a local map can still have a longer way.
    (q,if local_ && !far.contains k then g else {g with turn := g.turn.insert id q})

/-- A place some random steps away. Walls stop a step. -/
private def stray (g : Ground) (steps : Nat) (p : Vec) (dice : Lab.Dice) : Vec × Lab.Dice :=
  let k := g.nav.key p
  if steps = 0 || !g.nav.floor.contains k then (p,dice) else
  let (k,d) := (List.range steps).foldl (init := (k,dice)) fun (k,d) _ =>
    let near := g.nav.links k
    let (i,d) := d.roll (near.length+1)
    (near.getD i k,d)
  (g.nav.place k,d)

/-- A smoke lies on the line between two points at this time. -/
private def veiled (t : Float) (a b : Vec) : Bool := m.smokes.any fun s =>
  s.from_ ≤ t && t < s.until_ &&
    let d := b - a
    let k := if d.dot d < 1e-9 then 0 else max 0 (min 1 ((s.at_ - a).dot d/d.dot d))
    (a + d.scale k - s.at_).length < s.radius

/-- Seconds that each team needs to each site: the site, the fastest attacker and the fastest defender. `none` means that nobody finds a way. -/
def arrivals : List (Nat × Option Float × Option Float) :=
  let g := m.ground
  m.sites.toList.zipIdx.map fun (z,i) =>
    let far := g.nav.meters (g.nav.key z.at_)
    let first (l : List Soldier) := (l.filterMap fun s => (far[g.nav.key s.start]?).map (·/m.level.runner.speed)).foldl
      (fun (best : Option Float) t => some ((best.map (min t)).getD t)) none
    (i,first m.attack,first m.defend)

/-- Seconds for a run from one site to another one. -/
def rotation (a b : Nat) : Option Float := do
  let g := m.ground
  let (a,b) := (← m.sites[a]?,← m.sites[b]?)
  ((g.nav.meters (g.nav.key b.at_))[g.nav.key a.at_]?).map (·/m.level.runner.speed)

/-- The earliest moment at which an attacker and a defender can see each other if both run at once, with the places of both. The search looks
at each second place in both directions, so the real contact can be a little earlier. Smokes count. -/
def contact? : Option (Float × Vec × Vec) := Id.run do
  let g := m.ground
  let speed := m.level.runner.speed
  let reach (l : List Soldier) : Array (Float × (Int × Int)) :=
    let all := l.foldl (init := (∅ : Std.HashMap (Int × Int) Float)) fun all s =>
      (g.nav.meters (g.nav.key s.start)).fold (fun all k d => if (all[k]?).all (d < ·) then all.insert k d else all) all
    (all.toArray.filterMap fun (k,d) => if k.1 % 2 = 0 && k.2 % 2 = 0 then some (d/speed,k) else none).qsort fun a b => a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))
  let (a,b) := (reach m.attack,reach m.defend)
  let mut best : Option (Float × Vec × Vec) := none
  -- Take the places of both teams in the order of their times. A new place meets all earlier ones of the other team.
  let mut j := 0
  let mut i := 0
  while i < a.size || j < b.size do
    let first := j ≥ b.size || (i < a.size && (a.getD i default).1 ≤ (b.getD j default).1)
    let (t,k) := if first then a.getD i default else b.getD j default
    let others := if first then b.extract 0 j else a.extract 0 i
    let p := g.nav.place k
    for (_,q) in others do
      let q := g.nav.place q
      if !m.veiled t (p + ⟨0,0,1.5⟩) (q + ⟨0,0,1.1⟩) && m.level.sees (p + ⟨0,0,1.5⟩) (q + ⟨0,0,1.1⟩) then
        return some (if first then (t,p,q) else (t,q,p))
    if first then i := i+1 else j := j+1
  return best

private structure Actor where
  man : Soldier
  health : Float
  at_ : Vec
  cell : Int × Int
  stops : List (Vec × Float)
  wait : Float := 0
  /-- The time at which this player last saw an enemy, and the time at which the first shot is ready. -/
  saw : Float := -9
  ready : Float := 0
  moved : Float := -9
  /-- The player has reached the last stop. -/
  settled : Bool := false
  deriving Inhabited

/-- Play one round. The result also holds the lines of sight for the next round. -/
def play (g : Ground) (dice : Lab.Dice) : Bout × Ground := Id.run do
  let dt : Float := 0.1
  let speed := m.level.runner.speed
  let join (s : Soldier) : Actor := {man := s,health := s.health,at_ := s.start,cell := g.nav.key s.start,stops := s.stops}
  let count := m.attack.length
  let mut g := g
  let mut dice := dice
  let mut all := (m.attack ++ m.defend).toArray.map join
  if 0 < m.scatter then
    for i in [0:all.size] do
      let (stops,d) := (all.getD i default).stops.foldl (init := (([] : List (Vec × Float)),dice)) fun (out,d) (p,rest) =>
        let (p,d) := stray g m.scatter p d
        ((p,rest) :: out,d)
      dice := d
      all := all.modify i fun a => {a with stops := stops.reverse}
  let mut out : Bout := {attack := false,time := m.time}
  let mut deaths := #[]
  -- The carrier, or the place of a bomb on the ground.
  let mut carrier : Option Nat := if count = 0 then none else some 0
  let mut bomb : Vec := {}
  let mut work : Float := 0
  let mut alarm : Option (Nat × Float) := none
  let site (p : Vec) : Option Nat := m.sites.findIdx? (·.holds (p + ⟨0,0,0.5⟩))
  let most := parts ((m.time + m.fuse + 1)/dt)
  for n in [0:most] do
    let t := n.toFloat*dt
    let alive (i : Nat) : Bool := (all[i]?).any (0 < ·.health)
    let attackers := (List.range count).filter alive
    let defenders := (List.range' count (all.size-count)).filter alive
    -- The end of the round.
    if let some (_,at_) := out.plant then
      if at_ + m.fuse ≤ t || defenders.isEmpty then return ({out with attack := true,time := t,deaths := deaths.toList},g)
    else if attackers.isEmpty || m.time ≤ t then return ({out with time := t,deaths := deaths.toList},g)
    else if defenders.isEmpty then return ({out with attack := true,time := t,deaths := deaths.toList},g)
    if out.plant.isNone && carrier.isNone then
      -- Somebody picks up the bomb.
      carrier := attackers.find? fun i => ((all.getD i default).at_ - bomb).flat.length < 1.5
    if alarm.isNone then
      alarm := attackers.findSome? fun i => (site (all.getD i default).at_).map (·,t + m.call)
    -- Look for enemies.
    let mut shots : Array (Nat × Nat × Float) := #[]
    let mut busy : List Nat := []
    for i in attackers ++ defenders do
      let a := all.getD i default
      let mut target : Option (Nat × Float) := none
      let mut seen : List Vec := []
      for j in if i < count then defenders else attackers do
        let b := all.getD j default
        let d := (b.at_ - a.at_).length
        let near := target.all (d < ·.2) && d < a.man.gun.far
        let spots := count ≤ i && alarm.isNone
        if (near || spots) && !m.veiled t (a.at_ + ⟨0,0,1.5⟩) (b.at_ + ⟨0,0,1.1⟩) then
          let (s,g') := m.look g a.cell b.cell
          g := g'
          if s && near then target := some (j,d)
          if s && spots then seen := b.at_ :: seen
      if m.crowd ≤ seen.length && 0 < m.crowd then
        alarm := (m.sites.findIdx? fun z => m.crowd ≤ seen.countP fun p => (p - z.at_).flat.length < m.warn).map (·,t + m.call)
      if let some (j,d) := target then
        if m.stand ≤ a.man.gun.chance d false then busy := i :: busy
        if out.contact.isNone then out := {out with contact := some t}
        let a := if t - a.saw < 1 then a else {a with ready := max a.ready (t + if 1 ≤ t - a.moved then a.man.still else a.man.react)}
        let a := {a with saw := t}
        if a.ready ≤ t then
          shots := shots.push (i,j,a.man.gun.chance d (t - a.moved < 0.3))
          all := all.set! i {a with ready := t + a.man.gun.every}
        else all := all.set! i a
    -- Shots of one moment count together, so both can die.
    for (i,j,chance) in shots do
      let (roll,d) := dice.roll 1000000
      dice := d
      if roll.toFloat < chance*1000000 then
        let a := all.getD i default
        all := all.modify j fun b => {b with health := b.health - a.man.gun.damage*(1-b.man.armor)}
    for i in attackers ++ defenders do
      let a := all.getD i default
      if a.health ≤ 0 then
        deaths := deaths.push (t,a.at_,decide (i < count))
        if carrier == some i then
          carrier := none
          bomb := a.at_
          work := 0
    -- Move, plant and defuse.
    let mut works := false
    for i in attackers ++ defenders do
      let a := all.getD i default
      if a.health ≤ 0 then continue
      let here := site a.at_
      if out.plant.isNone && carrier == some i && here.isSome && !busy.contains i then
        works := true
        work := work + dt
        if m.plant ≤ work then
          out := {out with plant := some (here.getD 0,t)}
          alarm := some (here.getD 0,t + m.call)
          bomb := a.at_
          work := 0
          works := false
        continue
      let near := (a.at_ - bomb).flat.length < 1.5
      if out.plant.isSome && count ≤ i && near && !works && !busy.contains i then
        works := true
        work := work + dt
        if m.defuse ≤ work then return ({out with time := t,deaths := deaths.toList},g)
        continue
      if busy.contains i then continue
      -- The goal: the bomb, an attacked site or the next stop.
      let fetch := i < count && out.plant.isNone && carrier.isNone &&
        attackers.all fun j => j == i || let d (k : Nat) := ((all.getD k default).at_ - bomb).length; d i < d j || (d i == d j && i < j)
      let called := count ≤ i && alarm.any fun (k,at_) => at_ ≤ t &&
        (out.plant.isSome || (m.sites[k]?).any fun z => m.post < (z.at_ - a.at_).flat.length)
      let goal : Option Vec :=
        if fetch then some bomb
        else if called then if out.plant.isSome then some bomb else alarm.bind fun (k,_) => (m.sites[k]?).map (·.at_)
        else if carrier == some i && a.stops.isEmpty && out.plant.isNone then
          (m.sites.toList.map (·.at_)).foldl (fun (best : Option Vec) p => if best.all fun q => (p - a.at_).length < (q - a.at_).length then some p else best) none
        else (a.stops.head?).map (·.1)
      let friend : Option (Vec × Float) := if !a.settled || fetch || called then none else
        (if i < count then attackers else defenders).foldl (init := none) fun best j =>
          let b := all.getD j default
          let d := (b.at_ - a.at_).length
          if j != i && busy.contains j && 0 < b.health && d < m.help && best.all (d < ·.2) then some (g.nav.place b.cell,d) else best
      let some goal := (friend.map (·.1)) <|> goal | continue
      let to := g.nav.key goal
      if a.cell == to then
        if !fetch && !called && friend.isNone then
          let (_,rest) := (a.stops.head?).getD (goal,0)
          let a := {a with settled := a.settled || a.stops.length ≤ 1}
          all := all.set! i (if rest ≤ a.wait then {a with stops := a.stops.drop 1,wait := 0} else {a with wait := a.wait + dt})
        continue
      let (next,g') := m.turn g to a.cell friend.isSome
      g := g'
      if next == a.cell then continue
      let aim := g.nav.place next
      let d := aim - a.at_
      let at_ := if d.length ≤ speed*dt then aim else a.at_ + d.unit.scale (speed*dt)
      all := all.set! i {a with at_ := at_,cell := if d.length ≤ speed*dt then next else a.cell,moved := t}
    if !works then work := 0
  return ({out with deaths := deaths.toList},g)

/-- Play many rounds with the seeds from `first` on. The result also holds the ways and lines of sight that the rounds found. Another
plan on the same level, with the same start of the first attacker and the same `radius`, can use them again. -/
def series (g : Ground) (runs : Nat) (first : Nat := 0) : List Bout × Ground :=
  let (out,g) := (List.range runs).foldl (init := (([] : List Bout),g)) fun (out,g) k =>
    let (b,g) := m.play g (.ofSeed (first+k))
    (b :: out,g)
  (out.reverse,g)

/-- Play many rounds with the seeds from `first` on. -/
def bouts (runs : Nat) (first : Nat := 0) : List Bout := (m.series m.ground runs first).1

/-- The defenders go to these places and stay there. -/
def placed (l : List Vec) : Skirmish := {m with defend := (m.defend.zip l).map fun (s,p) => {s with stops := [(p,1e6)]}}

/-- The attackers follow this plan. -/
def raided (r : Raid) : Skirmish := {m with attack := r.team, smokes := r.smokes}

/-- The share of rounds that the attackers win, or zero without a round. -/
def rate (l : List Bout) : Rat := Lab.share l (·.attack)

/-- Search for places of the defenders that hold against all `plans` of the attack. A round of the search tries `brood` changes of one place
in parallel. The best places have the smallest rate against the strongest plan, then the smallest sum of rates. The answer holds the places and the rates of the
search. All plans must start their first attacker at the same place as this round. Test the places on other seeds, because they fit the seeds of the search. A bad result can come from a short search, so it does not
prove that a map is unfair. `within` limits the places. -/
def posts (plans : List Raid) (rounds : Nat := 12) (brood : Nat := 24) (runs : Nat := 30) (within : Vec → Bool := fun _ => true)
    (seed : Nat := 0) : List Vec × List Rat := Id.run do
  let mut ground := m.ground
  let nav := ground.nav
  let cells := ((nav.floor.toArray.map fun (k,_) => nav.place k).filter within).qsort fun a b => a.x < b.x || (a.x == b.x && a.y < b.y)
  let score (g : Ground) (l : List Vec) : List Rat × Ground :=
    let (rates,g) := plans.foldl (init := (([] : List Rat),g)) fun (rates,g) a =>
      let (b,g) := ((m.raided a).placed l).series g runs
      (rate b :: rates,g)
    (rates.reverse,g)
  let worst (l : List Rat) : Rat := l.foldl max 0
  let mut best := m.defend.map fun s => ((s.stops.head?).map (·.1)).getD s.start
  let (first,g) := score ground best
  let mut value := first
  ground := g
  let mut d := Lab.Dice.ofSeed seed
  for _ in [0:rounds] do
    let mut tries := []
    for _ in [0:brood] do
      let (i,d1) := d.roll best.length
      let (k,d2) := d1.roll cells.size
      d := d2
      tries := best.set i (cells.getD k {}) :: tries
    -- Eight tasks share the tries. More tasks are not faster, because all of them read the same map. A task keeps its lines of sight
    -- for its next try, and the task that knows the most passes them on.
    let known := ground
    let shares := (List.range 8).map fun w => (tries.zipIdx.filter (·.2 % 8 = w)).map (·.1)
    let done := (shares.map fun part => spawn fun _ => part.foldl (init := (([] : List (List Vec × List Rat)),known)) fun (out,g) l =>
      let (x,g) := score g l
      ((l,x) :: out,g)).map Task.get
    for (out,g) in done do
      if ground.sight.size < g.sight.size then ground := g
      for (l,x) in out.reverse do
        if worst x < worst value || (worst x == worst value && x.sum < value.sum) then
          best := l
          value := x
  return (best,value)

/-- A way of a player who does not lead to its goal, or a site that a team cannot reach. The numbers count the players from the attackers on. -/
inductive Issue where
  | lost (player : Nat) (stop : Nat)
  | unreachable (site : Nat)
  | badLevel
  | badNumbers
  deriving Repr, BEq

def issues : List Issue :=
  let g := m.ground
  let far (s : Soldier) := g.nav.meters (g.nav.key s.start)
  let guns := (m.attack ++ m.defend).all fun s => 0 < s.gun.every && 0 < s.health && 0 ≤ s.react && 0 ≤ s.still && s.gun.near < s.gun.far && 0 ≤ s.gun.hit && s.gun.hit ≤ 1 &&
    0 ≤ s.armor && s.armor < 1 && 0 < s.gun.damage && (s.gun.every + s.health + s.react + s.gun.far + s.gun.damage).isFinite
  (if m.level.issues.isEmpty then [] else [.badLevel]) ++
  (if guns && !m.attack.isEmpty && !m.defend.isEmpty && [m.time,m.plant,m.fuse,m.defuse].all (fun x => 0 < x && x.isFinite) && 0 ≤ m.call then [] else [.badNumbers]) ++
  ((m.attack ++ m.defend).zipIdx.flatMap fun (s,i) => let map := far s
    s.stops.zipIdx.filterMap fun ((p,_),j) => if map.contains (g.nav.key p) then none else some (.lost i j)) ++
  (m.arrivals.filterMap fun (i,a,b) => if a.isSome && b.isSome then none else some (.unreachable i))
end Skirmish
end Gamelib.Blockout
