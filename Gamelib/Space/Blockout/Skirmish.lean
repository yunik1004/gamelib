import Gamelib.Core.Decimal
import Gamelib.Core.Spawn
import Gamelib.Space.Blockout.Fight
import Gamelib.Verification.Balance.Sample

/-! Rounds of two teams with guns on a map: ways, first contacts, a bomb and its fuse. -/

namespace Gamelib.Blockout

namespace Nav
/-- The length of a diagonal step. It has a name of its own, so a search does not read the decimal number again. -/
@[noinline] private def diagonal : Float := 1.4142135623730951
/-- Next places with their distances. A walker crosses a cell diagonally only if both ways around its corner are free. -/
def steps (n : Nav) (k : Int × Int) : List ((Int × Int) × Float) :=
  let near := n.links k
  near.map (·,1) ++ [(1,1),(1,-1),(-1,1),(-1,-1)].filterMap fun ((x,y) : Int × Int) =>
    let (a,b,q) := ((k.1+x,k.2),(k.1,k.2+y),(k.1+x,k.2+y))
    if near.contains a && near.contains b && (n.links a).contains q && (n.links b).contains q then some (q,diagonal) else none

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
defender sees `crowd` attackers at once within `warn` meters of the site. A crowd near several sites counts for the nearest one. A defender whose last stop is within `post` meters of the site keeps
this place until the plant.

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

/-- The key of two places in a table. A table looks only at the last bits of a number, and there `pair` holds only one of the places. `scramble` spreads both over all bits and never gives two pairs
the same key. -/
@[inline] private def Nav.key2 (a b : Int × Int) : UInt64 := Lab.scramble (Nav.pair a b)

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
  let id := Nav.key2 key.1 key.2
  match g.sight[id]? with
  | some s => (s,g)
  | none =>
    let (p,q) := (g.nav.place key.1,g.nav.place key.2)
    let s := m.level.sees (p + ⟨0,0,1.5⟩) (q + ⟨0,0,1.1⟩) || m.level.sees (q + ⟨0,0,1.5⟩) (p + ⟨0,0,1.1⟩)
    (s,{g with sight := g.sight.insert id s})

/-- The next place on the shortest way to a goal. With `local_` the way must be shorter than `2*help` meters. -/
private def turn (g : Ground) (goal k : Int × Int) (local_ : Bool := false) : (Int × Int) × Ground :=
  let id := Nav.key2 goal k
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
    (all.toArray.filterMap fun (k,d) => if k.1 % 2 = 0 && k.2 % 2 = 0 then some (d/speed,k) else none).qsort fun a b =>
      a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))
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

/-! ## One round in steps

`Ground` is no part of the state, so nothing holds a second reference to its tables while a step adds to them. -/

/-- The seconds of one tick. -/
private def dt : Float := 0.1

/-- One tick: the time, the number of all attackers and the players who are alive when it begins. The first players of a round are the attackers. -/
private structure Now where
  t : Float
  count : Nat
  attackers : List Nat
  defenders : List Nat

private def Now.team (k : Now) (i : Nat) : List Nat := if i < k.count then k.attackers else k.defenders
private def Now.rivals (k : Now) (i : Nat) : List Nat := if i < k.count then k.defenders else k.attackers

/-- The state of a round. -/
private structure Round where
  all : Array Actor
  dice : Lab.Dice
  out : Bout
  deaths : Array (Float × Vec × Bool) := #[]
  /-- The carrier of the bomb. Without a carrier the bomb lies at `bomb`. -/
  carrier : Option Nat
  bomb : Vec := {}
  /-- The seconds of work on the bomb, and whether somebody works in this tick. -/
  work : Float := 0
  works : Bool := false
  defused : Bool := false
  /-- The site to which the defenders go, and the time at which they begin. -/
  alarm : Option (Nat × Float) := none
  /-- Players who stand still to shoot in this tick. -/
  busy : List Nat := []

private def Round.actor (x : Round) (i : Nat) : Actor := x.all.getD i default
private def Round.put (x : Round) (i : Nat) (a : Actor) : Round := {x with all := x.all.set! i a}
/-- The result of a round that ends now. -/
private def Round.finish (x : Round) (attack : Bool) (t : Float) : Bout := {x.out with attack,time := t,deaths := x.deaths.toList}

/-- The site that holds a player at `p`. -/
private def site? (p : Vec) : Option Nat := m.sites.findIdx? (·.holds (p + ⟨0,0,0.5⟩))

/-- All players at their starts. Each stop moves by some random steps. -/
private def enter (g : Ground) (dice : Lab.Dice) : Array Actor × Lab.Dice := Id.run do
  let mut dice := dice
  let mut all := #[]
  for s in m.attack ++ m.defend do
    let mut stops := s.stops
    if 0 < m.scatter then
      let (moved,d) := s.stops.foldl (init := (([] : List (Vec × Float)),dice)) fun (out,d) (p,rest) =>
        let (p,d) := stray g m.scatter p d
        ((p,rest) :: out,d)
      dice := d
      stops := moved.reverse
    all := all.push {man := s,health := s.health,at_ := s.start,cell := g.nav.key s.start,stops}
  return (all,dice)

/-- The result, if the round ends at the begin of this tick. A team without players loses, but a planted bomb must still be defused. -/
private def over? (k : Now) (x : Round) : Option Bout :=
  if let some (_,at_) := x.out.plant then if at_ + m.fuse ≤ k.t || k.defenders.isEmpty then some (x.finish true k.t) else none
  else if k.attackers.isEmpty || m.time ≤ k.t then some (x.finish false k.t)
  else if k.defenders.isEmpty then some (x.finish true k.t) else none

/-- An attacker next to the bomb on the ground picks it up. An attacker in a site gives the alarm. -/
private def begin_ (k : Now) (x : Round) : Round :=
  let carrier := if x.out.plant.isNone && x.carrier.isNone then k.attackers.find? fun i => ((x.actor i).at_ - x.bomb).flat.length < 1.5 else x.carrier
  let alarm := if x.alarm.isNone then k.attackers.findSome? fun i => (m.site? (x.actor i).at_).map (·,k.t + m.call) else x.alarm
  {x with carrier,alarm}

/-! ### Shots -/

/-- The nearest enemy within the reach of the gun whom the player `i` sees, with the distance. With `counts` the answer also holds the places of all enemies in sight. -/
private def spot (k : Now) (all : Array Actor) (counts : Bool) (i : Nat) (g : Ground) : Option (Nat × Float) × List Vec × Ground := Id.run do
  let a := all.getD i default
  let mut g := g
  let mut target : Option (Nat × Float) := none
  let mut seen : List Vec := []
  for j in k.rivals i do
    let b := all.getD j default
    let d := (b.at_ - a.at_).length
    let near := target.all (d < ·.2) && d < a.man.gun.far
    if (near || counts) && !m.veiled k.t (a.at_ + ⟨0,0,1.5⟩) (b.at_ + ⟨0,0,1.1⟩) then
      let (s,g') := m.look g a.cell b.cell
      g := g'
      if s && near then target := some (j,d)
      if s && counts then seen := b.at_ :: seen
  return (target,seen,g)

/-- A defender who sees a crowd of attackers near a site gives the alarm. If the crowd is near several sites, the alarm names the nearest one. -/
private def warned (t : Float) (seen : List Vec) (x : Round) : Round :=
  if !(m.crowd ≤ seen.length && 0 < m.crowd) then x else
  let near := m.sites.toList.zipIdx.filterMap fun (z,i) =>
    let l := (seen.map fun p => (p - z.at_).flat.length).filter (· < m.warn)
    if m.crowd ≤ l.length then some (i,l.foldl (· + ·) 0/l.length.toFloat) else none
  {x with alarm := (near.foldl (init := (none : Option (Nat × Float))) fun best (i,d) => if best.all (d < ·.2) then some (i,d) else best).map (·.1,t + m.call)}

/-- The player `i` aims at an enemy `d` meters away. After the time to react the answer is a shot with its chance. -/
private def aim (t : Float) (i : Nat) (d : Float) (x : Round) : Round × Option Float :=
  let a := x.actor i
  let gun := a.man.gun
  let x := {x with
    busy := if m.stand ≤ gun.chance d false then i :: x.busy else x.busy
    out := if x.out.contact.isNone then {x.out with contact := some t} else x.out}
  let ready := if t - a.saw < 1 then a.ready else max a.ready (t + if 1 ≤ t - a.moved then a.man.still else a.man.react)
  if ready ≤ t then (x.put i {a with saw := t,ready := t + gun.every},some (gun.chance d (t - a.moved < 0.3)))
  else (x.put i {a with saw := t,ready},none)

/-- Everybody looks for enemies. The answer holds the shots: the shooter, the target and the chance. -/
private def watch (k : Now) (g : Ground) (x : Round) : Array (Nat × Nat × Float) × Ground × Round := Id.run do
  let mut g := g
  let mut x := {x with busy := []}
  let mut shots := #[]
  for i in k.attackers ++ k.defenders do
    let (target,seen,g') := m.spot k x.all (k.count ≤ i && x.alarm.isNone) i g
    g := g'
    x := m.warned k.t seen x
    if let some (j,d) := target then
      let (x',shot) := m.aim k.t i d x
      x := x'
      if let some chance := shot then shots := shots.push (i,j,chance)
  return (shots,g,x)

/-- Shots of one moment count together, so both can die. -/
private def fire (shots : Array (Nat × Nat × Float)) (x : Round) : Round :=
  shots.foldl (init := x) fun x (i,j,chance) =>
    let (roll,dice) := x.dice.roll 1000000
    let x := {x with dice}
    if roll.real < chance*1000000 then
      let damage := (x.actor i).man.gun.damage
      {x with all := x.all.modify j fun b => {b with health := b.health - damage*(1-b.man.armor)}}
    else x

/-- Count the deaths of this tick. A dead carrier drops the bomb. -/
private def bury (k : Now) (x : Round) : Round :=
  (k.attackers ++ k.defenders).foldl (init := x) fun x i =>
    let a := x.actor i
    if 0 < a.health then x else
    let x := {x with deaths := x.deaths.push (k.t,a.at_,decide (i < k.count))}
    if x.carrier == some i then {x with carrier := none,bomb := a.at_,work := 0} else x

/-! ### Movement -/

/-- The carrier works on the plant in the site `here`. -/
private def plants (t : Float) (here : Nat) (at_ : Vec) (x : Round) : Round :=
  let work := x.work + dt
  if m.plant ≤ work then {x with out := {x.out with plant := some (here,t)},alarm := some (here,t + m.call),bomb := at_,work := 0,works := false}
  else {x with work,works := true}

/-- A defender works on the planted bomb. -/
private def defuses (x : Round) : Round :=
  let work := x.work + dt
  {x with work,works := true,defused := m.defuse ≤ work}

/-- The player `i` is the attacker nearest to the bomb on the ground. -/
private def fetches (k : Now) (i : Nat) (x : Round) : Bool := i < k.count && x.out.plant.isNone && x.carrier.isNone &&
  let d (j : Nat) := ((x.actor j).at_ - x.bomb).length
  k.attackers.all fun j => j == i || d i < d j || (d i == d j && i < j)

/-- The alarm calls the defender `i`. Before the plant a defender whose own place, the last stop, is near the site stays there. -/
private def called (k : Now) (i : Nat) (x : Round) : Bool := k.count ≤ i && x.alarm.any fun (site,at_) => at_ ≤ k.t &&
  (x.out.plant.isSome || (m.sites[site]?).any fun z =>
    let man := (x.actor i).man
    m.post < (z.at_ - ((man.stops.getLast?).map (·.1)).getD man.start).flat.length)

/-- The nearest teammate who fights within `help` meters. -/
private def friend? (k : Now) (g : Ground) (i : Nat) (x : Round) : Option Vec :=
  let a := x.actor i
  ((k.team i).foldl (init := (none : Option (Vec × Float))) fun best j =>
    let b := x.actor j
    let d := (b.at_ - a.at_).length
    if j != i && x.busy.contains j && 0 < b.health && d < m.help && best.all (d < ·.2) then some (g.nav.place b.cell,d) else best).map (·.1)

/-- The goal of a player without a fight nearby: the bomb, an attacked site or the next stop. The carrier goes to the nearest site after the last stop. -/
private def goal? (i : Nat) (fetch called : Bool) (x : Round) : Option Vec :=
  let a := x.actor i
  if fetch then some x.bomb
  else if called then if x.out.plant.isSome then some x.bomb else x.alarm.bind fun (site,_) => (m.sites[site]?).map (·.at_)
  else if x.carrier == some i && a.stops.isEmpty && x.out.plant.isNone then
    (m.sites.toList.map (·.at_)).foldl (fun (best : Option Vec) p => if best.all fun q => (p - a.at_).length < (q - a.at_).length then some p else best) none
  else (a.stops.head?).map (·.1)

/-- Wait at a stop, then choose the next one. -/
private def rest (i : Nat) (x : Round) : Round :=
  let a := x.actor i
  let time : Float := ((a.stops.head?).map (·.2)).getD 0
  let a := {a with settled := a.settled || a.stops.length ≤ 1}
  x.put i (if time ≤ a.wait then {a with stops := a.stops.drop 1,wait := 0} else {a with wait := a.wait + dt})

/-- Walk to the next place on the shortest way to the cell `to`. With `close` the way stays near a teammate. -/
private def walk (t : Float) (i : Nat) (to : Int × Int) (close : Bool) (g : Ground) (x : Round) : Ground × Round :=
  let a := x.actor i
  let (next,g) := m.turn g to a.cell close
  if next == a.cell then (g,x) else
  let aim := g.nav.place next
  let d := aim - a.at_
  let long := m.level.runner.speed*dt
  let there := d.length ≤ long
  (g,x.put i {a with at_ := if there then aim else a.at_ + d.unit.scale long,cell := if there then next else a.cell,moved := t})

/-- One player works on the bomb, rests or walks. A player who stands still to shoot does nothing else. -/
private def act (k : Now) (i : Nat) (g : Ground) (x : Round) : Ground × Round :=
  let a := x.actor i
  if a.health ≤ 0 || x.busy.contains i then (g,x) else
  let here := if x.out.plant.isNone && x.carrier == some i then m.site? a.at_ else none
  if let some here := here then (g,m.plants k.t here a.at_ x)
  else if x.out.plant.isSome && k.count ≤ i && (a.at_ - x.bomb).flat.length < 1.5 && !x.works then (g,m.defuses x)
  else
    let fetch := fetches k i x
    let called := m.called k i x
    let friend := if !a.settled || fetch || called then none else m.friend? k g i x
    match friend <|> m.goal? i fetch called x with
    | none => (g,x)
    | some goal =>
      let to := g.nav.key goal
      if a.cell == to then (g,if !fetch && !called && friend.isNone then rest i x else x)
      else m.walk k.t i to friend.isSome g x

/-- Play one round. The result also holds the lines of sight for the next round. -/
def play (g : Ground) (dice : Lab.Dice) : Bout × Ground := Id.run do
  let count := m.attack.length
  let (all,dice) := m.enter g dice
  let mut g := g
  let mut x : Round := {all,dice,out := {attack := false,time := m.time},carrier := if count = 0 then none else some 0}
  for n in [0:parts ((m.time + m.fuse + 1)/dt)] do
    let alive (l : List Nat) := l.filter fun i => 0 < (x.actor i).health
    let k : Now := {t := n.real*dt,count,attackers := alive (List.range count),defenders := alive (List.range' count (x.all.size-count))}
    if let some out := m.over? k x then return (out,g)
    let (shots,g',x') := m.watch k g (m.begin_ k x)
    g := g'
    x := {bury k (fire shots x') with works := false}
    for i in k.attackers ++ k.defenders do
      (g,x) := m.act k i g x
      if x.defused then return (x.finish false k.t,g)
    if !x.works then x := {x with work := 0}
  return ({x.out with deaths := x.deaths.toList},g)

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
