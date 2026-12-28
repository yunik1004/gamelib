import Gamelib.Core.Decimal
import Gamelib.Space.Blockout.Trek

/-! Let enemies patrol, give chase and fight on a level with real distances. -/

namespace Gamelib.Blockout

/-- A strong attack that is ready again after `every` seconds. It is first ready at `first`. With
`shot` it sends a missile at this speed. -/
structure Skill where
  damage : Float
  reach : Float
  every : Float
  first : Float := 0
  element : String := ""
  shot : Float := 0
  deriving Repr, Inhabited

/-- Medicine: `amount` points after `time` seconds without a move, `uses` times, below `under`
points of health. -/
structure Heal where
  amount : Float
  uses : Nat
  time : Float := 1
  under : Float
  deriving Repr, Inhabited

/-- Health, a basic attack and skills. Lengths are meters and times are seconds. An attack starts within
`reach`, hits after `windup` if the target is still within `reach`, and ends after `recover`. A
fighter prefers the first ready skill in its list. `weak` multiplies the damage of an element.
`combo` lists factors for basic attacks in a row. The pause follows the last one.
A skill ends the row, so the next basic attack has the first factor.
`shot` is the speed of the missiles of the basic attack. Without it the attack hits at once.
`drop` is the gravity of its missiles, and the fighter aims higher to match it. With `lead` the fighter
aims at the place that a target with a steady speed reaches. -/
structure Fighter where
  health : Float
  damage : Float
  reach : Float := 2
  windup : Float := 0.6
  recover : Float := 0.8
  speed : Float := 4.5
  element : String := ""
  shot : Float := 0
  drop : Float := 0
  lead : Bool := false
  skills : List Skill := []
  weak : List (String × Float) := []
  combo : List Float := [1]
  heal : Option Heal := none
  deriving Repr, Inhabited

/-- Damage after the weakness of the target. -/
def Fighter.takes (f : Fighter) (element : String) (damage : Float) : Float :=
  damage * ((f.weak.find? (·.1 == element)).map (·.2)).getD 1

/-- A hit with `second` on a target that carries `first` multiplies the damage and clears the target.
A target carries the last element for `lasts` seconds. The target cannot act or walk for `stops`
seconds, for example because it is frozen. -/
structure Reaction where
  first : String
  second : String
  factor : Float
  lasts : Float := 8
  stops : Float := 0
  deriving Repr, BEq, Inhabited

/-- The factor of a hit, the element that the target carries afterwards and the seconds of its stop. `carried` holds an
element and the time of its hit. -/
def react (rules : List Reaction) (carried : String × Float) (element : String) (now : Float) :
    Float × (String × Float) × Float :=
  if element == "" then (1,carried,0) else
  match rules.find? fun r => r.first == carried.1 && r.second == element && now - carried.2 ≤ r.lasts with
  | some r => (r.factor,("",0),r.stops)
  | none => (1,(element,now),0)

/-- The reach, the damage and the element of the next attack at a distance, and the skill number.
`ready` lists the times at which the skills are ready. -/
private def Fighter.choose (f : Fighter) (ready : Array Float) (now distance : Float) :
    Option (Float × Float × String × Float × Option Nat) :=
  match f.skills.zipIdx.find? fun (s,i) => ready.getD i 0 ≤ now && distance ≤ s.reach*0.9 with
  | some (s,i) => some (s.reach,s.damage,s.element,s.shot,some i)
  | none => if distance ≤ f.reach*0.9 then some (f.reach,f.damage,f.element,f.shot,none) else none

/-- An enemy on patrol. It chases a player whom it sees or who comes within two meters. Behind a
wall it takes the shortest way over the ground. It gives up `lose` seconds after it last saw the player,
or `leash` meters from its patrol. Then it walks back and regains its health. -/
structure Foe where
  patrol : Guard
  fighter : Fighter
  lose : Float := 4
  leash : Float := 30
  deriving Repr, Inhabited

/-- What the player does. `follow` plays a script of a search. `visit` walks the shortest way over
the ground to each place and waits there for some seconds. `attack` runs to the nearest
enemy, strikes and steps back from `dodge` of 100 attacks. -/
inductive Stance where
  | follow (journey : Trek.Journey) (script : List Trek.Leg)
  | visit (stops : List (Vec × Float))
  | attack (dodge : Nat)
  deriving Repr, Inhabited

/-- `chased` gives the time of each new chase. `lost` counts the enemies that gave up. -/
structure Clash where
  health : Float
  kills : Nat
  chased : List Float
  lost : Nat
  time : Float
  at_ : Vec
  /-- The player has reached all marks or has no enemy left. -/
  won : Bool
  deriving Repr, Inhabited

/-- A partner who attacks the nearest enemy. -/
structure Ally where
  fighter : Fighter
  start : Vec
  dodge : Nat := 50
  deriving Repr, Inhabited

/-- Places around a point where a walker can stand, one meter apart, with the height of the ground. -/
structure Nav where
  origin : Vec
  floor : Std.HashMap (Int × Int) Float
  /-- Pairs of next places with a thin wall or a high edge between them, in both orders. -/
  shut : Std.HashSet ((Int × Int) × (Int × Int)) := ∅
  deriving Inhabited

namespace Nav
def key (n : Nav) (p : Vec) : Int × Int :=
  ((p.x - n.origin.x).round.toInt64.toInt,(p.y - n.origin.y).round.toInt64.toInt)
def place (n : Nav) (k : Int × Int) : Vec :=
  ⟨n.origin.x + .ofInt k.1,n.origin.y + .ofInt k.2,n.floor.getD k n.origin.z⟩
def around (k : Int × Int) : List (Int × Int) := [(k.1+1,k.2),(k.1-1,k.2),(k.1,k.2+1),(k.1,k.2-1)]

/-- Next places that a walker reaches in one step. -/
def links (n : Nav) (k : Int × Int) : List (Int × Int) := (around k).filter fun q => n.floor.contains q && !n.shut.contains (k,q)

/-- Steps to a place from all places of the map. -/
def field (n : Nav) (goal : Int × Int) : Std.HashMap (Int × Int) Nat := Id.run do
  if !n.floor.contains goal then return ∅
  let mut far : Std.HashMap (Int × Int) Nat := .ofList [(goal,0)]
  let mut queue := #[goal]
  let mut i := 0
  while h : i < queue.size do
    let k := queue[i]
    let d := far.getD k 0
    for q in n.links k do
      if !far.contains q then
        far := far.insert q (d+1)
        queue := queue.push q
    i := i+1
  return far

/-- The next place on the way from a point. The point itself is the result without a way. -/
def next (n : Nav) (way : Std.HashMap (Int × Int) Nat) (p : Vec) : Vec :=
  let at_ := n.key p
  let best := (n.links at_).foldl (init := (way[at_]?,at_)) fun (best,k) q =>
    match way[q]? with
    | some e => if best.all (e < ·) then (some e,q) else (best,k)
    | none => (best,k)
  if best.1.isSome && best.2 != at_ then n.place best.2 else p
end Nav

/-- Explore the ground from a point up to `radius` meters away. The walker climbs and drops at most
one meter per step. Only solids that never move count, without the `removed` ones. -/
def nav (g : Blockout) (origin : Vec) (radius : Float) (removed : List Nat := []) : Nav := Id.run do
  let still := (Scene.fixed g).filter fun c => !c.moves && c.solid.kind.stands && !removed.contains c.index
  let r := g.runner.radius
  let gap (p : Vec) : Float := still.foldl (init := 1e9) fun m c =>
    let ball := (p - c.now.at_).length - c.reach
    if m < ball then m else min m (c.solid.shape.gap (c.now.toLocal p)).1
  -- Lower a ball onto the ground, then test the rest of the body.
  let stand (x y z : Float) : Option Float := Id.run do
    let mut low := z + 1.1
    for _ in [0:40] do
      let d := gap ⟨x,y,low+r⟩ - r
      if d < 0.03 then
        if d < -0.1 then return none
        let clear := r - 0.05 ≤ gap ⟨x,y,low+g.runner.height-r+0.05⟩
        return if clear then some low else none
      low := low - d
      if low < z - 1.1 then return none
    return none
  let mut map : Nav := {origin,floor := ∅}
  let some z := stand origin.x origin.y origin.z | return map
  map := {map with floor := map.floor.insert (0,0) z}
  let mut queue := #[((0 : Int),(0 : Int))]
  let mut i := 0
  while h : i < queue.size do
    let k := queue[i]
    let p := map.place k
    for q in Nav.around k do
      if let some z := map.floor[q]? then
        let to := map.place q
        if 1.1 < (z-p.z).abs || gap ⟨(p.x+to.x)/2,(p.y+to.y)/2,max p.z z + g.runner.height/2⟩ ≤ 0.1 then
          map := {map with shut := (map.shut.insert (k,q)).insert (q,k)}
      else
        let x := origin.x + .ofInt q.1
        let y := origin.y + .ofInt q.2
        if (x-origin.x)*(x-origin.x) + (y-origin.y)*(y-origin.y) ≤ radius*radius then
          if let some z := stand x y p.z then
            -- A thin wall between the two places blocks the step.
            if 0.1 < gap ⟨(p.x+x)/2,(p.y+y)/2,max p.z z + g.runner.height/2⟩ then
              map := {map with floor := map.floor.insert q z}
              queue := queue.push q
    i := i+1
  return map

private inductive Mood where
  | patrol
  | chase
  | windup (left : Float) (dodged : Bool) (reach damage : Float) (element : String) (shot : Float)
  | recover (left : Float)
  | home
  deriving Inhabited

/-- The state that players, partners and enemies share. -/
private structure Vitals where
  health : Float
  /-- The number of the next attack in a row. -/
  combo : Nat := 0
  /-- The times at which the skills are ready. -/
  ready : Array Float
  /-- The element of the last hit and its time. -/
  carried : String × Float := ("",0)
  /-- The time at which a stop ends. -/
  frozen : Float := 0
  /-- The way to the last goal of a detour. -/
  goal : Int × Int := (0,0)
  way : Std.HashMap (Int × Int) Nat := ∅
  deriving Inhabited

/-- Take a hit at the time `now`. -/
private def Vitals.hurt (b : Vitals) (f : Fighter) (rules : List Reaction) (element : String) (damage now : Float) : Vitals :=
  let (factor,carried,stops) := react rules b.carried element now
  {b with health := b.health - f.takes element (damage*factor),carried,frozen := max b.frozen (if 0 < stops then now+stops else 0)}

/-- The next place on the way around the walls from `p` to `to`. The body keeps its last way unless `renew` holds. -/
private def Vitals.seek (b : Vitals) (map : Nav) (p to : Vec) (renew : Bool) : Vitals × Vec :=
  let goal := map.key to
  let b := if renew || b.way.isEmpty then {b with goal,way := map.field goal} else b
  (b,map.next b.way p)

private structure Beast extends Vitals where
  player : Player
  mood : Mood := .patrol
  /-- The time at which the enemy last saw a player, and the number of that player. -/
  saw : Float := 0
  prey : Nat := 0
  deriving Inhabited

/-- The player has number zero. Partners follow. -/
private structure Member extends Vitals where
  state : Trek.State
  fighter : Fighter
  dodge : Nat
  /-- Seconds until the attack hits, until the pause ends and until the medicine works. -/
  swing : Float := 0
  rest : Float := 0
  cure : Float := 0
  blade : Float × Float × String × Float := (0,0,"",0)
  used : Nat := 0
  /-- The straight line to the target is free. -/
  clear : Bool := false
  deriving Inhabited

/-- The start velocity of a missile over the way `to`. -/
def Fighter.launch (f : Fighter) (shot : Float) (to velocity : Vec) : Vec :=
  let time := max 0.01 (to.length/shot)
  let to := if f.lead then to + velocity.flat.scale time else to
  to.scale (1/time) + ⟨0,0,f.drop*time/2⟩

/-- A missile with its gravity `drop`. `enemy` tells who sent it, and `dodged` tells that its target steps aside. -/
private structure Missile where
  at_ : Vec
  velocity : Vec
  left : Float
  damage : Float
  element : String
  enemy : Bool
  target : Nat
  dodged : Bool := false
  drop : Float := 0
  deriving Inhabited

/-- The factor of the attack number `n` in a row, and whether it ends the row. -/
private def Fighter.row (f : Fighter) (n : Nat) : Float × Bool :=
  (f.combo.getD n 1,f.combo.length ≤ n+1)

/-! ## State of play -/

/-- Everything that stays the same during a fight on a trek. -/
private structure Meeting where
  t : Trek
  foes : Array Foe
  stance : Stance
  start : Vec
  hides : List Zone
  reactions : List Reaction
  /-- The script of the player and the marks on the way, if the player follows a script. -/
  acts : Array Trek.Act := #[]
  marks : Array Vec := #[]
  near : Float := 0
  /-- The places that the player visits, with the time at each one, and the radius of a map that holds all of them. -/
  stops : Array (Vec × Float) := #[]
  wide : Float := 0
  /-- Steps between two looks. -/
  every : Nat

/-- A fight while it runs. -/
private structure Fray where
  team : Array Member
  world : World
  beasts : Array Beast
  /-- The map around the patrol of each enemy, the map around the start, and the solids that were gone or open when they were made. -/
  navs : Array (Option Nav)
  field : Option Nav := none
  opened : List Nat := []
  missiles : Array Missile := #[]
  chased : Array Float := #[]
  lost : Nat := 0
  /-- The player entered a hiding place without a witness. -/
  hidden : Bool := false
  rng : UInt64
  /-- For visits: the map, the way to each stop, the next stop and the time there. -/
  ground : Nav
  ways : Array (Std.HashMap (Int × Int) Nat)
  stop : Nat := 0
  stay : Float := 0

/-- One tick: its number, its time and the solids. -/
private structure Fray.Tick where
  n : Nat
  now : Float
  beat : Beat

variable (r : @& Meeting) (c : @& Fray.Tick)

namespace Fray
/-- The body of an enemy, with its feet at `at_`. -/
private def foe (x : Fray) (i : Nat) : Player := (x.beasts.getD i default).player
/-- The place of a player or a partner. -/
private def place? (x : Fray) (k : Nat) : Option Vec := (x.team[k]?).map (·.state.player.at_)
end Fray

/-- Seconds of one tick. -/
private def Meeting.dt : Float := r.t.level.tick

/-- The end of the fight and whether the player has won. -/
private def Meeting.over? (n : Nat) (x : Fray) : Option Bool :=
  match x.team[0]? with
  | none => some false
  | some lead =>
    if lead.health ≤ 0 || lead.state.drowned || lead.state.player.at_.z < r.t.level.floorAt n then some false else
    let done := match r.stance with
      | .follow .. => lead.state.mark == r.marks.size
      | .visit .. => x.stop == r.stops.size
      | .attack _ => x.beasts.all (·.health ≤ 0)
    if done then some true else none

/-- An open door gives new ways, so all maps start again. -/
private def Meeting.reopen (x : Fray) : Fray :=
  let away := x.world.removed ++ x.world.open_
  if away == x.opened then x else
  let x := {x with
    opened := away, navs := r.foes.map fun _ => none, field := none
    beasts := x.beasts.map ({· with way := ∅}), team := x.team.map ({· with way := ∅})}
  if r.stops.isEmpty then x else
  let ground := r.t.level.nav r.start r.wide away
  {x with ground,ways := r.stops.map fun (p,_) => ground.field (ground.key p)}

/-- Send a missile from the hand of a fighter at `p` to a body. It vanishes after one and a half times its reach. -/
private def Fray.shoot (x : Fray) (f : Fighter) (p : Vec) (to : Player) (reach damage : Float) (element : String) (speed : Float) (enemy : Bool) (target : Nat) (dodged : Bool) : Fray :=
  let from_ := p + ⟨0,0,1.2⟩
  {x with missiles := x.missiles.push ⟨from_,f.launch speed (to.at_ + ⟨0,0,1.2⟩ - from_) to.velocity,1.5*reach/speed,damage,element,enemy,target,dodged,f.drop⟩}

/-- A hit on enemy `i` or on member `k` of the team. -/
private def Meeting.woundFoe (i : Nat) (element : String) (damage : Float) (x : Fray) : Fray :=
  match r.foes[i]? with
  | some f => {x with beasts := x.beasts.modify i fun b => {b with toVitals := b.toVitals.hurt f.fighter r.reactions element damage c.now}}
  | none => x
private def Meeting.woundMember (k : Nat) (element : String) (damage : Float) (x : Fray) : Fray :=
  {x with team := x.team.modify k fun m => {m with toVitals := m.toVitals.hurt m.fighter r.reactions element damage c.now}}

/-! ## The player and the partners -/

/-- The nearest living enemy with its distance. -/
private def Fray.nearest (x : Fray) (p : Vec) : Option (Nat × Float) :=
  (List.range x.beasts.size).foldl (init := none) fun best i =>
    match x.beasts[i]? with
    | some b => if b.health ≤ 0 then best else
      let d := (b.player.at_ - p).length
      if best.all (d < ·.2) then some (i,d) else best
    | none => best

/-- The player goes from stop to stop and stays at each one for its time. -/
private def Meeting.visit (p : Vec) (x : Fray) : Trek.Act × Fray :=
  match r.stops[x.stop]? with
  | none => ({},x)
  | some (a,time) =>
    let to := (a - p).flat
    if to.length < 0.4 then
      let stay := x.stay + r.dt
      ({},if time ≤ stay then {x with stop := x.stop+1,stay := 0} else {x with stay})
    else
      let to := if to.length < 1.2 then to else x.ground.next (x.ways.getD x.stop ∅) p - p
      ({input := {move := to.flat.unit}},x)

/-- An enemy strikes member `k`, who sees the attack in time and steps back. -/
private def Fray.threat? (x : Fray) (k : Nat) (p : Vec) : Option Beast :=
  x.beasts.find? fun b => 0 < b.health && b.prey = k && match b.mood with
    | .windup _ dodged reach _ _ shot => dodged && shot = 0 && (b.player.at_ - p).length < reach + 0.7
    | _ => false

/-- The direction out of the line of a missile that comes near to member `k`. -/
private def Fray.aside? (x : Fray) (k : Nat) (p : Vec) : Option Vec :=
  (x.missiles.find? fun a => a.enemy && a.dodged && a.target = k && (a.at_ - p).length < 7 && 0 < a.velocity.dot (p - a.at_)).map fun a =>
    let side := (Vec.up.cross a.velocity.flat).unit
    if (p - a.at_).dot side < 0 then -side else side

/-- An attack of a member goes on. At its end it hits the target or sends a missile. -/
private def Meeting.swing (p : Vec) (target : Option (Nat × Float)) (m : Member) (x : Fray) : Member × Fray :=
  let left := m.swing - r.dt
  if 0 < left then ({m with swing := left},x) else
  let (factor,ends) := m.fighter.row m.combo
  let m := if ends then {m with swing := left,rest := m.fighter.recover,combo := 0} else {m with swing := left,combo := m.combo+1}
  match target with
  | none => (m,x)
  | some (i,d) =>
    let (reach,damage,element,shot) := m.blade
    (m,if 0 < shot then x.shoot m.fighter p (x.foe i) reach (damage*factor) element shot false i false
      else if d ≤ reach && m.clear then r.woundFoe c i element (damage*factor) x else x)

/-- Start an attack that reaches enemy `i`, or go to it. Without a free line the way goes around the walls. -/
private def Meeting.engage (p : Vec) (i : Nat) (d : Float) (m : Member) (x : Fray) : Trek.Act × Member × Fray :=
  if let some (reach,damage,element,shot,skill) := if m.clear then m.fighter.choose m.ready c.now d else none then
    let m := {m with swing := m.fighter.windup,blade := (reach,damage,element,shot)}
    let m := match skill with
      | some e => {m with ready := m.ready.set! e (c.now + ((m.fighter.skills[e]?).map (·.every)).getD 0),combo := m.fighter.combo.length}
      | none => m
    ({},m,x)
  else
    let foe := (x.foe i).at_
    if m.clear then ({input := {move := (foe - p).flat.unit}},m,x) else
    let map := x.field.getD (r.t.level.nav r.start 40 x.opened)
    let (vitals,next) := m.toVitals.seek map p foe (map.key foe != m.goal)
    ({input := {move := ((if next != p then next else foe) - p).flat.unit}},{m with toVitals := vitals},{x with field := some map})

/-- The choice of a member who fights: dodge, take medicine, finish an attack, rest or go for the nearest enemy, in this order. -/
private def Meeting.fight (k : Nat) (p : Vec) (m : Member) (x : Fray) : Trek.Act × Member × Fray :=
  let target := x.nearest p
  let m := if (c.n+k) % r.every != 0 then m else match target with
    | some (i,_) => {m with clear := r.t.level.sees (p + ⟨0,0,1.2⟩) ((x.foe i).at_ + ⟨0,0,1.2⟩) x.opened}
    | none => m
  if c.now < m.frozen then ({},m,x)
  else if let some b := x.threat? k p then
    -- Step back and give up the own action.
    ({input := {move := (p - b.player.at_).flat.unit}},{m with swing := 0,cure := 0,combo := 0},x)
  else if 0 < m.cure then
    let cure := m.cure - r.dt
    let more := (m.fighter.heal.map (·.amount)).getD 0
    ({},if cure ≤ 0 then {m with cure,health := min m.fighter.health (m.health + more),used := m.used+1} else {m with cure},x)
  else if let some side := x.aside? k p then ({input := {move := side}},m,x)
  else if 0 < m.swing then ({},r.swing c p target m x)
  else if 0 < m.rest then ({},{m with rest := m.rest - r.dt},x)
  else if m.fighter.heal.any fun h => m.health < h.under && m.used < h.uses then ({},{m with cure := (m.fighter.heal.map (·.time)).getD 0},x)
  else match target with
    | some (i,d) => r.engage c p i d m x
    | none => ({},m,x)

/-- Everything that member `k` of the team does in one tick. The player reaches the marks of a script in their order. -/
private def Meeting.member (k : Nat) (x : Fray) : Fray :=
  match x.team[k]? with
  | none => x
  | some m =>
    if m.health ≤ 0 then x else
    let p := m.state.player.at_
    let (act,m,x) := match r.stance with
      | .follow .. => if k = 0 then (r.acts.getD c.n ({} : Trek.Act),m,x) else r.fight c k p m x
      | .visit .. => if k = 0 then let (act,x) := r.visit p x; (act,m,x) else r.fight c k p m x
      | .attack _ => r.fight c k p m x
    let act : Trek.Act := if k = 0 && c.now < m.frozen then {} else act
    let s := r.t.move c.beat {m.state with world := {x.world with steps := c.n}} act
    let s := match r.marks[s.mark]? with
      | some a => if k = 0 && (a - s.player.at_).length < r.near && (s.mark+1 < r.marks.size || s.player.ground.isSome) then {s with mark := s.mark+1} else s
      | none => s
    {x with world := {s.world with steps := c.n},team := x.team.set! k {m with state := s}}

/-! ## The enemies -/

/-- Nobody sees the player in a hiding place, unless an enemy saw how the player entered it. -/
private def Meeting.hide (x : Fray) : Fray :=
  let covered := r.hides.any (·.holds ((x.place? 0).getD {}))
  let witness := x.beasts.any fun b => 0 < b.health && b.prey = 0 && c.now - b.saw < 0.4 && !(b.mood matches .patrol) && !(b.mood matches .home)
  {x with hidden := covered && (x.hidden || !witness)}

/-- An enemy looks for the nearest member of the team. A calm enemy sees only the cone in front of it, and everybody within two meters. An attack keeps its target. -/
private def Meeting.look (i : Nat) (f : Foe) (post : Vec) (b : Beast) (x : Fray) : Beast × Bool := Id.run do
  if (c.n+i) % r.every != 0 then return (b,false)
  let here := b.player.at_
  let calm := b.mood matches .patrol
  let facing := if calm then (f.patrol.pose c.now).2 else ((x.place? b.prey).getD post - here).unit
  let mut best : Option (Nat × Float) := none
  for k in [0:x.team.size] do
    let some m := x.team[k]? | continue
    if m.health ≤ 0 || (k = 0 && x.hidden) then continue
    let q := m.state.player.at_
    let to := q - here
    let d := to.length
    if d < (best.map (·.2)).getD 1e9 && d ≤ f.patrol.range && (d < 2 || !calm || to.within facing f.patrol.cone) && r.t.level.sees (here + ⟨0,0,1.5⟩) (q + ⟨0,0,1.2⟩) x.opened then
      best := some (k,d)
  match best with
  | some (k,_) => return ({b with saw := c.now,prey := if b.mood matches .windup .. then b.prey else k},true)
  | none => return (b,false)

/-- The way of enemy `i` around the walls to `to`, on a map around `post`. -/
private def Meeting.around (i : Nat) (f : Foe) (post to : Vec) (renew : Nav → Beast → Bool) (b : Beast) (x : Fray) : Vec × Beast × Fray :=
  let here := b.player.at_
  let map := (x.navs.getD i none).getD (r.t.level.nav post f.leash x.opened)
  let (vitals,next) := b.toVitals.seek map here to (renew map b)
  ((if next != here then next else to) - here,{b with toVitals := vitals},{x with navs := x.navs.set! i (some map)})

/-- Follow the prey. The enemy knows the place of the prey until it gives up. While it sees the prey, it starts an attack that reaches. -/
private def Meeting.chase (i : Nat) (f : Foe) (post : Vec) (prey : Member) (b : Beast) (x : Fray) : Vec × Beast × Fray := Id.run do
  let here := b.player.at_
  let goal := prey.state.player.at_
  let blind := c.now - b.saw
  let (want,b,x) := if 0.3 ≤ blind then r.around i f post goal (fun map b => map.key goal != b.goal) b x else (goal - here,b,x)
  if f.lose < blind || f.leash < (here - post).length || prey.health ≤ 0 || (b.prey = 0 && x.hidden) then
    return (want,{b with mood := .home,combo := 0},{x with lost := x.lost+1})
  if 0.3 ≤ blind then return (want,b,x)
  let some (reach,damage,element,shot,skill) := f.fighter.choose b.ready c.now (goal - here).length | return (want,b,x)
  let rng := draw x.rng
  let dodged := ((rng >>> 33).toNat % 100) < prey.dodge
  let factor := if skill.isSome then 1 else (f.fighter.row b.combo).1
  let b := {b with mood := .windup f.fighter.windup dodged reach (damage*factor) element shot}
  let b := match skill with
    | some k => {b with ready := b.ready.set! k (c.now + ((f.fighter.skills[k]?).map (·.every)).getD 0),combo := f.fighter.combo.length}
    | none => b
  return (want,b,{x with rng})

/-- An attack of an enemy ends: it sends a missile or hits the prey within its reach. After the last attack of a row the enemy rests. -/
private def Meeting.strike (f : Foe) (prey : Player) (reach damage : Float) (element : String) (shot : Float) (dodged : Bool) (b : Beast) (x : Fray) : Beast × Fray :=
  let here := b.player.at_
  let x := if 0 < shot then x.shoot f.fighter here prey reach damage element shot true b.prey dodged
    else if (prey.at_ - here).length ≤ reach && r.t.level.sees (here + ⟨0,0,1.2⟩) (prey.at_ + ⟨0,0,1.2⟩) x.opened then r.woundMember c b.prey element damage x
    else x
  (if (f.fighter.row b.combo).2 then {b with mood := .recover f.fighter.recover,combo := 0} else {b with mood := .chase,combo := b.combo+1},x)

/-- Go back to the patrol. There the enemy has its full health again. The way back avoids walls too, and a player whom the enemy sees near the patrol starts a new chase. -/
private def Meeting.home (i : Nat) (f : Foe) (post : Vec) (sees : Bool) (b : Beast) (x : Fray) : Vec × Beast × Fray :=
  let here := b.player.at_
  let (want,b,x) := if (post - here).flat.length < 1.5 then (post - here,{b with mood := .patrol,health := f.fighter.health},x)
    else r.around i f (f.patrol.pose 0).1 post (fun _ _ => (c.n+i) % (4*r.every) = 0) b x
  (want,if sees && (here - post).length < f.leash/2 then {b with mood := .chase} else b,x)

/-- Everything that enemy `i` does in one tick. Enemies jump at walls that they touch. -/
private def Meeting.enemy (i : Nat) (x : Fray) : Fray := Id.run do
  let some f := r.foes[i]? | return x
  let some b := x.beasts[i]? | return x
  if b.health ≤ 0 then return x
  let g := r.t.level
  let scene := c.beat.at_ x.world
  if c.now < b.frozen then
    let (player,_) := g.stepPlayer scene x.world b.player {}
    return {x with beasts := x.beasts.set! i {b with player}}
  let post := (f.patrol.pose c.now).1
  let here := b.player.at_
  let (b,sees) := r.look c i f post b x
  let some prey := x.team[b.prey]? | return x
  let (want,b,x) := match b.mood with
    | .patrol => if sees then (post - here,{b with mood := .chase},{x with chased := x.chased.push c.now}) else (post - here,b,x)
    | .chase => r.chase c i f post prey b x
    | .windup left dodged reach damage element shot =>
      let (b,x) := if left ≤ r.dt then r.strike c f prey.state.player reach damage element shot dodged b x
        else ({b with mood := .windup (left-r.dt) dodged reach damage element shot},x)
      ({},b,x)
    | .recover left => ({},{b with mood := if left ≤ r.dt then .chase else .recover (left-r.dt)},x)
    | .home => r.home c i f post sees b x
  let far := want.flat.length
  let move : Vec := if far < 0.1 then {} else want.flat.unit.scale (min 1 (far*2))
  let walk : Blockout := {g with runner := {g.runner with speed := f.fighter.speed}}
  let (player,_) := walk.stepPlayer scene x.world b.player {move,jump := b.player.wall.isSome}
  return {x with beasts := x.beasts.set! i {b with player}}

/-- Missiles stop at walls and at the first opponent. -/
private def Meeting.fly (x : Fray) : Fray := Id.run do
  let mut x := x
  let mut flying := #[]
  for a in x.missiles do
    let next := a.at_ + a.velocity.scale r.dt
    let hit (p : Vec) : Bool :=
      let e := (next - a.at_).unit
      let along := max 0 (min (next - a.at_).length ((p + ⟨0,0,1⟩ - a.at_).dot e))
      let d := p + ⟨0,0,1⟩ - (a.at_ + e.scale along)
      d.flat.length < 0.5 && d.z.abs < 1
    if a.left ≤ 0 || !r.t.level.sees a.at_ next x.world.removed then continue
    let target := if a.enemy then x.team.findIdx? fun m => 0 < m.health && hit m.state.player.at_
      else x.beasts.findIdx? fun b => 0 < b.health && hit b.player.at_
    match target with
    | none => flying := flying.push {a with at_ := next,left := a.left - r.dt,velocity := a.velocity - ⟨0,0,a.drop*r.dt⟩}
    | some k => x := if a.enemy then r.woundMember c k a.element a.damage x else r.woundFoe c k a.element a.damage x
  return {x with missiles := flying}

/-- The scene of a fight. A fighter starts with the full health and waits for the first use of each skill. -/
private def Meeting.of (t : Trek) (foes : List Foe) (start : Vec) (stance : Stance) (hides : List Zone) (reactions : List Reaction) : Meeting :=
  let r : Meeting := {t,foes := foes.toArray,stance,start,hides,reactions,every := max 1 (parts (0.2/t.level.tick).round)}
  match stance with
  | .follow j script => {r with acts := (script.flatMap fun l => List.replicate l.steps l.act).toArray,marks := j.marks.toArray,near := j.near}
  | .visit stops => {r with stops := stops.toArray,wide := stops.foldl (fun m (p,_) => max m (p - start).length) 0 + 15}
  | .attack _ => r

/-- Play a meeting with enemies. All fighters walk on the solids of the level, and walls stop
them. Fighters do not block each other. A new sight is checked five times per second. An enemy goes
for the nearest fighter whom it sees. Nobody sees a player in one of the `hides`, unless an enemy
sees how the player enters. Walls stop attacks, and partners walk around them. The meeting ends if the player has no health left. -/
def Trek.clash (t : Trek) (hero : Fighter) (foes : List Foe) (start : Vec) (stance : Stance)
    (time : Float := 60) (seed : Nat := 1) (allies : List Ally := []) (hides : List Zone := [])
    (reactions : List Reaction := []) : Clash := Id.run do
  let g := t.level
  let r := Meeting.of t foes start stance hides reactions
  let first (f : Fighter) : Array Float := (f.skills.map (·.first)).toArray
  let join (f : Fighter) (at_ : Vec) (dodge : Nat) : Member := {state := t.begin_ at_,fighter := f,dodge,health := f.health,ready := first f}
  let ground := if r.stops.isEmpty then default else g.nav start r.wide
  let mut x : Fray := {
    team := (join hero start (match stance with | .attack n => n | _ => 0) :: allies.map fun a => join a.fighter a.start a.dodge).toArray
    world := g.begin_, navs := r.foes.map fun _ => none, rng := .ofNat seed
    beasts := r.foes.map fun f => {player := {at_ := (f.patrol.pose 0).1},health := f.fighter.health,ready := first f.fighter}
    ground, ways := r.stops.map fun (p,_) => ground.field (ground.key p)}
  let mut n := 0
  let mut won := false
  for beat in g.beats (parts (time/g.tick)) do
    if let some w := r.over? n x then
      won := w
      break
    let c : Fray.Tick := {n,now := n.real*g.tick,beat}
    x := r.reopen x
    for k in [0:x.team.size] do x := r.member c k x
    x := r.hide c x
    for i in [0:x.beasts.size] do x := r.enemy c i x
    x := r.fly c x
    x := {x with world := g.stepBodies (beat.at_ x.world) {x.world with steps := n} (some beat.calm)}
    n := n+1
  let lead := x.team.getD 0 default
  return ⟨max 0 lead.health,x.beasts.countP (·.health ≤ 0),x.chased.toList,x.lost,n.real*g.tick,lead.state.player.at_,won⟩

/-- The smallest share of dodged attacks in steps of ten that wins in most of `tries` fights. -/
def Trek.dodgeNeeded (t : Trek) (hero : Fighter) (foes : List Foe) (start : Vec) (tries : Nat := 5)
    (time : Float := 60) : Option Nat :=
  ((List.range 11).map (·*10)).find? fun dodge =>
    tries < 2 * ((List.range' 1 tries).filter fun seed =>
      (t.clash hero foes start (.attack dodge) time seed).won).length

end Gamelib.Blockout
