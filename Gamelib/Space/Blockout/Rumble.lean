import Gamelib.Core.Decimal
import Gamelib.Space.Blockout.Rumble.Rules
import Gamelib.Verification.Balance.Sample

/-! A physical brawl of everybody against everybody, or of teams, on the solids of a level: pushes that depend on the mass, knockouts, grabs,
throws over an edge, weapons on the floor, a storm, wind and items that a team carries.

Lengths are meters, times are seconds, masses are kilograms and pushes are kilogram meters per second. Each fighter moves with `Blockout.stepPlayer`, so
floors, edges, walls, ice, belts, trains, vanishing floors and tilting decks act as in every other level. A fighter is an upright body without limbs. The
model has no ragdoll, no climb back over an edge and no hold on a ledge. A blow passes through a thin wall. -/

namespace Gamelib.Blockout.Rumble

/-! ## The ground around a fighter -/

private def World.frame (w : World) (c : Scene) : Frame := (((w.bodies[c.index]?).join).map (·.frame)).getD c.next

private def depths : Array Float := #[0.0,0.5,1.0,1.5,2.0]
/-- A body at `p` stands or falls at most two meters to a solid that does not hurt. -/
def stands (scene : Array Scene) (w : World) (p : Vec) : Bool :=
  scene.any fun c => c.solid.kind.stands && !c.solid.hurts && !w.absent c.index &&
    let f := World.frame w c
    let d := p - f.at_
    let far := c.reach + 2.4
    -- One ball around all five places rejects most solids.
    d.dot d ≤ far*far && !c.misses f p.x p.y (p.z-1) 1.301 && depths.any fun d => !c.misses f p.x p.y (p.z-d) 0.3 && (c.touch f (p - ⟨0,0,d⟩) 0.3).isSome

/-- A solid that hurts comes nearer than `gap` to the middle of a body at `p`. -/
private def menaced (scene : Array Scene) (w : World) (p : Vec) (gap : Float) : Bool :=
  scene.any fun c => c.solid.hurts && !w.absent c.index && (c.touch (World.frame w c) (p + ⟨0,0,0.8⟩) gap).isSome

/-- The direction and the distance of the nearest place without ground, up to `most` meters away. A wall in the way that is higher than a fighter who carries somebody closes a direction. A place outside `ring` counts as an edge too. -/
def brink (scene : Array Scene) (w : World) (p : Vec) (ring : Option (Vec × Float)) (most : Nat := 14) : Option (Vec × Float) := Id.run do
  let mut open_ := Vec.compass
  for k in [1:most+1] do
    let mut next := #[]
    for d in open_ do
      let q := p + d.scale k.real
      if ring.any (fun (c,r) => r < (q - c).flat.length) || !stands scene w q then return some (d,k.real)
      if !scene.any (fun c => c.solid.kind == .block && !w.absent c.index && (c.touch (World.frame w c) (q + ⟨0,0,2⟩) 0.2).isSome) then next := next.push d
    open_ := next
  return none

/-! ## State -/

private inductive Mood where
  | free
  | windup (blow : Blow) (armed : Bool) (left : Float) (dir : Vec)
  | rest (left : Float)
  deriving Inhabited

private structure Man where
  p : Player
  /-- The fighter is not in the arena. -/
  gone : Bool := false
  back : Float := 1e9
  wits : Float
  energy : Float
  /-- The end of the sleep. -/
  wakes : Float := -1
  asleep : Bool := false
  shield : Float := -1
  naps : Nat := 0
  mood : Mood := .free
  /-- The weapon with the hits that are left and the number of the pickup. -/
  armed : Option (Weapon × Nat × Nat) := none
  /-- The last pickup and the time until which an exit counts for it. -/
  spent : Option (Nat × Float) := none
  /-- The body in the hands, and the holder of this fighter. -/
  holds : Option Nat := none
  heldBy : Option Nat := none
  strain : Float := 0
  grabs : Float := 0
  /-- The time at which a holder throws somebody who is awake, also far from an edge. -/
  nerve : Float := 0
  hurt : Float := -100
  foe : Option (Nat × Float) := none
  risk : Float := -100
  frost : Float := 0
  item : Option Nat := none
  plan : Input := {}
  tired : Bool := false
  /-- The place and the time of the last progress, and the end of a detour. -/
  seen : Vec × Float := ({},0)
  detour : Vec × Float := ({},-1)
  ground : Vec
  deriving Inhabited

/-- A holder lets this fighter go. -/
private def Man.loose (m : Man) : Man := {m with heldBy := none,strain := 0}

private inductive Act where
  | none
  | blow (b : Blow) (armed : Bool) (dir : Vec)
  | grab (who : Nat)
  | throw (dir : Vec)

/-- Everything of an arena that all rounds share: the solids at each step without the weight of the fighters. -/
structure Stage where
  beats : Array Beat
  deriving Inhabited

/-- Compute the movement of the solids once for many rounds. -/
def stage (a : Rumble) : Stage := ⟨a.level.beats (parts (a.time/a.level.tick) + parts (2/a.level.tick) + 1)⟩

/-- The side of each seat. A seat without a team gets a number of its own. -/
def sides (seats : Array Seat) : Array Nat := seats.zipIdx.map fun (s,i) => s.team.getD (100+i)

/-- The nearest opponent of fighter `i`, who stands `here`. The leader `crown` comes before all others. A body in the arms of somebody else is no target. -/
private def rival (men : Array Man) (side : Array Nat) (i : Nat) (here : Vec) (crown : Option Nat) : Option (Nat × Float) :=
  let own := side.getD i 0
  let foe (j : Nat) (o : Man) : Bool := !o.gone && j != i && side.getD j 0 != own && o.heldBy.isNone
  let leader := crown.bind fun c => (men[c]?).bind fun o => if foe c o then some (c,(o.p.at_ - here).flat.length) else none
  leader <|> (List.range men.size).foldl (init := none) fun best j =>
    match men[j]? with
    | some o =>
      if foe j o && (o.p.at_.z - here.z).abs < 3 then
        let d := (o.p.at_ - here).flat.length - (if o.asleep then 1.5 else 0)
        if best.all (d < ·.2) then some (j,d) else best
      else best
    | none => best

/-- The first safe direction near the wish `e`. A direction is safe if ground follows, the storm stays away and no solid that hurts comes near. `scene` holds the solids now, `after` gives them some seconds
later, `away` is the wind, and `ring` holds the middle of the storm, its radius now and its radius after `look` seconds. Ice carries the fighter on. -/
private def steer (body : Runner) (p : Player) (scene : Array Scene) (world : World) (after : Float → Array Scene) (look : Float) (away : Vec) (hurting : Bool)
    (ring : Option (Vec × Float × Float)) (middle e : Vec) : Vec :=
  let here := p.at_
  let speed := body.speed
  let keep := max 0 (1 - p.grip)
  let safe (d : Vec) : Bool :=
    let near := here + (p.velocity.scale (0.5*keep) + d.scale (speed*0.35*(1 - 0.6*keep)) + away.scale 0.5)
    let far := near + d.scale (speed*0.15)
    stands scene world far && stands (after look) world near &&
      ring.all (fun (c,_,r) => (near - c).flat.length + 0.5 ≤ r) &&
      (!hurting || [0.0,0.35,0.7,look].all fun s => !menaced (after s) world (near + d.scale (speed*0.5*(min s 0.7))) (body.radius + 0.4))
  if safe e then e else
    let home := (middle - here).flat.unit
    let choice := #[Vec.veer e 45,Vec.veer e (-45),{},Vec.veer e 90,Vec.veer e (-90),home,-e] ++ Vec.compass
    (choice.find? safe).getD (if ring.any fun (c,r,_) => r < (here - c).flat.length + 1 then home else e)

/-- Of `k` fighters from number `j` on, how many come before the first one that is near enough to a body at `x`, `y` and `z` for a push. This loop runs for all pairs on each tick, so it makes no object. -/
private def crowd (seats : @& Array Seat) (men : @& Array Man) (x y z radius : Float) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,j =>
    match men[j]?,seats[j]? with
    | some o,some s =>
      let gap := radius + s.fighter.body.radius
      if !o.gone && (o.p.at_.x - x).abs < gap && (o.p.at_.y - y).abs < gap && (o.p.at_.z - z).abs < 1.4 then 0 else crowd seats men x y z radius k (j+1) + 1
    | _,_ => crowd seats men x y z radius k (j+1) + 1

/-- Fighters `i` and `j` push each other apart if their bodies meet. The lighter one moves more. -/
private def pushed (s r : Seat) (i j : Nat) (x y : Man) (men : Array Man) : Array Man :=
  let d := y.p.at_ - x.p.at_
  let gap := s.fighter.body.radius + r.fighter.body.radius
  if !(d.flat.length < gap) then men else
    let e := d.flat.unitOr ⟨1,0,0⟩ 1e-6
    let (ma,mb) := (s.fighter.body.mass,r.fighter.body.mass)
    let share := mb/(ma+mb)
    let v := min 0 ((y.p.velocity - x.p.velocity).dot e)
    let way := min (gap - d.flat.length) 0.1
    (men.set! i {x with p := {x.p with at_ := x.p.at_ - e.scale (way*share),velocity := x.p.velocity + e.scale (v*share)}}).set! j
      {y with p := {y.p with at_ := y.p.at_ + e.scale (way*(1-share)),velocity := y.p.velocity - e.scale (v*(1-share))}}

/-- All bodies push each other apart. -/
private def apart (seats : Array Seat) (men : Array Man) : Array Man := Id.run do
  let mut men := men
  for i in [0:men.size] do
    let mut j := i+1
    -- Each turn of this loop finds the next pair, so it needs at most as many turns as there are fighters.
    for _ in [i+1:men.size] do
      if men.size ≤ j then break
      let (some x,some s) := (men[i]?,seats[i]?) | break
      if x.gone || x.heldBy.isSome then break
      j := j + crowd seats men x.p.at_.x x.p.at_.y x.p.at_.z s.fighter.body.radius (men.size-j) j
      let some y := men[j]? | break
      let some r := seats[j]? | break
      if y.heldBy.isNone then men := pushed s r i j x y men
      j := j+1
  return men

/-! ## State of play -/

/-- The goal of a round with items. Without nests nobody carries anything. -/
private structure Haul where
  pile : Array Vec := #[]
  nests : Array Zone := #[]
  mass : Float := 0
  need : Nat := 0
  back : Float := 0
  ahead : Array Nat := #[]
  deriving Inhabited

/-- Everything that stays the same during a round. -/
private structure Arena where
  a : Rumble
  st : Stage
  seats : Array Seat
  crown : Option Nat
  side : Array Nat
  /-- The level with the body of each fighter. -/
  levels : Array Blockout
  drops : Array Drop
  gusts : Array Gust
  haul : Haul
  /-- The middle of the storm, and the place to which fighters return. -/
  eye : Vec
  middle : Vec
  hurting : Bool
  /-- Only solids near a fighter matter for its step. Portals and doors with plates need all solids. -/
  plain : Bool

/-- One tick: its number, its time, the solids and the storm. -/
private structure Moment where
  t : Nat
  now : Float
  beat : Beat
  scene : Array Scene
  ring : Option (Vec × Float)

/-- A weapon on the floor with its hits. `drop` is the drop that made it, and it vanishes at `until_`. -/
private structure Litter where
  weapon : Weapon
  uses : Nat
  at_ : Vec
  drop : Option Nat := none
  until_ : Float := 1e9
  deriving Inhabited

/-- A round while it runs. -/
private structure Game where
  dice : Lab.Dice
  out : Round
  left : Array (Nat × Float × Exit) := #[]
  world : World
  men : Array Man
  pickups : Array Pickup := #[]
  loose : Array Litter := #[]
  /-- The time at which each drop gives its next weapon. -/
  due : Array Float
  items : Array Vec

namespace Game
@[inline] private def save (g : Game) (i : Nat) (m : Man) : Game := {g with men := g.men.set! i m}
@[inline] private def change (g : Game) (i : Nat) (f : Man → Man) : Game := {g with men := g.men.modify i f}
@[inline] private def pickup (g : Game) (k : Nat) (f : Pickup → Pickup) : Game := {g with pickups := g.pickups.modify k f}
/-- An item lies at this place. -/
@[inline] private def lay (g : Game) (k : Nat) (p : Vec) : Game := {g with items := g.items.set! k p}
/-- Somebody has this item in the hands. -/
private def carried (g : Game) (k : Nat) : Bool := g.men.any (·.item == some k)
end Game

variable (r : @& Arena) (x : @& Moment)

namespace Arena
private def dt : Float := r.a.level.tick
private def hauls : Bool := !r.haul.nests.isEmpty
private def radius (j : Nat) : Float := ((r.seats[j]?).map (·.fighter.body.radius)).getD 0.35
private def mass (j : Nat) : Float := ((r.seats[j]?).map (·.fighter.body.mass)).getD 60
private def start (i : Nat) : Vec := r.a.starts.getD (((r.seats[i]?).bind (·.start)).getD i) {}
/-- The nest that holds a place. -/
private def nest? (p : Vec) : Option Nat := r.haul.nests.findIdx? (·.holds (p + ⟨0,0,0.3⟩))
/-- The solids some seconds after step `t`. -/
private def after (t : Nat) (s : Float) : Array Scene := (r.st.beats.getD (t + (s/r.dt).toUInt64.toNat) default).scene
/-- The solids that matter for a step from `p`. -/
private def close (scene : Array Scene) (p : Vec) : Array Scene := if !r.plain then scene else scene.filter fun c =>
  let far := c.reach + 4
  let d := p - c.next.at_
  let e := p - c.now.at_
  d.dot d ≤ far*far || e.dot e ≤ far*far
end Arena

/-! ## The steps of a tick -/

/-- Weapons appear and vanish. -/
private def supply (g : Game) : Game := Id.run do
  let mut g := g
  for i in [0:r.drops.size] do
    if let some d := r.drops[i]? then
      if g.due.getD i 1e9 ≤ x.now then
        g := {g with loose := g.loose.push {weapon := d.weapon,uses := d.weapon.uses,at_ := d.at_,drop := some i},due := g.due.set! i 1e9}
  if g.loose.any (·.until_ ≤ x.now) then g := {g with loose := g.loose.filter (x.now < ·.until_)}
  return g

/-- A fighter who left the arena comes back to the start. -/
private def comeBack (i : Nat) (f : Brawler) (m : Man) : Man :=
  if x.now < m.back then m else
  let at_ := r.start i
  {p := {at_},wits := f.wits,energy := f.energy,ground := at_,seen := (at_,x.now),shield := x.now + r.a.sleep.shield,naps := m.naps}

/-- A sleep ends. Energy and wits come back. -/
private def recover (f : Brawler) (m : Man) : Man := Id.run do
  let mut m := m
  if m.asleep && m.wakes ≤ x.now then
    m := {m with asleep := false,wits := f.wits*r.a.sleep.wake,shield := x.now + r.a.sleep.shield,p := {m.p with down := 0},strain := 0}
  if !(m.mood matches .windup ..) && m.holds.isNone then m := {m with energy := min f.energy (m.energy + f.breath*r.dt)}
  if m.hurt + 2 < x.now && !m.asleep then m := {m with wits := min f.wits (m.wits + f.calm*r.dt)}
  return m

/-- Fighter `j` holds this fighter, who is awake and breaks free after some time. This also counts for a fighter who has just woken up in the arms of somebody. -/
private def struggle (j : Nat) (h : Man) (holder f : Brawler) (g : Game) (m : Man) : Game × Man :=
  if m.asleep then (g,m) else
  let m := {m with strain := m.strain + r.dt}
  if m.strain < r.a.grip.frees holder f then (g,m) else
  let away := (m.p.at_ - h.p.at_).flat.unitOr (-h.p.facing)
  ({g.save j {h with holds := none,grabs := x.now + r.a.grip.rest,mood := .rest 0.4} with out := {g.out with freed := g.out.freed+1}},
    {m.loose with shield := max m.shield (x.now + 0.5),p := {m.p with velocity := away.scale 2,down := 0}})

/-- A held body moves with its holder `j`: over the head, or over the ground behind the hands. The hands lose a body that hangs over an edge or stays behind a wall. -/
private def drag (i j : Nat) (h : Man) (holder f : Brawler) (over : Bool) (g : Game) (m : Man) : Game × Man :=
  if over then (g,{m with p := {m.p with at_ := h.p.at_ + ⟨0,0,holder.body.height + 0.05⟩,velocity := h.p.velocity,ground := none}}) else
  let gap := holder.body.radius + f.body.radius + 0.05
  let to := h.p.at_ + h.p.facing.scale gap - m.p.at_
  let v := to.flat.scale (min (1/r.dt) 8)
  let v := if 9 < v.length then v.unit.scale 9 else v
  let (p,world) := (r.levels.getD i r.a.level).stepPlayer (r.close x.scene m.p.at_) g.world {m.p with velocity := ⟨v.x,v.y,m.p.velocity.z⟩,down := 1} {}
  let g := {g with world}
  let m := {m with p := {p with down := 0,hits := m.p.hits}}
  if m.p.at_.z + 1 < h.p.at_.z || 1.5 < (m.p.at_ - h.p.at_).flat.length - gap then
    (g.save j {h with holds := none,grabs := x.now + r.a.grip.rest},m.loose)
  else (g,m)

/-! ## Decisions -/

/-- Carry the body `j` to the nearest edge, and throw it before it wakes up or breaks free. -/
private def carry (g : Game) (f : Brawler) (m : Man) (j : Nat) : Vec × Act :=
  let here := m.p.at_
  let body := (g.men[j]?).getD default
  let fast := r.a.grip.throw f.strength (r.mass j) body.asleep
  let late := if body.asleep then body.wakes - x.now < 0.4 else m.nerve ≤ x.now
  match brink x.scene g.world here x.ring with
  | some (e,far) => (e,if far ≤ 0.45*fast || late then .throw e else .none)
  | none => if late then ({},.throw m.p.facing) else ((here - r.middle).flat.unit,.none)

/-- The way of a fighter with an opponent at the distance `to`, with `near` meters between the bodies. An item of the round comes first unless an opponent stands beside it.
Without a weapon a nearer weapon comes first. A tired fighter withdraws. -/
private def approach (own : Nat) (g : Game) (m : Man) (sleeps : Bool) (to : Vec) (near : Float) : Vec := Id.run do
  let here := m.p.at_
  let mut want := if m.tired && !sleeps then (-to).unit + (r.middle - here).flat.unit.scale 0.8 else to
  if r.hauls && 1.5 < near then
    let mut item : Option (Vec × Float) := none
    for k in [0:g.items.size] do
      let p := g.items.getD k {}
      if r.nest? p != some own && !g.carried k then
        let d := (p - here).flat.length + (if (r.nest? p).isSome then 8 else 0)
        if item.all (d < ·.2) then item := some (p,d)
    if let some (p,_) := item then want := p - here
  else if m.armed.isNone && 1 < near then
    for l in g.loose do
      let d := (l.at_ - here).flat
      if d.length < to.length && d.length ≤ want.length && (l.at_.z - here.z).abs < 1.5 then want := d
  return want

/-- Grab the opponent `j` or use a random blow that reaches. `gap` lies between this fighter and the body of the opponent, and `near` between both bodies. -/
private def attack (seat : Seat) (m : Man) (j : Nat) (o : Man) (dir : Vec) (gap near : Float) (dice : Lab.Dice) : Act × Lab.Dice :=
  let f := seat.fighter
  let reaches := near ≤ r.a.grip.reach && m.grabs ≤ x.now
  if o.asleep then
    let (yes,dice) := dice.chance seat.pilot.finish
    (if reaches && yes then .grab j else .none,dice)
  else if !(o.shield ≤ x.now || near < 0.6) then (.none,dice) else
  let (yes,dice) := dice.chance seat.pilot.grab
  if yes && reaches && o.shield ≤ x.now && r.a.grip.effort ≤ m.energy then (.grab j,dice)
  else if m.tired then (.none,dice) else
  let ok (b : Blow) : Bool := b.effort ≤ m.energy && gap ≤ b.reach + b.lunge*b.windup*0.8 + 0.05
  match m.armed with
  | some (w,_,_) => (if ok w.blow then .blow w.blow true dir else .none,dice)
  | none =>
    let menu := f.blows.toArray.filter ok
    let (k,dice) := dice.roll menu.size
    (((menu[k]?).map fun b => .blow b false dir).getD .none,dice)

/-- The way and the attack of a fighter with free hands: an own item goes to the nest, then the opponent counts, then an item that lies around. -/
private def fight (i : Nat) (seat : Seat) (foe : Option (Nat × Man)) (g : Game) (m : Man) (dice : Lab.Dice) : Vec × Act × Man × Lab.Dice :=
  let here := m.p.at_
  let own := r.side.getD i 0
  if let some k := m.item then (((r.haul.nests[own]?).map (·.at_)).getD (g.items.getD k {}) - here,.none,m,dice)
  else if let some (j,o) := foe then
    let f := seat.fighter
    let to := (o.p.at_ - here).flat
    let gap := to.length - r.radius j
    let near := gap - f.body.radius
    let m := if m.energy < 0.15*f.energy then {m with tired := true} else if 0.5*f.energy ≤ m.energy then {m with tired := false} else m
    let want := approach r own g m o.asleep to near
    let (err,dice) := dice.roll 2001
    let dir := Vec.veer (to.unitOr m.p.facing) (seat.pilot.aim*(err.real/1000-1))
    let (act,dice) := if m.mood matches .free && (o.p.at_.z - here.z).abs < 1.2 then attack r x seat m j o dir gap near dice else (.none,dice)
    (want,act,m,dice)
  else if r.hauls then
    let free := (Array.range g.items.size).filter fun k => r.nest? (g.items.getD k {}) != some own && !g.carried k
    ((free[0]?).elim {} (g.items.getD · {} - here),.none,m,dice)
  else (r.middle - here,.none,m,dice)

/-- Without progress for a second a fighter takes a detour to one side. -/
private def detour (want : Vec) (left busy : Bool) (m : Man) : Vec × Man :=
  let here := m.p.at_
  let m := if 0.6 < (here - m.seen.1).length || want.length < 0.5 || busy then {m with seen := (here,x.now)}
    else if m.seen.2 + 1 < x.now then {m with seen := (here,x.now),detour := (Vec.veer want (if left then 80 else -80),x.now + 0.7)} else m
  (if x.now < m.detour.2 then m.detour.1 else want,m)

/-- Choose an act and a plan for the way. Sometimes a player does something at random or does not look ahead. -/
private def decide (i : Nat) (seat : Seat) (g : Game) (m : Man) : Act × Man × Lab.Dice :=
  let pilot := seat.pilot
  let here := m.p.at_
  let busy := !(m.mood matches .free)
  let (spite,dice) := g.dice.chance pilot.grudge
  let foe := (rival g.men r.side i here (if spite then r.crown else none)).bind fun (j,_) => (g.men[j]?).map (j,·)
  let (want,act,m,dice) := match m.holds with
    | some j => let (want,act) := carry r x g seat.fighter m j; (want,act,m,dice)
    | none => fight r x i seat foe g m dice
  -- Without `hides` no dice roll, so the other pilots keep their results.
  let (hide,dice) := if pilot.hides = 0 then (false,dice) else dice.chance pilot.hides
  let (wild,dice) := dice.chance pilot.wild
  let (turn,dice) := dice.roll 360
  let want := if wild || hide then Vec.veer ⟨1,0,0⟩ turn.real else want
  let act := if hide then .none else act
  let act := match act with | .throw e => if wild then .throw (Vec.veer e (turn.real/4 - 45)) else act | _ => act
  let (want,m) := detour x want (turn < 180) busy m
  let e : Vec := if want.length < 0.3 then {} else want.flat.unit
  let (careful,dice) := dice.chance pilot.care
  let e := if !careful then e else
    let away := r.gusts.foldl (init := ({} : Vec)) fun v w => if w.blows (x.now + w.warn) || w.blows x.now then v + w.drift else v
    let limit := (r.a.storm.map (·.radius (x.now + pilot.look))).getD 1e9
    steer seat.fighter.body m.p x.scene g.world (r.after x.t) pilot.look away r.hurting (x.ring.map fun (c,far) => (c,far,limit)) r.middle e
  (act,{m with plan := {move := e,jump := m.p.ground.isSome && m.p.wall.isSome && x.now < m.detour.2 + 0.1}},dice)

/-! ## Acts -/

/-- Throw the body in the hands. -/
private def throw_ (i : Nat) (f : Brawler) (e : Vec) (g : Game) (m : Man) : Game × Man := Id.run do
  let some j := m.holds | return (g,m)
  let mut g := g
  if let some o := g.men[j]? then
    let fast := r.a.grip.throw f.strength (r.mass j) o.asleep
    let v := e.scale fast + m.p.velocity.flat.scale 0.5 + ⟨0,0,0.4*fast⟩
    g := g.save j {o.loose with foe := some (i,x.now),p := {o.p with velocity := v,ground := none,down := max o.p.down 0.5}}
    g := {g with out := {g.out with throws := g.out.throws+1}}
  return (g,{m with holds := none,grabs := x.now + r.a.grip.rest,mood := .rest 0.3})

/-- Take somebody into the arms. A body in the arms of the target is free now. The holder guesses how long the target needs to break free. -/
private def grab (i j : Nat) (f : Brawler) (g : Game) (m : Man) : Game × Man := Id.run do
  let some o := g.men[j]? | return (g,m)
  if o.heldBy.isSome then return (g,m)
  let mut g := g
  if let some k := o.holds then g := g.change k (·.loose)
  if let some k := o.item then g := g.lay k o.p.at_
  g := g.save j {o with heldBy := some i,strain := 0,holds := none,item := none,mood := .free,foe := some (i,x.now)}
  let (guess,dice) := g.dice.roll 100
  g := {g with dice,out := {g.out with grabs := g.out.grabs+1}}
  let frees := r.a.grip.frees f (((r.seats[j]?).map (·.fighter)).getD f)
  return (g,{m with nerve := x.now + frees*(0.6 + 0.8*guess.real/100),holds := some j,energy := max 0 (m.energy - r.a.grip.effort),mood := .free})

/-- Fighter `j` has lost all wits and falls asleep because of `cause`. The weapon falls to the floor, where it stays for ten seconds. -/
private def faint (j : Nat) (o : Man) (cause : Option Nat) (g : Game) : Game × Man :=
  let wakes := x.now + r.a.sleep.lasts o.naps
  let loose := match o.armed with
    | some (weapon,uses,_) => g.loose.push {weapon,uses,at_ := o.p.at_,until_ := x.now+10}
    | none => g.loose
  ({g with loose,out := {g.out with naps := ⟨j,x.now,wakes,cause⟩ :: g.out.naps}},{o with asleep := true,wakes,naps := o.naps+1,armed := none,wits := 0})

/-- The opponents whom a blow reaches. A single blow hits the nearest one. -/
private def reached (i : Nat) (b : Blow) (dir : Vec) (g : Game) (m : Man) : Array (Nat × Float) := Id.run do
  let own := r.side.getD i 0
  let mut struck : Array (Nat × Float) := #[]
  for j in [0:g.men.size] do
    if let some o := g.men[j]? then
      if !o.gone && j != i && r.side.getD j 0 != own && m.holds != some j then
        let d := o.p.at_ - m.p.at_
        if d.z.abs < 1.2 && d.struck dir b.reach b.degrees (r.radius j) then struck := struck.push (j,d.flat.length)
  return if b.single then struck.foldl (init := #[]) fun l x => if l.all fun y => x.2 < y.2 then #[x] else l else struck

/-- A blow hits fighter `j`: it pushes the body, ends a hold, drops an item and takes wits. A weapon loses one of its hits. -/
private def hit (i j : Nat) (b : Blow) (armed : Bool) (dir : Vec) (g : Game) (m : Man) : Game × Man := Id.run do
  let now := x.now
  let some o := g.men[j]? | return (g,m)
  let d := (o.p.at_ - m.p.at_).flat
  let away := if d.length < 0.01 then dir else (d.unit + dir).unit
  let v := b.speed (r.mass j)
  let mut o := o
  let mut m := m
  let mut g := {g with out := {g.out with hits := (i,b.name) :: g.out.hits}}
  if let some k := o.holds then
    g := g.change k fun q => {q.loose with p := {q.p with velocity := {}}}
    o := {o with holds := none,grabs := now + r.a.grip.rest}
  if let some k := o.item then
    g := g.lay k o.p.at_
    o := {o with item := none}
  if o.heldBy.isNone then
    o := {o with p := {o.p with velocity := o.p.velocity + away.scale v + ⟨0,0,b.lift*v⟩,ground := if 0.5 < b.lift*v then none else o.p.ground,down := max o.p.down b.stagger}}
  o := {o with mood := .free,foe := some (i,now),hurt := now}
  if armed then
    if let some (w,uses,k) := m.armed then
      g := g.pickup k fun p => {p with hits := p.hits+1}
      m := {m with armed := if uses ≤ 1 then none else some (w,uses-1,k),spent := some (k,now + r.a.credit)}
  if !o.asleep && o.shield ≤ now then
    o := {o with wits := o.wits - b.daze}
    if o.wits ≤ 0 then
      if armed then if let some (k,_) := m.spent then g := g.pickup k fun p => {p with naps := p.naps+1}
      (g,o) := faint r x j o (some i) g
  return (g.save j o,m)

/-- A blow in progress goes on and hits at its end. The answer is also the speed of a lunge. -/
private def swing (i : Nat) (g : Game) (m : Man) : Game × Man × Option Vec := Id.run do
  match m.mood with
  | .free => return (g,m,none)
  | .rest l => return (g,{m with mood := if l ≤ r.dt then .free else .rest (l-r.dt)},none)
  | .windup b armed l dir =>
    let lunge := if 0 < b.lunge then some (dir.scale b.lunge) else none
    if r.dt < l then return (g,{m with mood := .windup b armed (l-r.dt) dir},lunge)
    let mut m := {m with mood := .rest b.recover}
    let mut g := g
    for (j,_) in reached r i b dir g m do (g,m) := hit r x i j b armed dir g m
    return (g,m,lunge)

/-! ## Movement -/

/-- The body for the next step. A load in the hands slows it down and adds its mass while it does not stand by itself. -/
private def loaded (i : Nat) (f : Brawler) (g : Game) (m : Man) : Blockout :=
  let lv := r.levels.getD i r.a.level
  let load : Float := match m.holds with
    | some j => r.mass j
    | none => if m.item.isSome then r.haul.mass else 0
  let held (test : Man → Bool) : Bool := m.holds.any fun j => (g.men[j]?).any test
  let pace := (if load ≤ 0 then 1 else max 0.2 (1 - r.a.grip.load*load/(max 1 f.strength))) * (if let some (w,_) := m.armed then w.pace else 1) *
    (if held (!·.asleep) then r.a.grip.awake else 1)
  if load ≤ 0 && pace == 1 then lv else
    {lv with runner := {f.body with mass := f.body.mass + (if held (·.p.ground.isNone) then load else 0),speed := f.body.speed*pace}}

/-- The wind moves a fighter. A light one goes further. -/
private def blown (f : Brawler) (m : Man) (p : Player) : Man × Player := Id.run do
  let mut m := m
  let mut p := p
  for w in r.gusts do
    if w.blows x.now then
      let v := w.drift.scale (60/(max 1 f.body.mass))
      p := if p.ground.isSome then {p with base := p.base + v} else {p with velocity := p.velocity + v.scale (2*r.dt)}
      if p.ground.isNone || m.asleep || 1 < v.length then m := {m with risk := x.now}
  return (m,p)

/-- A solid knocked the fighter down. The hands lose a body or an item, and the hit takes wits. -/
private def crushed (i : Nat) (g : Game) (m : Man) : Game × Man := Id.run do
  let asleep := m.asleep
  let mut g := g
  let mut m := {m with risk := x.now,hurt := x.now,mood := .free}
  if let some j := m.holds then
    g := g.change j (·.loose)
    m := {m with holds := none}
  if let some k := m.item then
    g := g.lay k m.p.at_
    m := {m with item := none}
  if m.shield ≤ x.now && !asleep then
    m := {m with wits := m.wits - r.a.crush}
    if m.wits ≤ 0 then (g,m) := faint r x i m none g
  return (g,m)

/-- One step on the solids, with the plan, a lunge and the wind. -/
private def walk (i : Nat) (f : Brawler) (lunge : Option Vec) (g : Game) (m : Man) : Game × Man :=
  let lv := loaded r i f g m
  let p := if m.asleep then {m.p with down := max m.p.down (2*r.dt)} else m.p
  let plan : Input := if m.asleep || lunge.isSome then {} else if m.mood matches .rest _ then {m.plan with move := m.plan.move.scale 0.4} else m.plan
  let p := match lunge with
    | some v => if p.down ≤ 0 then {p with velocity := ⟨v.x,v.y,p.velocity.z⟩,facing := v.unit} else p
    | none => p
  let (m,p) := blown r x f m p
  let (q,world) := lv.stepPlayer (r.close x.scene p.at_) g.world p plan
  let g := {g with world}
  let m := {m with p := q,plan := if m.plan.jump && q.ground.isNone then {m.plan with jump := false} else m.plan}
  let (g,m) := if p.hits < q.hits then crushed r x i g m else (g,m)
  (g,if q.ground.isSome then {m with ground := q.at_} else m)

/-- Take a weapon or an item within one meter. An item that reaches the own nest stays there. -/
private def collect (i : Nat) (g : Game) (m : Man) : Game × Man := Id.run do
  let own := r.side.getD i 0
  let here := m.p.at_
  let mut g := g
  let mut m := m
  if !m.asleep && m.p.down ≤ 0 && m.holds.isNone then
    if m.armed.isNone && m.item.isNone then
      if let some k := g.loose.findIdx? fun l => (l.at_ - here).length < 1 then
        if let some l := g.loose[k]? then
          g := {g with loose := g.loose.eraseIdx! k,pickups := g.pickups.push {weapon := l.weapon.name,who := i,time := x.now}}
          if let some n := l.drop then g := {g with due := g.due.set! n (x.now + ((r.drops[n]?).map (·.every)).getD 1e9)}
          m := {m with armed := some (l.weapon,l.uses,g.pickups.size-1)}
    if r.hauls && m.item.isNone then
      if let some k := (List.range g.items.size).find? fun k =>
          let p := g.items.getD k {}
          (p - here).length < 1 && r.nest? p != some own && !g.carried k then
        m := {m with item := some k}
  if let some k := m.item then
    g := g.lay k here
    if r.nest? here == some own then m := {m with item := none}
  return (g,m)

/-- The reason why the fighter leaves the arena now: too much time in the storm or a fall. The last opponent who touched the fighter counts for `credit` seconds. -/
private def exit? (g : Game) (m : Man) : Option Exit :=
  let blame (danger : Bool) : Exit := match m.foe with
    | some (j,t) => if x.now - t ≤ r.a.credit then .beaten j else if danger then .danger else .slip
    | none => if danger then .danger else .slip
  if m.p.at_.z < r.a.level.floorAt x.t then some (blame (x.now - m.risk ≤ r.a.credit || !stands x.scene g.world m.ground))
  else if x.ring.isSome && (r.a.storm.map (·.bear)).getD 0 ≤ m.frost && x.ring.any (fun (c,far) => far < (m.p.at_ - c).flat.length) then some (blame true)
  else none

/-- A fighter leaves the arena. An exit counts for the weapon of the opponent. An item that falls with its carrier returns to the pile. -/
private def leave (i : Nat) (why : Exit) (g : Game) (m : Man) : Game × Man := Id.run do
  let mut g := {g with left := g.left.push (i,x.now,why)}
  if let .beaten j := why then
    if let some (k,until_) := (g.men[j]?).bind fun o => if let some (_,_,k) := o.armed then some (k,1e9) else o.spent then
      if x.now ≤ until_ then g := g.pickup k fun p => {p with outs := p.outs+1}
  if let some j := m.holds then g := g.change j fun o => {o.loose with foe := some (i,x.now)}
  if let some k := m.item then g := g.lay k (r.haul.pile.getD k {})
  return (g,{m with gone := true,holds := none,item := none,armed := none,asleep := false,back := if r.hauls then x.now + r.haul.back else 1e9})

/-- Everything that fighter `i` does in one tick. -/
private def turn (i : Nat) (g : Game) : Game := Id.run do
  let some seat := r.seats[i]? | return g
  let some m := g.men[i]? | return g
  let f := seat.fighter
  if m.gone then return if m.back ≤ x.now then g.save i (comeBack r x i f m) else g
  let mut g := g
  let mut m := recover r x f m
  if let some j := m.heldBy then
    let some h := g.men[j]? | return g
    let holder := ((r.seats[j]?).map (·.fighter)).getD f
    (g,m) := struggle r x j h holder f g m
    if m.heldBy.isSome then
      (g,m) := drag r x i j h holder f (m.asleep && f.body.mass ≤ holder.strength) g m
      return g.save i m
  if !m.asleep && m.p.down ≤ 0 && (x.t + 3*i) % (max 1 (parts (seat.pilot.delay/r.dt))) = 0 then
    let (act,m',dice) := decide r x i seat g m
    m := m'
    g := {g with dice}
    match act with
    | .none => pure ()
    | .throw e => (g,m) := throw_ r x i f e g m
    | .grab j => (g,m) := grab r x i j f g m
    | .blow b armed dir => m := {m with mood := .windup b armed b.windup dir,energy := m.energy - b.effort}
  let (g',m',lunge) := swing r x i g m
  (g,m) := walk r x i f lunge g' m'
  (g,m) := collect r x i g m
  if x.ring.any fun (c,far) => far < (m.p.at_ - c).flat.length then m := {m with frost := m.frost + r.dt}
  if let some why := exit? r x g m then (g,m) := leave r x i why g m
  return g.save i m

/-- A fighter from number `i` on is in the arena and belongs to another side than `s`. -/
private def others (s : Nat) (men : @& Array Man) (side : @& Array Nat) : Nat → Nat → Bool
  | 0,_ => false
  | k+1,i => (match men[i]?,side[i]? with | some m,some t => !m.gone && t != s | _,_ => false) || others s men side k (i+1)

/-- The result if the round ends after this tick, the last one of the round with `final`. -/
private def finish? (final : Bool) (g : Game) : Option Round :=
  -- Only the end of the round needs the lists.
  let out (_ : Unit) : Round := {g.out with out := g.left.toList,pickups := g.pickups.toList}
  if r.hauls then
    let count := r.haul.nests.mapIdx fun k _ => r.haul.ahead.getD k 0 + (List.range g.items.size).countP fun n => r.nest? (g.items.getD n {}) == some k && !g.carried n
    let out (u : Unit) : Round := {out u with nests := count.toList}
    if let some k := count.findIdx? (r.haul.need ≤ ·) then some {out () with won := some k}
    else if final then
      let top := count.foldl max 0
      some {out () with stalled := true,won := if count.countP (· == top) = 1 then count.findIdx? (· == top) else none}
    else none
  else
    -- The side of the first fighter in the arena. The round goes on as long as somebody of another side is there too.
    let first := (g.men.findIdx? (!·.gone)).bind (r.side[·]?)
    match first with
    | none => some (out ())
    | some s => if others s g.men r.side g.men.size 0 then none else some {out () with won := some s}

/-- The arena of a round in which the storm closes around `eye`. -/
private def Arena.of (a : Rumble) (st : Stage) (seats : Array Seat) (crown : Option Nat) (eye : Vec) : Arena := {
  a,st,seats,crown,eye
  side := sides seats
  levels := seats.map fun s => {a.level with runner := s.fighter.body}
  drops := a.drops.toArray
  gusts := a.gusts.toArray
  haul := match a.goal with
    | .haul pile nests mass need back ahead => {pile := pile.toArray,nests,mass,need,back,ahead}
    | .last => {}
  middle := if a.storm.isSome then eye else (a.starts.foldl (fun (p q : Vec) => p + q) {}).scale (1/(max 1 a.starts.size.real))
  hurting := a.level.solids.any (·.hurts)
  plain := a.level.solids.all fun s => s.pressed.isEmpty && !(s.kind matches .portal _)}

/-- The fighters at their starts. Each start moves at random if there is ground. -/
private def gather (a : Rumble) (st : Stage) (seats : Array Seat) (dice : Lab.Dice) : Array Man × Lab.Dice := Id.run do
  let world := a.level.begin_
  let first := (st.beats.getD 0 default).scene
  let mut dice := dice
  let mut men : Array Man := #[]
  for (s,i) in seats.zipIdx do
    let (x,d) := dice.roll 201
    let (y,d) := d.roll 201
    dice := d
    let at_ := a.starts.getD (s.start.getD i) {}
    let moved := at_ + ⟨a.scatter*(x.real/100-1),a.scatter*(y.real/100-1),0⟩
    let at_ := if stands first world moved then moved else at_
    men := men.push {p := {at_},wits := s.fighter.wits,energy := s.fighter.energy,ground := at_,seen := (at_,0)}
  return (men,dice)

/-- Play one round. `crown` is the leader of the match, whom fighters with a `grudge` prefer. The same dice give the same round.
A fighter who carries somebody goes to the nearest edge and throws. Other fighters take a weapon that is nearer than every opponent, go to the nearest opponent, use a random blow that reaches, and
withdraw below 15 percent of their energy until they have half of it again. They know no routes. They walk around an obstacle by chance and jump at it. They do not plan, bluff or make pacts, so all rates of these rounds
compare versions of a design and do not predict real players. -/
def round (a : Rumble) (st : Stage) (seats : Array Seat) (dice : Lab.Dice := .ofSeed 1) (crown : Option Nat := none) : Round := Id.run do
  let last := parts (a.time/a.level.tick)
  let (men,dice) := gather a st seats dice
  let (k,dice) := dice.roll ((a.storm.map (·.ends.length)).getD 1)
  let r := Arena.of a st seats crown ((a.storm.bind (·.ends[k]?)).getD {}).flat
  let mut g : Game := {dice,men,out := {side := r.side},world := a.level.begin_,due := r.drops.map (·.first),items := r.haul.pile}
  for t in [0:last] do
    let now := t.real*r.dt
    let beat := st.beats.getD t default
    let x : Moment := {t,now,beat,scene := beat.at_ g.world,ring := a.storm.map fun s => (r.eye,s.radius now)}
    g := supply r x g
    for k in [0:g.men.size] do g := turn r x ((t+k) % g.men.size) g
    g := {g with men := apart seats g.men}
    g := {g with world := a.level.stepBodies (beat.at_ g.world) g.world (some beat.calm),out := {g.out with time := now+r.dt}}
    if let some out := finish? r (t+1 = last) g then return out
  return {g.out with stalled := true,out := g.left.toList,pickups := g.pickups.toList}

/-! ## Many rounds -/

/-- Play `runs` rounds in parallel, with the seeds from `first` on. `cast` gives the seats of each round, in the order of the starts. The result holds the seats too, so that you can count by character,
start place or pilot. -/
def play (a : Rumble) (runs : Nat) (cast : Nat → Lab.Dice → Array Seat) (first : Nat := 0) (tasks : Nat := 8) : List (Array Seat × Round) :=
  Lab.sweepWith runs (tasks := tasks) (fun _ => let a := {a with level := a.level.copy}; (a,a.stage)) fun (a,st) k =>
    let seats := cast (first+k) (.ofSeed (2*(first+k)+1000003))
    (seats,a.round st seats (.ofSeed (first+k)))

end Gamelib.Blockout.Rumble
