import Gamelib.Space.Blockout.Play
import Gamelib.Verification.Balance.Sample

/-! A physical brawl of everybody against everybody, or of teams, on the solids of a level: pushes that depend on the mass, knockouts, grabs,
throws over an edge, weapons on the floor, a storm, wind and items that a team carries.

Lengths are meters, times are seconds, masses are kilograms and pushes are kilogram meters per second. Each fighter moves with `Blockout.stepPlayer`, so
floors, edges, walls, ice, belts, trains, vanishing floors and tilting decks act as in every other level. A fighter is an upright body without limbs. The
model has no ragdoll, no climb back over an edge and no hold on a ledge. A blow passes through a thin wall. -/

namespace Gamelib.Blockout

/-! ## Fighters, weapons and dangers -/

/-- One attack with the body or with a weapon. It hits `windup` seconds after its start, and the fighter rests for `recover` seconds afterwards.
It reaches bodies whose edge is at most `reach` from the center of the fighter and that lie within `degrees` around the aim. With `single` it hits only the nearest one.
`daze` takes wits from the target. A target without wits is knocked out. `push` divided by the mass of the target is the speed that the hit adds, and `lift` is the
share of this speed that goes up too. The target cannot act for `stagger` seconds. The fighter runs forward with `lunge` during the windup.
`effort` is the energy that the attack costs. -/
structure Rumble.Blow where
  name : String
  reach : Float := 1
  degrees : Float := 90
  windup : Float := 0.25
  recover : Float := 0.35
  effort : Float := 10
  daze : Float := 20
  push : Float := 150
  lift : Float := 0.2
  stagger : Float := 0.35
  lunge : Float := 0
  single : Bool := false
  deriving Repr, BEq, Inhabited

/-- A character. `body` gives the size, the mass and the speed. `strength` is the mass that the fighter can just lift over the head. `wits` and `energy` are
full at the start. The energy grows by `breath` per second while the fighter does not strike. The wits grow by `calm` per second after two
seconds without a hit. -/
structure Rumble.Brawler where
  name : String
  body : Runner := {}
  strength : Float := 80
  wits : Float := 100
  energy : Float := 100
  breath : Float := 15
  calm : Float := 5
  blows : List Blow
  deriving Repr, BEq, Inhabited

/-- A weapon that lies around. The owner can use its blow in place of the own ones. It breaks after `uses` hits. The owner walks with the share `pace` of the speed. -/
structure Rumble.Weapon where
  name : String
  blow : Blow
  uses : Nat := 5
  pace : Float := 1
  deriving Repr, BEq, Inhabited

/-- A place where a weapon appears `first` seconds after the start, and again `every` seconds after a fighter took it. -/
structure Rumble.Drop where
  weapon : Weapon
  at_ : Vec
  first : Float := 5
  every : Float := 20
  deriving Repr, Inhabited

/-- A storm that closes in. Its free circle shrinks from `wide` to `narrow` meters between `first` and `last`. The dice choose one of the `ends` as its center.
A fighter who has spent `bear` seconds outside in total leaves the round. The time in the arms of somebody else does not count. -/
structure Rumble.Storm where
  ends : List Vec
  wide : Float
  narrow : Float := 0
  first : Float := 15
  last : Float := 60
  bear : Float := 4
  deriving Repr, Inhabited

/-- Wind that blows for `lasts` seconds, first at `first` and then each `every` seconds. On the ground it carries a body of 60 kilograms along with the speed `drift`, like a
belt. Heavier bodies move less. In the air it adds twice this speed in each second. Fighters see it `warn` seconds before. -/
structure Rumble.Gust where
  drift : Vec
  first : Float := 10
  every : Float := 15
  lasts : Float := 3
  warn : Float := 1.5
  deriving Repr, Inhabited

/-- The rules of a knockout. The first one lasts `base` seconds, and each later one in the same round lasts `more` seconds longer, up to `most`. A hit during the sleep does not make it
longer. The fighter wakes with the share `wake` of the wits. For `shield` seconds after this no hit takes wits from the fighter and nobody can grab the fighter. -/
structure Rumble.Sleep where
  base : Float := 4
  more : Float := 1
  most : Float := 8
  wake : Float := 0.6
  shield : Float := 2
  deriving Repr, BEq, Inhabited

/-- The rules of a grab. The arms reach `reach` meters from edge to edge. A fighter who is awake breaks free after `hold` seconds, times the ratio of the two strengths. Somebody who sleeps cannot break free. A holder with enough
strength carries a sleeping body over the head. Otherwise the body drags on the ground. Somebody who is awake resists, so the pace of the holder and the throw have only the share `awake`. A body with the mass of the own strength takes away the share `load` of
the speed and flies away with `hurl` meters per second. A lighter one flies faster, up to `most`. A thrown body also rises with 40 percent of its speed. After a hold the
holder waits `rest` seconds for the next one. -/
structure Rumble.Grip where
  reach : Float := 0.5
  hold : Float := 2
  load : Float := 0.5
  hurl : Float := 5
  most : Float := 9
  awake : Float := 0.5
  rest : Float := 1.5
  effort : Float := 15
  deriving Repr, BEq, Inhabited

/-- The goal of a round.
* `last` ends when one fighter or one team is left. Nobody returns.
* `haul` ends when a team has `need` items in its nest. Zone `k` belongs to team `k`. Each item starts at a place of `pile` and has the mass `mass`. A hit makes the carrier drop it.
  A team can take items from another nest. A fighter who leaves the arena returns to the start after `back` seconds. Team `k` begins with `ahead[k]` items that count and that nobody can take.
  Use them for a smaller team. -/
inductive Rumble.Goal where
  | last
  | haul (pile : List Vec) (nests : Array Zone) (mass : Float) (need : Nat) (back : Float := 5) (ahead : Array Nat := #[])
  deriving Repr, Inhabited

/-- An arena with its rules. A solid with `hurts` takes `crush` wits. The round stops after `time` seconds without a winner, or with the team that has the most items. The speed of a
fighter comes from the character, and `level.runner` counts only for the checks of the level. `credit` is the time after a hit or a throw during which a fall counts for the attacker.
At the beginning each start moves by up to `scatter` meters along both axes if there is ground, so a rate does not depend on the exact place. -/
structure Rumble where
  name : String
  level : Blockout
  starts : Array Vec
  goal : Rumble.Goal := .last
  drops : List Rumble.Drop := []
  storm : Option Rumble.Storm := none
  gusts : List Rumble.Gust := []
  sleep : Rumble.Sleep := {}
  grip : Rumble.Grip := {}
  crush : Float := 60
  time : Float := 120
  credit : Float := 3
  scatter : Float := 1
  deriving Repr, Inhabited

/-- A simple computer player. It decides each `delay` seconds, and its direction is wrong by up to `aim` degrees. In `care` of 100 decisions it looks at the ground, the storm and the
trains ahead for `look` seconds. In `grab` of 100 chances it grabs somebody who is awake. It always grabs a sleeping body within reach if `finish` of 100 chances say so, and carries it to the nearest edge.
In `wild` of 100 decisions it runs anywhere. In `grudge` of 100 decisions it goes for the leader of the match. -/
structure Rumble.Pilot where
  delay : Float := 0.25
  aim : Float := 15
  care : Nat := 90
  look : Float := 1.2
  grab : Nat := 15
  finish : Nat := 80
  wild : Nat := 0
  grudge : Nat := 0
  deriving Repr, BEq, Inhabited

/-- A player of a round. Without a team everybody else is an opponent. -/
structure Rumble.Seat where
  fighter : Rumble.Brawler
  pilot : Rumble.Pilot := {}
  team : Option Nat := none
  /-- The number of the start. Without it seat `i` begins at start `i`. Set it for teams of different sizes, so that nobody begins beside the nest of the other team. -/
  start : Option Nat := none
  deriving Repr, Inhabited

/-! ## The result of a round -/

/-- Why a fighter left. `beaten` names the last attacker, whose hit, hold or throw was at most `credit` seconds ago. `danger` stands for the storm, the wind, a train or a floor that is gone. `slip` is an own mistake. -/
inductive Rumble.Exit where
  | beaten (by_ : Nat)
  | danger
  | slip
  deriving Repr, BEq, DecidableEq, Inhabited

/-- One knockout: the fighter, its start, its planned end and the attacker. -/
structure Rumble.Nap where
  who : Nat
  from_ : Float
  until_ : Float
  by_ : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- One use of a weapon by one owner. `outs` counts the fighters who left because of the owner while the owner had it, or up to `credit` seconds after its last hit. -/
structure Rumble.Pickup where
  weapon : String
  who : Nat
  time : Float
  hits : Nat := 0
  naps : Nat := 0
  outs : Nat := 0
  deriving Repr, BEq, Inhabited

/-- The result of a round. `side` is the team of each seat, or a number of its own. `won` is the side that won. It is `none` if the last fighters leave in the same step or if the time ends without a
winner. `out` lists who left in order, with the time and the reason. In a round with `haul` a fighter can leave more than once. `nests` counts the items. -/
structure Rumble.Round where
  won : Option Nat := none
  time : Float := 0
  /-- The time ended before the goal. -/
  stalled : Bool := false
  side : Array Nat := #[]
  out : List (Nat × Float × Exit) := []
  naps : List Nap := []
  pickups : List Pickup := []
  /-- Hits of each seat by the name of the blow. -/
  hits : List (Nat × String) := []
  grabs : Nat := 0
  /-- Grabs that ended because the target broke free. -/
  freed : Nat := 0
  throws : Nat := 0
  nests : List Nat := []
  deriving Repr, Inhabited

namespace Rumble

/-! ## Numbers that need no round -/

/-- The speed that a hit gives to a body of this mass. -/
def Blow.speed (b : Blow) (mass : Float) : Float := b.push/(max 1 mass)

/-- Meters that a hit moves a standing body on flat ground. The body flies, slides while it cannot act and then stops. It is an estimate for `gravity` and the
grip of the ground, and in the tests a body goes 55 to 90 percent of this way. On ice the way is much longer, because the body still slides when it can act again. -/
def Blow.shoves (b : Blow) (r : Runner) (gravity : Float := 18) (grip : Float := 1) : Float :=
  let v := b.speed r.mass
  let air := 2*b.lift*v/(max 0.1 gravity)
  let brake := max 0.01 (0.2*r.accel*grip)
  let slide := max 0 (min (v/brake) (b.stagger - air))
  let left := v - brake*slide
  v*air + v*slide - brake*slide*slide/2 + left*left/(2*max 0.01 (r.accel*grip))

/-- The speed of a throw. -/
def Grip.throw (g : Grip) (strength mass : Float) (asleep : Bool := true) : Float := min g.most (g.hurl*strength/(max 1 mass))*(if asleep then 1 else g.awake)

/-- Seconds until somebody who is awake breaks free. -/
def Grip.frees (g : Grip) (holder target : Brawler) : Float := g.hold*holder.strength/(max 1 target.strength)

/-- The seconds of the knockout number `n`, counted from zero. -/
def Sleep.lasts (s : Sleep) (n : Nat) : Float := min (max s.base s.most) (s.base + s.more*n.toFloat)

/-- The fewest hits of one blow that knock the target out, and the seconds from the start of the first one to the last hit. -/
def Blow.toSleep (b : Blow) (wits : Float) : Nat × Float :=
  if b.daze ≤ 0 then (0,1e9) else
    let n := max 1 (parts (wits/b.daze) 1000)
    (n,n.toFloat*(b.windup + b.recover) - b.recover)

/-- The same fighter with other wits, energy, strength and pushes. Use it to help a smaller team or a new player. -/
def Brawler.scale (f : Brawler) (tough strong : Float) : Brawler :=
  {f with wits := f.wits*tough,energy := f.energy*tough,strength := f.strength*strong,blows := f.blows.map fun b => {b with push := b.push*strong,daze := b.daze*strong}}

/-- The free radius of the storm at a time. -/
def Storm.radius (s : Storm) (now : Float) : Float :=
  if now ≤ s.first then s.wide else if s.last ≤ now then s.narrow else s.wide + (s.narrow - s.wide)*(now - s.first)/(s.last - s.first)

/-- The time since the start of the blow of the wind that is or was the last one. -/
private def Gust.age (g : Gust) (now : Float) : Float :=
  if now < g.first then -1 else let t := (now - g.first)/(max 0.1 g.every); (t - t.floor)*max 0.1 g.every

def Gust.blows (g : Gust) (now : Float) : Bool := let t := g.age now; 0 ≤ t && t < g.lasts

/-! ## The ground around a fighter -/

private def World.frame (w : World) (c : Scene) : Frame := (((w.bodies[c.index]?).join).map (·.frame)).getD c.next

/-- A body at `p` stands or falls at most two meters to a solid that does not hurt. -/
def stands (scene : Array Scene) (w : World) (p : Vec) : Bool :=
  scene.any fun c => c.solid.kind.stands && !c.solid.hurts && !w.absent c.index &&
    let f := World.frame w c
    let d := p - f.at_
    let far := c.reach + 2.4
    d.dot d ≤ far*far && [0.0,0.5,1.0,1.5,2.0].any fun d => (c.touch f (p - ⟨0,0,d⟩) 0.3).isSome

/-- A solid that hurts comes nearer than `gap` to the middle of a body at `p`. -/
private def menaced (scene : Array Scene) (w : World) (p : Vec) (gap : Float) : Bool :=
  scene.any fun c => c.solid.hurts && !w.absent c.index && (c.touch (World.frame w c) (p + ⟨0,0,0.8⟩) gap).isSome

private def compass : Array Vec := (Array.range 12).map fun i => let a := radians (30*i.toFloat); ⟨a.cos,a.sin,0⟩

/-- The direction and the distance of the nearest place without ground, up to `most` meters away. A wall in the way that is higher than a fighter who carries somebody closes a direction. A place outside `ring` counts as an edge too. -/
def brink (scene : Array Scene) (w : World) (p : Vec) (ring : Option (Vec × Float)) (most : Nat := 14) : Option (Vec × Float) := Id.run do
  let mut open_ := compass
  for k in [1:most+1] do
    let mut next := #[]
    for d in open_ do
      let q := p + d.scale k.toFloat
      if ring.any (fun (c,r) => r < (q - c).flat.length) || !stands scene w q then return some (d,k.toFloat)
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

private inductive Act where
  | none
  | blow (b : Blow) (armed : Bool) (dir : Vec)
  | grab (who : Nat)
  | throw (dir : Vec)

private def veer (d : Vec) (degrees : Float) : Vec :=
  let a := radians degrees
  ⟨d.x*a.cos - d.y*a.sin,d.x*a.sin + d.y*a.cos,0⟩

/-- Everything of an arena that all rounds share: the solids at each step without the weight of the fighters. -/
structure Stage where
  beats : Array Beat
  deriving Inhabited

/-- Compute the movement of the solids once for many rounds. -/
def stage (a : Rumble) : Stage := ⟨a.level.beats (parts (a.time/a.level.tick) + parts (2/a.level.tick) + 1)⟩

/-- The side of each seat. A seat without a team gets a number of its own. -/
def sides (seats : Array Seat) : Array Nat := seats.zipIdx.map fun (s,i) => s.team.getD (100+i)

/-- Play one round. `crown` is the leader of the match, whom fighters with a `grudge` prefer. The same dice give the same round.
A fighter who carries somebody goes to the nearest edge and throws. Other fighters take a weapon that is nearer than every opponent, go to the nearest opponent, use a random blow that reaches, and
withdraw below 15 percent of their energy until they have half of it again. They know no routes. They walk around an obstacle by chance and jump at it. They do not plan, bluff or make pacts, so all rates of these rounds
compare versions of a design and do not predict real players. -/
def round (a : Rumble) (st : Stage) (seats : Array Seat) (dice : Lab.Dice := .ofSeed 1) (crown : Option Nat := none) : Round := Id.run do
  let g := a.level
  let dt := g.tick
  let last := parts (a.time/dt)
  let side := sides seats
  let levels : Array Blockout := seats.map fun s => {g with runner := s.fighter.body}
  let mut dice := dice
  let mut out : Round := {side}
  let mut left : Array (Nat × Float × Exit) := #[]
  let mut world := g.begin_
  let mut men : Array Man := seats.zipIdx.map fun (s,i) =>
    let at_ := a.starts.getD (s.start.getD i) {}
    {p := {at_},wits := s.fighter.wits,energy := s.fighter.energy,ground := at_,seen := (at_,0)}
  let first := (st.beats.getD 0 default).scene
  for i in [0:men.size] do
    let (x,d) := dice.roll 201
    let (y,d) := d.roll 201
    dice := d
    if let some m := men[i]? then
      let at_ := m.p.at_ + ⟨a.scatter*(x.toFloat/100-1),a.scatter*(y.toFloat/100-1),0⟩
      if stands first world at_ then men := men.set! i {m with p := {m.p with at_},ground := at_,seen := (at_,0)}
  let mut pickups : Array Pickup := #[]
  -- Weapons on the floor: the weapon, its hits, its place, the drop that made it and the time at which it vanishes.
  let mut loose : Array (Weapon × Nat × Vec × Option Nat × Float) := #[]
  let mut due : Array Float := (a.drops.map (·.first)).toArray
  let drops := a.drops.toArray
  let gusts := a.gusts.toArray
  let (pile,nests,mass,need,back,ahead) := match a.goal with
    | .haul pile nests mass need back ahead => (pile.toArray,nests,mass,need,back,ahead)
    | .last => (#[],#[],0,0,0,#[])
  let hauls := !nests.isEmpty
  let mut items : Array Vec := pile
  let (k,d) := dice.roll ((a.storm.map (·.ends.length)).getD 1)
  dice := d
  let eye : Vec := ((a.storm.bind (·.ends[k]?)).getD {}).flat
  let middle : Vec := if a.storm.isSome then eye else (a.starts.foldl (fun (p q : Vec) => p + q) {}).scale (1/(max 1 a.starts.size.toFloat))
  let hurting := g.solids.any (·.hurts)
  -- Only solids near a fighter matter for its step. Portals and doors with plates need all solids.
  let plain := g.solids.all fun s => s.pressed.isEmpty && !(s.kind matches .portal _)
  let close (scene : Array Scene) (p : Vec) : Array Scene := if !plain then scene else scene.filter fun c =>
    let far := c.reach + 4
    let d := p - c.next.at_
    let e := p - c.now.at_
    d.dot d ≤ far*far || e.dot e ≤ far*far
  for t in [0:last] do
    let now := t.toFloat*dt
    let beat := st.beats.getD t default
    let scene := beat.at_ world
    let after (s : Float) : Array Scene := (st.beats.getD (t + (s/dt).toUInt64.toNat) default).scene
    let ring : Option (Vec × Float) := a.storm.map fun s => (eye,s.radius now)
    -- Weapons appear and vanish.
    for i in [0:drops.size] do
      if let some d := drops[i]? then
        if due.getD i 1e9 ≤ now then
          loose := loose.push (d.weapon,d.weapon.uses,d.at_,some i,1e9)
          due := due.set! i 1e9
    if loose.any fun l => l.2.2.2.2 ≤ now then loose := loose.filter fun l => now < l.2.2.2.2
    -- Items in each nest.
    let inNest (p : Vec) : Option Nat := nests.findIdx? (·.holds (p + ⟨0,0,0.3⟩))
    let carried (men : Array Man) (k : Nat) : Bool := men.any (·.item == some k)
    for turn in [0:men.size] do
      let i := (t+turn) % men.size
      let some seat := seats[i]? | continue
      let some m0 := men[i]? | continue
      let mut m := m0
      let own := side.getD i 0
      if m.gone then
        if m.back ≤ now then
          let at_ := a.starts.getD (seat.start.getD i) {}
          men := men.set! i {p := {at_},wits := seat.fighter.wits,energy := seat.fighter.energy,ground := at_,seen := (at_,now),shield := now + a.sleep.shield,naps := m.naps}
        continue
      let f := seat.fighter
      let pilot := seat.pilot
      -- Wake up.
      if m.asleep && m.wakes ≤ now then
        m := {m with asleep := false,wits := f.wits*a.sleep.wake,shield := now + a.sleep.shield,p := {m.p with down := 0},strain := 0}
      -- Recover.
      let striking := match m.mood with | .windup .. => true | _ => false
      if !striking && m.holds.isNone then m := {m with energy := min f.energy (m.energy + f.breath*dt)}
      if m.hurt + 2 < now && !m.asleep then m := {m with wits := min f.wits (m.wits + f.calm*dt)}
      -- Somebody holds this fighter.
      if let some j := m.heldBy then
        let some h := men[j]? | continue
        let holder := ((seats[j]?).map (·.fighter)).getD f
        let over := m.asleep && f.body.mass ≤ holder.strength
        if !m.asleep then
          m := {m with strain := m.strain + dt}
          -- A fighter who has just woken up in the arms of somebody breaks free as any other one.
          if a.grip.frees holder f ≤ m.strain then
            men := men.set! j {h with holds := none,grabs := now + a.grip.rest,mood := .rest 0.4}
            let away := (m.p.at_ - h.p.at_).flat
            let away := if away.length < 0.01 then -h.p.facing else away.unit
            m := {m with heldBy := none,strain := 0,shield := max m.shield (now + 0.5),p := {m.p with velocity := away.scale 2,down := 0}}
            out := {out with freed := out.freed+1}
        if m.heldBy.isSome then
          let gap := holder.body.radius + f.body.radius + 0.05
          if over then
            let at_ := h.p.at_ + ⟨0,0,holder.body.height + 0.05⟩
            m := {m with p := {m.p with at_,velocity := h.p.velocity,ground := none}}
          else
            -- The body follows the hands of the holder over the ground.
            let to := h.p.at_ + h.p.facing.scale gap - m.p.at_
            let v := to.flat.scale (min (1/dt) 8)
            let v := if 9 < v.length then v.unit.scale 9 else v
            let lv := levels.getD i g
            let (p,w) := lv.stepPlayer (close scene m.p.at_) world {m.p with velocity := ⟨v.x,v.y,m.p.velocity.z⟩,down := 1} {}
            world := w
            m := {m with p := {p with down := 0,hits := m.p.hits}}
            -- The hands lose a body that hangs over an edge or stays behind a wall.
            if m.p.at_.z + 1 < h.p.at_.z || 1.5 < (m.p.at_ - h.p.at_).flat.length - gap then
              men := men.set! j {h with holds := none,grabs := now + a.grip.rest}
              m := {m with heldBy := none,strain := 0}
          men := men.set! i m
          continue
      let asleep := m.asleep
      let mut act : Act := .none
      -- Decide.
      let every := max 1 (parts (pilot.delay/dt))
      if !asleep && m.p.down ≤ 0 && (t + 3*i) % every = 0 then
        let here := m.p.at_
        let busy := match m.mood with | .free => false | _ => true
        -- The nearest opponents. A body in the arms of somebody else is no target.
        let mut best : Option (Nat × Float) := none
        for j in [0:men.size] do
          if let some o := men[j]? then
            if !o.gone && j != i && side.getD j 0 != own && o.heldBy.isNone && (o.p.at_.z - here.z).abs < 3 then
              let d := (o.p.at_ - here).flat.length - (if o.asleep then 1.5 else 0)
              if best.all (d < ·.2) then best := some (j,d)
        let (spite,d) := dice.chance pilot.grudge
        dice := d
        if spite then
          if let some c := crown then
            if let some o := men[c]? then if !o.gone && c != i && side.getD c 0 != own && o.heldBy.isNone then best := some (c,(o.p.at_ - here).flat.length)
        let mut want : Vec := {}
        let foe := best.bind fun (j,_) => (men[j]?).map (j,·)
        let radius (j : Nat) : Float := ((seats[j]?).map (·.fighter.body.radius)).getD 0.35
        if m.holds.isSome then
          -- Carry the body to the nearest edge, and throw it before it wakes up or breaks free.
          let edge := brink scene world here ring
          let body := (m.holds.bind (men[·]?)).getD default
          let fast := a.grip.throw f.strength (((m.holds.bind (seats[·]?)).map (·.fighter.body.mass)).getD 60) body.asleep
          let late := if body.asleep then body.wakes - now < 0.4 else m.nerve ≤ now
          match edge with
          | some (e,far) =>
            want := e
            if far ≤ 0.45*fast || late then act := .throw e
          | none => if late then act := .throw m.p.facing else want := (here - middle).flat.unit
        else if let some k := m.item then
          want := (((nests[own]?).map (·.at_)).getD (items.getD k {})) - here
        else if let some (j,o) := foe then
          let to := (o.p.at_ - here).flat
          let gap := to.length - radius j
          let near := gap - f.body.radius
          if m.energy < 0.15*f.energy then m := {m with tired := true} else if 0.5*f.energy ≤ m.energy then m := {m with tired := false}
          want := if m.tired && !o.asleep then (-to).unit + (middle - here).flat.unit.scale 0.8 else to
          -- An item of the round comes first unless an opponent stands beside it.
          if hauls && 1.5 < near then
            let mut item : Option (Vec × Float) := none
            for k in [0:items.size] do
              let p := items.getD k {}
              if inNest p != some own && !carried men k then
                let d := (p - here).flat.length + (if (inNest p).isSome then 8 else 0)
                if item.all (d < ·.2) then item := some (p,d)
            if let some (p,_) := item then want := p - here
          else if m.armed.isNone && 1 < near then
            for (_,_,p,_,_) in loose do
              let d := (p - here).flat
              if d.length < to.length && d.length ≤ want.length && (p.z - here.z).abs < 1.5 then want := d
          let (err,d) := dice.roll 2001
          dice := d
          let dir := veer (if to.length < 0.01 then m.p.facing else to.unit) (pilot.aim*(err.toFloat/1000-1))
          if !busy && (o.p.at_.z - here.z).abs < 1.2 then
            if o.asleep then
              let (yes,d) := dice.chance pilot.finish
              dice := d
              if near ≤ a.grip.reach && m.grabs ≤ now && yes then act := .grab j
            else if o.shield ≤ now || near < 0.6 then
              let (yes,d) := dice.chance pilot.grab
              dice := d
              if yes && near ≤ a.grip.reach && m.grabs ≤ now && o.shield ≤ now && a.grip.effort ≤ m.energy then act := .grab j
              else if !m.tired then
                let ok (b : Blow) : Bool := b.effort ≤ m.energy && gap ≤ b.reach + b.lunge*b.windup*0.8 + 0.05
                match m.armed with
                | some (w,_,_) => if ok w.blow then act := .blow w.blow true dir
                | none =>
                  let menu := f.blows.toArray.filter ok
                  let (k,d) := dice.roll menu.size
                  dice := d
                  if let some b := menu[k]? then act := .blow b false dir
        else if hauls then
          -- No opponent is in the arena.
          let free := (Array.range items.size).filter fun k => inNest (items.getD k {}) != some own && !carried men k
          if let some k := free[0]? then want := items.getD k {} - here
        else want := middle - here
        let (wild,d) := dice.chance pilot.wild
        let (turn,d) := d.roll 360
        dice := d
        if wild then
          want := veer ⟨1,0,0⟩ turn.toFloat
          if let .throw e := act then act := .throw (veer e (turn.toFloat/4 - 45))
        -- Without progress take a detour.
        if 0.6 < (here - m.seen.1).length || want.length < 0.5 || busy then m := {m with seen := (here,now)}
        else if m.seen.2 + 1 < now then m := {m with seen := (here,now),detour := (veer want (if turn < 180 then 80 else -80),now + 0.7)}
        if now < m.detour.2 then want := m.detour.1
        let e : Vec := if want.length < 0.3 then {} else want.flat.unit
        -- Look ahead. Take the first safe direction near the wish. Ice carries the fighter on.
        let (careful,d) := dice.chance pilot.care
        dice := d
        let e := if !careful then e else
          let speed := f.body.speed
          let keep := max 0 (1 - m.p.grip)
          let away := gusts.foldl (init := ({} : Vec)) fun v w => if w.blows (now + w.warn) || w.blows now then v + w.drift else v
          let safe (d : Vec) : Bool :=
            let near := here + (m.p.velocity.scale (0.5*keep) + d.scale (speed*0.35*(1 - 0.6*keep)) + away.scale 0.5)
            let far := near + d.scale (speed*0.15)
            stands scene world far && stands (after pilot.look) world near &&
              ring.all (fun (c,_) => (near - c).flat.length + 0.5 ≤ ((a.storm.map (·.radius (now + pilot.look))).getD 1e9)) &&
              (!hurting || [0.0,0.35,0.7,pilot.look].all fun s => !menaced (after s) world (near + d.scale (speed*0.5*(min s 0.7))) (f.body.radius + 0.4))
          if safe e then e else
            let home := (middle - here).flat.unit
            let choice := #[veer e 45,veer e (-45),{},veer e 90,veer e (-90),home,-e] ++ compass
            (choice.find? safe).getD (if ring.any fun (c,r) => r < (here - c).flat.length + 1 then home else e)
        m := {m with plan := {move := e,jump := m.p.ground.isSome && m.p.wall.isSome && now < m.detour.2 + 0.1}}
      -- Act.
      match act with
      | .none => pure ()
      | .throw e =>
        if let some j := m.holds then
          if let some o := men[j]? then
            let fast := a.grip.throw f.strength (((seats[j]?).map (·.fighter.body.mass)).getD 60) o.asleep
            let v := e.scale fast + m.p.velocity.flat.scale 0.5 + ⟨0,0,0.4*fast⟩
            men := men.set! j {o with heldBy := none,strain := 0,foe := some (i,now),p := {o.p with velocity := v,ground := none,down := max o.p.down 0.5}}
            out := {out with throws := out.throws+1}
          m := {m with holds := none,grabs := now + a.grip.rest,mood := .rest 0.3}
      | .grab j =>
        if let some o := men[j]? then
          if o.heldBy.isNone then
            -- Somebody in the arms of the target is free now.
            if let some k := o.holds then men := men.modify k fun q => {q with heldBy := none,strain := 0}
            if let some k := o.item then items := items.set! k o.p.at_
            men := men.set! j {o with heldBy := some i,strain := 0,holds := none,item := none,mood := .free,foe := some (i,now)}
            -- The holder guesses how long the target needs to break free.
            let (guess,d) := dice.roll 100
            dice := d
            let frees := a.grip.frees f (((seats[j]?).map (·.fighter)).getD f)
            m := {m with nerve := now + frees*(0.6 + 0.8*guess.toFloat/100),holds := some j,energy := max 0 (m.energy - a.grip.effort),mood := .free}
            out := {out with grabs := out.grabs+1}
      | .blow b armed dir => m := {m with mood := .windup b armed b.windup dir,energy := m.energy - b.effort}
      -- A blow in progress.
      let mut lunge : Option Vec := none
      match m.mood with
      | .free => pure ()
      | .rest l => m := {m with mood := if l ≤ dt then .free else .rest (l-dt)}
      | .windup b armed l dir =>
        if 0 < b.lunge then lunge := some (dir.scale b.lunge)
        if dt < l then m := {m with mood := .windup b armed (l-dt) dir}
        else
          m := {m with mood := .rest b.recover}
          let mut struck : Array (Nat × Float) := #[]
          for j in [0:men.size] do
            if let some o := men[j]? then
              if !o.gone && j != i && side.getD j 0 != own && m.holds != some j then
                let d := o.p.at_ - m.p.at_
                let far := d.flat.length
                let r := ((seats[j]?).map (·.fighter.body.radius)).getD 0.35
                if d.z.abs < 1.2 && far - r ≤ b.reach && (far < r || (radians (b.degrees/2)).cos ≤ d.flat.unit.dot dir) then struck := struck.push (j,far)
          if b.single then
            struck := struck.foldl (init := #[]) fun l x => if l.all fun y => x.2 < y.2 then #[x] else l
          for (j,_) in struck do
            let some o := men[j]? | continue
            let some target := (seats[j]?).map (·.fighter) | continue
            let d := (o.p.at_ - m.p.at_).flat
            let away := if d.length < 0.01 then dir else (d.unit + dir).unit
            let v := b.speed target.body.mass
            let mut o := o
            out := {out with hits := (i,b.name) :: out.hits}
            -- A hit ends a hold of the target and drops an item.
            if let some k := o.holds then
              men := men.modify k fun q => {q with heldBy := none,strain := 0,p := {q.p with velocity := {}}}
              o := {o with holds := none,grabs := now + a.grip.rest}
            if let some k := o.item then
              items := items.set! k o.p.at_
              o := {o with item := none}
            if o.heldBy.isNone then
              o := {o with p := {o.p with velocity := o.p.velocity + away.scale v + ⟨0,0,b.lift*v⟩,ground := if 0.5 < b.lift*v then none else o.p.ground,down := max o.p.down b.stagger}}
            o := {o with mood := .free,foe := some (i,now),hurt := now}
            if armed then
              if let some (w,uses,k) := m.armed then
                pickups := pickups.modify k fun p => {p with hits := p.hits+1}
                m := {m with armed := if uses ≤ 1 then none else some (w,uses-1,k),spent := some (k,now + a.credit)}
            if !o.asleep && o.shield ≤ now then
              o := {o with wits := o.wits - b.daze}
              if o.wits ≤ 0 then
                let long := a.sleep.lasts o.naps
                out := {out with naps := ⟨j,now,now+long,some i⟩ :: out.naps}
                if armed then if let some (k,_) := m.spent then pickups := pickups.modify k fun p => {p with naps := p.naps+1}
                if let some (w,uses,_) := o.armed then loose := loose.push (w,uses,o.p.at_,none,now+10)
                o := {o with asleep := true,wakes := now+long,naps := o.naps+1,armed := none,wits := 0}
            men := men.set! j o
      -- Move.
      let load : Float := match m.holds with
        | some j => ((seats[j]?).map (·.fighter.body.mass)).getD 0
        | none => if m.item.isSome then mass else 0
      let pace := (if load ≤ 0 then 1 else max 0.2 (1 - a.grip.load*load/(max 1 f.strength))) * (if let some (w,_) := m.armed then w.pace else 1) *
        (if m.holds.any fun j => (men[j]?).any (!·.asleep) then a.grip.awake else 1)
      let lv := levels.getD i g
      let lv := if load ≤ 0 && pace == 1 then lv else
        {lv with runner := {f.body with mass := f.body.mass + (if m.holds.any fun j => (men[j]?).any fun o => o.p.ground.isNone then load else 0),speed := f.body.speed*pace}}
      let p := if asleep then {m.p with down := max m.p.down (2*dt)} else m.p
      let resting := match m.mood with | .rest _ => true | _ => false
      let plan : Input := if asleep then {} else if lunge.isSome then {} else if resting then {m.plan with move := m.plan.move.scale 0.4} else m.plan
      let p := match lunge with
        | some v => if p.down ≤ 0 then {p with velocity := ⟨v.x,v.y,p.velocity.z⟩,facing := v.unit} else p
        | none => p
      -- The wind.
      let mut p := p
      for w in gusts do
        if w.blows now then
          let v := w.drift.scale (60/(max 1 f.body.mass))
          p := if p.ground.isSome then {p with base := p.base + v} else {p with velocity := p.velocity + v.scale (2*dt)}
          if p.ground.isNone || asleep then m := {m with risk := now}
          else m := {m with risk := if 1 < v.length then now else m.risk}
      let (q,w) := lv.stepPlayer (close scene p.at_) world p plan
      world := w
      if m.plan.jump && q.ground.isNone then m := {m with plan := {m.plan with jump := false}}
      if p.hits < q.hits then
        m := {m with risk := now,hurt := now,mood := .free}
        if let some j := m.holds then
          men := men.modify j fun o => {o with heldBy := none,strain := 0}
          m := {m with holds := none}
        if let some k := m.item then
          items := items.set! k q.at_
          m := {m with item := none}
        if m.shield ≤ now && !asleep then
          m := {m with wits := m.wits - a.crush}
          if m.wits ≤ 0 then
            let long := a.sleep.lasts m.naps
            out := {out with naps := ⟨i,now,now+long,none⟩ :: out.naps}
            m := {m with asleep := true,wakes := now+long,naps := m.naps+1,wits := 0,armed := none}
      m := {m with p := q}
      if q.ground.isSome then m := {m with ground := q.at_}
      -- Take a weapon or an item.
      if !m.asleep && q.down ≤ 0 && m.holds.isNone then
        if m.armed.isNone && m.item.isNone then
          if let some k := loose.findIdx? fun l => (l.2.2.1 - q.at_).length < 1 then
            if let some (w,uses,_,from_,_) := loose[k]? then
              loose := loose.eraseIdx! k
              if let some n := from_ then due := due.set! n (now + ((drops[n]?).map (·.every)).getD 1e9)
              pickups := pickups.push {weapon := w.name,who := i,time := now}
              m := {m with armed := some (w,uses,pickups.size-1)}
        if hauls && m.item.isNone then
          if let some k := (List.range items.size).find? fun k =>
              let p := items.getD k {}
              (p - q.at_).length < 1 && inNest p != some own && !carried men k then
            m := {m with item := some k}
      if let some k := m.item then
        items := items.set! k q.at_
        if inNest q.at_ == some own then m := {m with item := none}
      -- Leave the arena.
      let mut exit : Option Exit := none
      let blame (danger : Bool) : Exit := match m.foe with
        | some (j,t) => if now - t ≤ a.credit then .beaten j else if danger then .danger else .slip
        | none => if danger then .danger else .slip
      if let some (c,r) := ring then
        if r < (q.at_ - c).flat.length then
          m := {m with frost := m.frost + dt}
          if (a.storm.map (·.bear)).getD 0 ≤ m.frost then exit := some (blame true)
      if q.at_.z < g.floorAt t then
        exit := some (blame (now - m.risk ≤ a.credit || !stands scene world m.ground))
      if let some x := exit then
        left := left.push (i,now,x)
        if let .beaten j := x then
          if let some (k,until_) := (men[j]?).bind fun o => if let some (_,_,k) := o.armed then some (k,1e9) else o.spent then
            if now ≤ until_ then pickups := pickups.modify k fun p => {p with outs := p.outs+1}
        if let some j := m.holds then men := men.modify j fun o => {o with heldBy := none,strain := 0,foe := some (i,now)}
        -- An item that falls with its carrier returns to the pile.
        if let some k := m.item then items := items.set! k (pile.getD k {})
        m := {m with gone := true,holds := none,item := none,armed := none,asleep := false,back := if hauls then now + back else 1e9}
      men := men.set! i m
    -- Bodies push each other apart. The lighter one moves more.
    for i in [0:men.size] do
      for j in [i+1:men.size] do
        let (some x,some y) := (men[i]?,men[j]?) | continue
        if x.gone || y.gone || x.heldBy.isSome || y.heldBy.isSome then continue
        let d := y.p.at_ - x.p.at_
        let (some s,some r) := (seats[i]?,seats[j]?) | continue
        let gap := s.fighter.body.radius + r.fighter.body.radius
        if d.x.abs < gap && d.y.abs < gap && d.z.abs < 1.4 && d.flat.length < gap then
          let l := d.flat.length
          let e := if l < 1e-6 then ⟨1,0,0⟩ else d.flat.scale (1/l)
          let (ma,mb) := (s.fighter.body.mass,r.fighter.body.mass)
          let share := mb/(ma+mb)
          let v := min 0 ((y.p.velocity - x.p.velocity).dot e)
          let way := min (gap-l) 0.1
          men := (men.set! i {x with p := {x.p with at_ := x.p.at_ - e.scale (way*share),velocity := x.p.velocity + e.scale (v*share)}}).set! j
            {y with p := {y.p with at_ := y.p.at_ + e.scale (way*(1-share)),velocity := y.p.velocity - e.scale (v*(1-share))}}
    world := g.stepBodies (beat.at_ world) world (some beat.calm)
    -- The end of the round.
    out := {out with time := now+dt}
    if hauls then
      let count := nests.mapIdx fun k _ => ahead.getD k 0 + (List.range items.size).countP fun n => inNest (items.getD n {}) == some k && !carried men n
      if let some k := count.findIdx? (need ≤ ·) then
        return {out with won := some k,out := left.toList,pickups := pickups.toList,nests := count.toList}
      if t+1 = last then
        let top := count.foldl max 0
        return {out with stalled := true,won := if count.countP (· == top) = 1 then count.findIdx? (· == top) else none,out := left.toList,pickups := pickups.toList,nests := count.toList}
    else
      let living := ((men.zip side).filter fun (m,_) => !m.gone).map (·.2)
      match living[0]? with
      | none => return {out with out := left.toList,pickups := pickups.toList}
      | some s => if living.all (· == s) then return {out with won := some s,out := left.toList,pickups := pickups.toList}
  return {out with stalled := true,out := left.toList,pickups := pickups.toList}

/-! ## Many rounds -/

/-- A copy that shares no object with the original. Tasks that share the counters of one object wait for each other. -/
def fresh (a : Rumble) : Rumble :=
  let shape : Shape → Shape
    | .box s => .box (s + {})
    | .cylinder r h => .cylinder (r+0) (h+0)
    | .capsule r h => .capsule (r+0) (h+0)
    | .ball r => .ball (r+0)
    | .hills c h => .hills c (h.map fun row => row.map (· + 0))
  let drive : Drive → Drive
    | .spin x r p f => .spin (x + {}) r (p + {}) f
    | .swing x n q p f => .swing (x + {}) n q (p + {}) f
    | .path l p f => .path (l.map (· + {})) p f
    | .hinge m x l s => .hinge m (x + {}) l s
    | .free m e f v => .free m e f (v + {})
    | .still => .still
  {a with level := {a.level with solids := a.level.solids.map fun s => {s with
    name := s.name ++ "",shape := shape s.shape,at_ := s.at_ + {},turns := s.turns.map fun (x,n) => (x + {},n+0),drive := drive s.drive,belt := s.belt + {}}}}

/-- A random order of the seats. It uses one more roll than `Lab.Dice.shuffle`. -/
def shuffle {A : Type} (l : Array A) (dice : Lab.Dice) : Array A × Lab.Dice :=
  let (l,dice) := dice.shuffle l
  if l.isEmpty then (l,dice) else (l,(dice.roll 1).2)

/-- Play `runs` rounds in parallel, with the seeds from `first` on. `cast` gives the seats of each round, in the order of the starts. The result holds the seats too, so that you can count by character,
start place or pilot. -/
def play (a : Rumble) (runs : Nat) (cast : Nat → Lab.Dice → Array Seat) (first : Nat := 0) (tasks : Nat := 8) : List (Array Seat × Round) :=
  Lab.sweepWith runs (tasks := tasks) (fun _ => let a := fresh a; (a,a.stage)) fun (a,st) k =>
    let seats := cast (first+k) (.ofSeed (2*(first+k)+1000003))
    (seats,a.round st seats (.ofSeed (first+k)))

end Gamelib.Blockout.Rumble
