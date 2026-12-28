import Gamelib.Core.Spawn
import Gamelib.Simulation.Horde.World

/-! One tick of a `Horde` game. New enemies come, the heroes act, the enemies act, the shots of the heroes fly and hit, the shots of the enemies fly and hit, pickups move, and the dead leave.
Choices of upgrades and gear happen between two ticks. -/

namespace Gamelib.Horde

/-- What a player does in one tick. `go` is the direction of the walk, and a walk toward the place `stop` ends there. `aim` is a place, and `cast` is the number of a weapon with the hand `power`. -/
structure Order where
  go : Option Int := none
  stop : Option Point := none
  slow : Bool := false
  aim : Point := (0,0)
  fire : Bool := true
  cast : Option Nat := none
  deriving Repr, Inhabited, DecidableEq

/-- Take an entry out of its array. Nothing else holds the entry then, so a change needs no copy. This makes a tick much faster, above all with several workers. -/
@[inline] private def pull {A : Type} [Inhabited A] (l : Array A) (i : Nat) : A × Array A := let x := l[i]!; (x,l.set! i default)

/-! ## Kits -/

/-- The kit of a hero from its base, the upgrades in their order and then the gear. -/
def Hero.build (g : @& Horde) (h : Hero) : Kit :=
  let kit := h.picks.foldl (init := h.base) fun k (name,rank) => match g.upgrades.find? (·.name == name) with | some u => u.apply rank k | none => k
  h.gear.foldl (init := kit) fun k (_,i) =>
    let k := match g.bases[i.base]? with | some b => b.apply k | none => k
    i.rolls.foldl (fun k (a,v) => match g.affixes[a]? with | some a => a.apply v k | none => k) k

/-- Change the kit. A weapon that stays keeps its clock. A greater health adds the difference. -/
def Hero.equip (now : Nat) (h : Hero) (kit : Kit) : Hero :=
  let kit := anew kit
  let old := h.kit.weapons
  let (clocks,sources) := kit.weapons.foldl (init := (#[],h.sources)) fun (clocks,sources) w =>
    match (old.findIdx? (·.name == w.name)).bind (h.clocks[·]?) with
    | some c => (clocks.push {c with stock := match c.stock,w.stock with | some a,some _ => some a | _,s => s},sources)
    | none =>
      let (k,sources) := match sources.findIdx? (· == w.name) with | some k => (k,sources) | none => (sources.size,sources.push w.name)
      (clocks.push {source := k, ready := now+w.first, stock := w.stock},sources)
  let blank := fun (l : Array Nat) => l ++ Array.replicate (sources.size-l.size) 0
  {h with kit, clocks, sources, dealt := blank h.dealt, uses := blank h.uses, health := if h.health = 0 then 0 else min kit.health (max 1 (h.health+kit.health-h.kit.health)), fuel := min kit.fuel (h.fuel+(kit.fuel-h.kit.fuel))}

def Hero.start (g : @& Horde) (k : Kit) (at_ : Point) : Hero :=
  let empty : Kit := {health := k.health, speed := 0, radius := 0}
  Hero.equip 0 (kit := k) {base := k, kit := empty, x := at_.1, y := at_.2, health := k.health, fuel := 0, lives := k.lives, rerolls := g.rules.rerolls, owed := g.rules.first, taken := Array.replicate g.foes.size 0}

/-- An upgrade that this hero can take now. -/
def Upgrade.open_ (g : @& Horde) (h : Hero) (u : Upgrade) : Bool :=
  let own := h.rank u.name
  own < u.most && u.needs.all (fun l => l.any fun (n,r) => r ≤ h.rank n) &&
  (0 < own || match g.rules.room.lookup u.family with
    | none => true
    | some n => (g.upgrades.countP fun v => v.family == u.family && 0 < h.rank v.name) < n) &&
  !h.picks.any fun (n,_) => (g.upgrades.find? (·.name == n)).any (·.closes.contains u.name)
/-- The numbers of the upgrades in a new offer. -/
def draw (g : @& Horde) (h : Hero) (dice : Lab.Dice) : Array Nat × Lab.Dice := Id.run do
  let mut dice := dice
  let mut pool := (Array.range g.upgrades.size).filter fun k => let u := g.upgrades[k]!; 0 < u.weight && u.open_ g h
  let mut out := #[]
  for _ in [0:g.rules.offer] do
    let sum := pool.foldl (fun n k => n+g.upgrades[k]!.weight) 0
    if sum = 0 then break
    let (t,d) := dice.roll sum
    dice := d
    let mut t := t
    for k in pool do
      let w := g.upgrades[k]!.weight
      if t < w then
        out := out.push k
        pool := pool.filter (· != k)
        break
      t := t-w
  return (out,dice)
def Hero.take (g : @& Horde) (now : Nat) (h : Hero) (k : Nat) : Hero := match g.upgrades[k]? with
  | none => h
  | some u =>
    let rank := h.rank u.name+1
    let new := {h with picks := h.picks.push (u.name,rank)}
    -- Without gear, the last upgrade comes on top of the present kit.
    new.equip now (if h.gear.isEmpty then u.apply rank h.kit else new.build g)
/-- Wear an item in place of the old one of its slot. -/
def Hero.wear (g : @& Horde) (now : Nat) (h : Hero) (i : Item) : Hero := match g.bases[i.base]? with
  | none => h
  | some b =>
    let new := {h with gear := (b.slot,i) :: h.gear.filter (·.1 != b.slot)}
    new.equip now (new.build g)
/-- An item by chance. Each affix comes at most once. -/
def forge (g : @& Horde) (dice : Lab.Dice) : Option Item × Lab.Dice := Id.run do
  let (t,d) := dice.roll (g.bases.foldl (fun n b => n+b.weight) 0)
  let mut dice := d
  let mut t := t
  let mut base := none
  for h : k in [0:g.bases.size] do
    if t < g.bases[k].weight then
      base := some (k,g.bases[k])
      break
    t := t-g.bases[k].weight
  let some (k,b) := base | return (none,dice)
  let mut rolls := []
  for _ in [0:b.rolls] do
    let fit := fun (i : Nat) => let a := g.affixes[i]!; if (a.slots.isEmpty || a.slots.contains b.slot) && !rolls.any (·.1 = i) then a.weight else 0
    let (ticket,d) := dice.roll ((Array.range g.affixes.size).foldl (fun n i => n+fit i) 0)
    dice := d
    let mut left := ticket
    for i in [0:g.affixes.size] do
      let w := fit i
      if left < w then
        let a := g.affixes[i]!
        let (v,d) := dice.roll (a.high-a.low+1)
        dice := d
        rolls := rolls ++ [(i,a.low+v)]
        break
      left := left-w
  return (some {base := k, rolls},dice)

/-! ## Damage -/

/-- Give one hit to an enemy: the enemy after it and the health that it lost. `px py` is the direction of the push. -/
def Enemy.struck (r : @& Rules) (e : Enemy) (s : Shard) (damage owner source : Nat) (px py : Int) : Enemy × Nat :=
  if e.health = 0 || e.age < e.safe then (e,0) else
  let n := min e.health (r.harm {damage, kind := s.kind, foe := e.foe, statuses := e.statuses, percent := e.health*100/max 1 e.full})
  let e := {e with health := e.health-n, by_ := owner}
  let e := match s.status with | some t => {e with statuses := Condition.add e.statuses t ⟨owner,source⟩} | none => e
  let push := if s.shove = 0 then 0 else part s.shove e.foe.light
  (if push = 0 then e else let v := scaled px py push; {e with px := v.1, py := v.2},n)

/-- The report counts exactly the health that the enemy lost. -/
theorem Enemy.struck_account (r : Rules) (e : Enemy) (s : Shard) (damage owner source : Nat) (px py : Int) :
    (e.struck r s damage owner source px py).1.health+(e.struck r s damage owner source px py).2 = e.health := by
  unfold Enemy.struck
  split
  · rfl
  · have : ∀ n, min e.health n ≤ e.health := fun _ => Nat.min_le_left ..
    cases s.status <;> simp only [] <;> (repeat' split) <;> exact Nat.sub_add_cancel (this _)

/-- The acts of a power or of a new life. -/
def Hero.act (now : Nat) (h : Hero) : Act → Hero
  | .dash speed ticks => let v := if h.dx = 0 && h.dy = 0 then heading h.face speed else scaled h.dx h.dy speed; {h with dash := (v.1,v.2,ticks)}
  | .safe n => {h with safe := max h.safe (now+n)}
  | .mend n => {h with health := min h.kit.health (h.health+n), mended := h.mended+(min h.kit.health (h.health+n)-h.health)}
  | .clear d => {h with wipe := max h.wipe d}
  | .gain s => {h with statuses := Condition.add h.statuses s {}}

/-- Give one hit to a hero. After the last life the hero stays on the ground without health. -/
def Hero.struck (r : @& Rules) (now : Nat) (h : Hero) (damage kind : Nat) (status : Option Condition := none) : Hero :=
  if h.health = 0 || now < h.safe then h else
  let n := min h.health (r.guard (Condition.over h.statuses (·.takes) damage) h.kit.armor)
  let h := {h with health := h.health-n, taken := h.taken.modify kind (·+n), safe := if n = 0 then h.safe else now+h.kit.mercy}
  let h : Hero := match status with | some s => {h with statuses := Condition.add h.statuses s {}} | none => h
  if 0 < h.health then h else
  let h : Hero := {h with falls := now :: h.falls, statuses := [], dash := (0,0,0), help := 0}
  if h.lives = 0 then h else
  let weapons := h.kit.weapons
  let clocks := h.clocks.mapIdx fun k (c : Clock) => {c with stock := (weapons[k]?).bind (·.stock)}
  r.fresh.foldl (Hero.act now) {h with lives := h.lives-1, health := h.kit.health, clocks}

/-- The hero gets back a part of the damage that it did. -/
@[inline] def Hero.did (h : Hero) (source n : Nat) : Hero :=
  let back := if h.kit.leech = 0 then 0 else n*h.kit.leech/1000
  let h := {h with dealt := h.dealt.modify source (·+n)}
  if back = 0 || h.health = 0 then h else {h with health := min h.kit.health (h.health+back), mended := h.mended+(min h.kit.health (h.health+back)-h.health)}

/-! ## New enemies -/

private def fits (s : Stage) (p : Point) (r : Nat) : Bool := s.walls.isEmpty || !s.walls.any (·.holds p.1 p.2 r)

/-- Send `count` enemies of the kind `k`. -/
def enter (g : @& Horde) (s : @& Stage) (w : World) (k count : Nat) (place : Place) : World := Id.run do
  let some foe := g.foes[k]? | return w
  let up := w.heroes.filter (·.up)
  let mut dice := w.dice
  let mut foes := w.foes
  let time := w.time
  let mut uid := w.uid
  let (who,d) := dice.roll up.size
  dice := d
  let hero := (up[who]?).map (·.at_) |>.getD (0,0)
  let (turn,d) := dice.roll 3600
  dice := d
  let full := max 1 (part (part foe.health (s.power time)) (100+g.rules.party*(w.heroes.size-1)))
  for i in [0:count] do
    if g.rules.most ≤ foes.size then break
    let mut p : Point := (0,0)
    match place with
    | .at_ q step => p := (q.1+step.1*i,q.2+step.2*i)
    | .ring far =>
      let v := heading (turn+3600*i/count) far
      p := s.clamp (hero.1+v.1) (hero.2+v.2) foe.radius
    | .around far =>
      for _ in [0:8] do
        let (a,d) := dice.roll 3600
        dice := d
        let v := heading a far
        p := s.clamp (hero.1+v.1) (hero.2+v.2) foe.radius
        if fits s p foe.radius then break
    | .inside far =>
      let b := s.arena.getD ⟨(hero.1-far*2,hero.2-far*2),(hero.1+far*2,hero.2+far*2)⟩
      for _ in [0:16] do
        let (x,d) := dice.roll (b.high.1-b.low.1).toNat
        let (y,d) := d.roll (b.high.2-b.low.2).toNat
        dice := d
        p := s.clamp (b.low.1+x) (b.low.2+y) foe.radius
        if fits s p foe.radius && up.all fun h => far*far ≤ square (h.x-p.1) (h.y-p.2) then break
    foes := foes.push {foe, kind := k, uid, x := p.1, y := p.2, health := full, full, rage := s.rage time, rush := s.rush time}
    uid := uid+1
  return {w with foes, dice, uid}

/-- The groups of this tick. -/
def arrive (g : @& Horde) (s : @& Stage) (w : World) : World := s.spawns.foldl (init := w) fun w p =>
  if w.time < p.from_ || p.until_ < w.time || (w.time-p.from_)%max 1 p.every ≠ 0 then w else
  match g.foes.findIdx? (·.name == p.foe) with
  | none => w
  | some k => if p.cap.any fun n => n ≤ w.foes.countP (·.kind = k) then w else enter g s w k p.count p.place

/-! ## Heroes act -/

private def sees (r : @& Rules) (x y : Int) (e : Enemy) : Bool := 0 < e.health && (e.x-x).natAbs ≤ r.view.1+e.foe.radius && (e.y-y).natAbs ≤ r.view.2+e.foe.radius

/-- The direction and the target of a weapon, or nothing without a target. -/
private def Weapon.sight (w : Weapon) (g : @& Horde) (foes : @& Array Enemy) (h : Hero) (aim : Point) (dice : Lab.Dice) : Option (Int × Point) × Lab.Dice :=
  let r := g.rules
  let most := if w.range = 0 then r.view.1+r.view.2 else w.range
  let near := fun (_ : Unit) => (nearest foes h.x h.y most (sees r h.x h.y)).map fun k => let e := foes[k]!; ((angle (e.x-h.x) (e.y-h.y),(e.x,e.y)) : Int × Point)
  let ready := fun (_ : Unit) => w.range = 0 || (near ()).isSome
  match w.aim with
  | .nearest => (near (),dice)
  | .anyone =>
    let l := foes.filter fun e => sees r h.x h.y e && square (e.x-h.x) (e.y-h.y) ≤ most*most
    let (k,dice) := dice.roll l.size
    ((l[k]?).map fun e => (angle (e.x-h.x) (e.y-h.y),(e.x,e.y)),dice)
  | .ahead => (if ready () then some (h.face,h.at_) else none,dice)
  | .hand => (if ready () then some (angle (aim.1-h.x) (aim.2-h.y),aim) else none,dice)
  | .fixed a => (if ready () then some (a,h.at_) else none,dice)
  | .random => if ready () then let (a,dice) := dice.roll 3600; (some (a,h.at_),dice) else (none,dice)

/-- One hero moves and uses its weapons. New shots go to `shots`. -/
def Hero.turn (g : @& Horde) (s : @& Stage) (now : Nat) (foes : @& Array Enemy) (i : Nat) (o : Order) (h : Hero) (shots : Array Ball) (dice : Lab.Dice) : Hero × Array Ball × Lab.Dice := Id.run do
  if h.health = 0 then return (h,shots,dice)
  let held := Condition.held h.statuses
  let harm : Int := (Condition.pulses h.statuses).foldl (fun n p => n-p.2) (0 : Int)
  -- A status leaves the last health.
  let mut h := {h with statuses := Condition.next h.statuses, health := max 1 (h.health-harm.toNat)}
  if harm < 0 then h := {h with health := max h.health (min h.kit.health (h.health+harm.natAbs)), mended := h.mended+(min h.kit.health (h.health+harm.natAbs)-h.health)}
  if h.kit.regrow != 0 && now%h.kit.regrow = 0 && h.health < h.kit.health then h := {h with health := h.health+1, mended := h.mended+1}
  if h.kit.refuel != 0 && now%h.kit.refuel = 0 && h.fuel < h.kit.fuel then h := {h with fuel := h.fuel+1}
  -- Walk.
  let (ax,ay,left) := h.dash
  if 0 < left then
    let p := s.walk h.x h.y ax ay h.kit.radius
    h := {h with x := p.1, y := p.2, dx := p.1-h.x, dy := p.2-h.y, dash := (ax,ay,left-1)}
  else match (if held then none else o.go) with
    | none => h := {h with dx := 0, dy := 0}
    | some a =>
      let speed := Condition.over h.statuses (·.speed) (if o.slow then part h.kit.speed h.kit.focus else h.kit.speed)
      let v := match o.stop with
        | some q => if length (q.1-h.x) (q.2-h.y) ≤ speed then (q.1-h.x,q.2-h.y) else heading a speed
        | none => heading a speed
      let p := s.walk h.x h.y v.1 v.2 h.kit.radius
      h := {h with x := p.1, y := p.2, dx := p.1-h.x, dy := p.2-h.y, face := a}
  if held then return (h,shots,dice)
  -- Weapons.
  let mut shots := shots
  let mut dice := dice
  let might := Condition.over h.statuses (·.deals) 100
  for k in [0:h.kit.weapons.size] do
    let w := h.kit.weapons[k]!
    let c := h.clocks[k]!
    let begins := c.left = 0 && c.ready ≤ now && w.cost ≤ h.fuel && c.stock != some 0 && (match w.hand with | .auto => true | .held => o.fire | .power => o.cast = some k)
    if !begins && !(0 < c.left && c.next ≤ now) then continue
    let (sight,d) := if w.count = 0 then (some (0,h.at_),dice) else w.sight g foes h o.aim dice
    dice := d
    let some (base,target) := sight | if !begins then h := {h with clocks := h.clocks.set! k {c with left := 0}}; continue
    if begins then
      h := {h with fuel := h.fuel-w.cost, uses := h.uses.modify c.source (·+1)}
      for a in w.acts do h := h.act now a
      h := {h with clocks := h.clocks.set! k {c with ready := now+(let n := h.kit.wait w; if h.statuses.isEmpty then n else max 1 (n*100/max 1 (Condition.over h.statuses (·.pace) 100))), left := w.burst-1, next := now+w.gap, volleys := c.volleys+1, stock := c.stock.map (·-1)}}
    else h := {h with clocks := h.clocks.set! k {c with left := c.left-1, next := now+w.gap, volleys := c.volleys+1}}
    if w.count != 0 then
      let lift : Lift := {owner := i, source := c.source, might := part (h.kit.boost w) might, size := h.kit.size, lasts := h.kit.lasts, pierce := h.kit.pierce}
      let (l,d) := w.volley lift (h.kit.shots w) h.at_ base target c.volleys shots dice
      shots := l
      dice := d
  return (h,shots,dice)

/-! ## Enemies act -/

/-- The step of an enemy to its nearest hero, with its new mood. -/
@[inline] private def Enemy.stride (e : Enemy) (gait : Gait) (speed : Nat) (hero : Point) : Enemy × Int × Int :=
  let (dx,dy) := (hero.1-e.x,hero.2-e.y)
  match gait with
  | .still => (e,0,0)
  | .chase => let v := scaled dx dy speed; (e,v.1,v.2)
  | .keep far =>
    let d := length dx dy
    let v := if d < far*9/10 then scaled (-dx) (-dy) speed else if far*11/10 < d then scaled dx dy speed else (0,0)
    (e,v.1,v.2)
  | .charge far warn rush ticks rest =>
    match e.mood with
    | 0 => if square dx dy ≤ far*far then ({e with mood := 1, left := warn, turned := e.age},0,0) else let v := scaled dx dy speed; (e,v.1,v.2)
    | 1 => if 1 < e.left then ({e with left := e.left-1},0,0) else let v := scaled dx dy (part rush e.rush); ({e with mood := 2, left := ticks, turned := e.age, dx := v.1, dy := v.2},v.1,v.2)
    | 2 => if 1 < e.left then ({e with left := e.left-1},e.dx,e.dy) else ({e with mood := 3, left := rest, turned := e.age},0,0)
    | _ => if 1 < e.left then ({e with left := e.left-1},0,0) else ({e with mood := 0, turned := e.age},0,0)
  | .drift v => (e,v.1,v.2)
  | .path l =>
    let p := l[e.left%max 1 l.size]?.getD (e.x,e.y)
    let (dx,dy) := (p.1-e.x,p.2-e.y)
    if length dx dy ≤ speed then ({e with left := e.left+1},dx,dy) else let v := scaled dx dy speed; (e,v.1,v.2)
  | .own f => let v := f {age := e.age-e.since, at_ := (e.x,e.y), hero, percent := e.health*100/max 1 e.full}; (e,v.1,v.2)

/-- A place on the way around the walls, for an enemy on the ground that goes to the heroes and has no clear line. -/
private def Enemy.detour (s : @& Stage) (maps : @& Array Way) (e : Enemy) (gait : Gait) (hero : Point) (touch : Nat) : Bool × Option Point :=
  if maps.isEmpty || e.foe.flies then (false,none) else
  let walks := match gait with | .chase | .keep _ => true | .charge .. => e.mood = 0 | _ => false
  match (if walks then maps.find? fun f => f.chases && f.maze.radius = e.foe.radius else none) with
  | none => (false,none)
  | some f =>
    -- A straight walk begins with some room beside it, or on a source. It ends when a wall is clearly in the way, because the body slides along a corner.
    if s.meets (e.x,e.y) hero (if e.straight then e.foe.radius-f.maze.size/16 else f.maze.margin) touch then (true,none) else
    let next := f.maze.steer s.toFlatGround f.steps.get (e.x,e.y)
    (next.isNone,next)

/-- One enemy walks and attacks. `clear` tells that a new phase takes all enemy shots away. -/
def Enemy.turn (r : @& Rules) (s : @& Stage) (maps : @& Array Way) (heroes : @& Array Hero) (e : Enemy) (balls : Array Ball) (dice : Lab.Dice) : Enemy × Array Ball × Lab.Dice × Bool := Id.run do
  let mut e := {e with age := e.age+1}
  let mut balls := balls
  let mut dice := dice
  let mut clear := false
  if !e.foe.phases.isEmpty then
    if let some p := e.foe.phases[e.phase]? then
      if e.health*100 < p.below*e.full then
        e := {e with phase := e.phase+1, since := e.age, safe := e.age+p.safe, mood := 0, left := 0, turned := e.age}
        clear := p.clears
  let some k := if heroes.size = 1 then (if heroes[0]!.up then some 0 else none) else
      -- With maps, a hero in a clear line comes before a nearer one behind a wall.
      let near := if maps.isEmpty then none else nearestHero (heroes.map fun h => if s.sees (e.x,e.y) h.at_ e.foe.radius then h else {h with health := 0}) e.x e.y
      near <|> nearestHero heroes e.x e.y
    | return (e,balls,dice,clear)
  let hero := heroes[k]!.at_
  let held := !e.statuses.isEmpty && Condition.held e.statuses
  if !held then
    let (gait,speed) := match e.stage with | some p => (p.gait,p.speed) | none => (e.foe.gait,e.foe.speed)
    let speed := if e.statuses.isEmpty then part speed e.rush else Condition.over e.statuses (·.speed) (part speed e.rush)
    let (straight,next) := e.detour s maps gait hero (e.foe.radius+heroes[k]!.kit.radius)
    if straight != e.straight then e := {e with straight}
    let (f,dx,dy) := match next with
      | some p => let (dx,dy) := (p.1-e.x,p.2-e.y); if length dx dy ≤ speed then (e,dx,dy) else let v := scaled dx dy speed; (e,v.1,v.2)
      | none => e.stride gait speed hero
    if e.foe.flies || (s.arena.isNone && s.walls.isEmpty) then e := {f with x := f.x+dx, y := f.y+dy, dx, dy}
    else
      -- An enemy that comes from outside walks into the arena.
      let inside := s.arena.all fun a => a.holds e.x e.y 0
      let p := if inside then s.walk e.x e.y dx dy e.foe.radius else (e.x+dx,e.y+dy)
      e := {f with x := p.1, y := p.2, dx := if f.mood = 2 then dx else p.1-e.x, dy := if f.mood = 2 then dy else p.2-e.y}
  if e.px != 0 || e.py != 0 then
    let (dx,dy) := (e.px.tdiv 2,e.py.tdiv 2)
    let p := if e.foe.flies then (e.x+dx,e.y+dy) else s.walk e.x e.y dx dy e.foe.radius
    e := {e with x := p.1, y := p.2, px := dx, py := dy}
  let weapons := e.weapons
  if weapons.isEmpty || held then return (e,balls,dice,clear)
  if r.view.1 < (e.x-hero.1).natAbs || r.view.2 < (e.y-hero.2).natAbs then return (e,balls,dice,clear)
  for w in weapons do
    let some n := w.due (e.age-e.since) | continue
    if w.range != 0 && w.range*w.range < square (hero.1-e.x) (hero.2-e.y) then continue
    let mut target := hero
    let mut base := 0
    match w.aim with
    | .fixed a => base := a
    | .random =>
      let (a,d) := dice.roll 3600
      dice := d
      base := a
    | .ahead => base := angle e.dx e.dy
    | .anyone =>
      let up := heroes.filter (·.up)
      let (k,d) := dice.roll up.size
      dice := d
      target := (up[k]?.map (·.at_)).getD hero
      base := angle (target.1-e.x) (target.2-e.y)
    | _ => base := angle (hero.1-e.x) (hero.2-e.y)
    let might := if e.statuses.isEmpty then e.rage else Condition.over e.statuses (·.deals) e.rage
    let (l,d) := w.volley {owner := e.uid, source := e.kind, might} w.count (e.x,e.y) base target n balls dice
    balls := l
    dice := d
  return (e,balls,dice,clear)

/-- An enemy that only follows the hero over open ground, so `Enemy.turn` would do nothing but this step. Most enemies of a crowd are like this, and the short way saves much time. -/
@[inline] private def Enemy.plain (open_ : Bool) (e : @& Enemy) : Bool :=
  open_ && e.statuses.isEmpty && e.px = 0 && e.py = 0 && e.foe.weapons.isEmpty && e.foe.phases.isEmpty && e.foe.gait matches .chase
@[inline] private def Enemy.follow (e : Enemy) (hx hy : Int) : Enemy :=
  let dx := hx-e.x
  let dy := hy-e.y
  let n := length dx dy
  let speed : Int := part e.foe.speed e.rush
  if n = 0 then {e with age := e.age+1, dx := 0, dy := 0} else
  let sx := (dx*speed).tdiv n
  let sy := (dy*speed).tdiv n
  {e with age := e.age+1, x := e.x+sx, y := e.y+sy, dx := sx, dy := sy}

/-- Push some of the enemies out of their neighbors. Each enemy has its turn in one of three ticks. -/
def spread (s : @& Stage) (now : Nat) (grid : @& FlatGround.Grid) (foes : Array Enemy) : Array Enemy := Id.run do
  let mut foes := foes
  for i in [0:foes.size] do
    if (i+now)%3 ≠ 0 then continue
    let e := foes[i]!
    if e.foe.light = 0 || e.mood = 2 then continue
    let (px,py) := grid.push i (e.x,e.y) e.foe.radius e.uid fun j => let f := foes[j]!; ((f.x,f.y),f.foe.radius)
    if px = 0 && py = 0 then continue
    let p := if e.foe.flies then (e.x+px,e.y+py) else s.walk e.x e.y px py e.foe.radius
    foes := foes.modify i fun e => {e with x := p.1, y := p.2}
  return foes

/-! ## Shots fly and hit -/

private structure Field where
  foes : Array Enemy
  heroes : Array Hero
  out : Array Ball
  dice : Lab.Dice

private def Field.hit (r : @& Rules) (f : Field) (s : Shard) (damage owner source i : Nat) (x y : Int) : Field :=
  let (crit,critical) := match f.heroes[owner]? with | some h => (h.kit.crit,h.kit.critical) | none => (0,100)
  let (damage,dice) := if crit = 0 then (damage,f.dice) else let (n,dice) := f.dice.roll 100; (if n < crit then damage*critical/100 else damage,dice)
  let {foes,heroes,out,..} := f
  let (e,foes) := pull foes i
  let (e,n) := e.struck r s damage owner source x y
  {foes := foes.set! i e, out, dice, heroes := if n = 0 then heroes else heroes.modify owner (·.did source n)}

/-- The end of a shot of a hero: its blast and its new shots. -/
private def Field.finish (r : @& Rules) (grid : @& FlatGround.Grid) (f : Field) (b : Ball) : Field := Id.run do
  let mut f := f
  let s := b.shot
  if 0 < s.blast then
    let far := part s.blast b.size
    let l := grid.visit b.x b.y (far+grid.wide) ([] : List Nat) fun l i => let e := f.foes[i]!; let q := far+e.foe.radius; if 0 < e.health && square (e.x-b.x) (e.y-b.y) ≤ q*q then i :: l else l
    for i in l do
      let e := f.foes[i]!
      f := f.hit r s.toShard (part s.blastDamage b.might) b.owner b.source i (e.x-b.x) (e.y-b.y)
  if s.splits.isSome then f := {f with out := b.children f.out}
  return f

/-- All shots of the heroes. -/
def volleys (g : @& Horde) (s : @& Stage) (grid : @& FlatGround.Grid) (shots : Array Ball) (foes : Array Enemy) (heroes : Array Hero) (dice : Lab.Dice) : Array Ball × Array Enemy × Array Hero × Lab.Dice := Id.run do
  let mut f : Field := {foes, heroes, out := Array.emptyWithCapacity shots.size, dice}
  let mut shots := shots
  for i in [0:shots.size] do
    let (b,rest) := pull shots i
    shots := rest
    let home := match b.shot.motion with | .free | .homing _ => (0,0) | _ => match f.heroes[b.owner]? with | some h => h.at_ | none => (b.x,b.y)
    let b := if (b.shot.motion matches .homing _) && b.age%5 = 0 then
        {b with want := (nearest f.foes b.x b.y 1000000 fun e => 0 < e.health && !b.hits.contains e.uid).map fun k => let e := f.foes[k]!; angle (e.x-b.x) (e.y-b.y)} else b
    let mut b := s.stop (b.fly home)
    if b.live && !(b.ended && !(b.shot.motion matches .returns)) then
      let reach := b.radius+grid.wide+(if b.shot.motion matches .carried then 0 else b.vx.natAbs+b.vy.natAbs)
      -- A beam looks around its middle.
      let (cx,cy,reach) := if b.shot.length = 0 then (b.x,b.y,reach) else let v := heading b.angle (b.shot.length/2); (b.x+v.1,b.y+v.2,b.radius+grid.wide+b.shot.length/2)
      let l := grid.visit cx cy reach ([] : List Nat) fun l i =>
        let e := f.foes[i]!
        if 0 < e.health && b.meets e.x e.y e.foe.radius && (b.shot.pulse != 0 || !b.hits.contains e.uid) then i :: l else l
      if b.shot.pulse != 0 then
        for i in l do
          let e := f.foes[i]!
          f := f.hit g.rules b.shot.toShard b.damage b.owner b.source i (e.x-b.x) (e.y-b.y)
      else
        for i in l do
          if b.ended then break
          let e := f.foes[i]!
          let (px,py) := if b.vx = 0 && b.vy = 0 then (e.x-b.x,e.y-b.y) else (b.vx,b.vy)
          f := f.hit g.rules b.shot.toShard b.damage b.owner b.source i px py
          let was := b
          b := b.after e.uid (e.x,e.y) fun _ => (nearest f.foes e.x e.y was.shot.leap fun o => 0 < o.health && o.uid != e.uid && !was.hits.contains o.uid).map fun k => let o := f.foes[k]!; (o.x,o.y)
          if b.chain < was.chain then break
    if b.ended || b.life ≤ b.age then f := f.finish g.rules grid b
    else f := {f with out := f.out.push b}
  let {foes,heroes,out,dice} := f
  return (out,foes,heroes,dice)

/-- All shots of the enemies. -/
def hail (g : @& Horde) (s : @& Stage) (now : Nat) (balls : Array Ball) (heroes : Array Hero) : Array Ball × Array Hero := Id.run do
  let mut heroes := heroes
  let mut out := Array.emptyWithCapacity balls.size
  let graze := g.rules.graze.1
  let mut balls := balls
  for j in [0:balls.size] do
    let (own,rest) := pull balls j
    balls := rest
    let mut b := own
    if (b.shot.motion matches .homing _) && b.age%5 = 0 then b := {b with want := (nearestHero heroes b.x b.y).map fun k => let h := heroes[k]!; angle (h.x-b.x) (h.y-b.y)}
    b := b.pass s.toFlatGround
    if !b.ended && b.live then
      for i in [0:heroes.size] do
        if b.ended then break
        let h := heroes[i]!
        if h.health = 0 then continue
        if b.meets h.x h.y h.kit.radius then
          if now < h.safe || b.hits.contains i then continue
          heroes := heroes.set! i (h.struck g.rules now b.damage b.source b.shot.status)
          if b.shot.pulse = 0 then
            if 0 < b.pierce then b := {b with pierce := b.pierce-1, hits := i :: b.hits} else b := {b with ended := true}
        else if graze != 0 && !b.grazed && b.meets h.x h.y graze then
          b := {b with grazed := true}
          heroes := heroes.set! i {h with grazes := h.grazes+1, fuel := min h.kit.fuel (h.fuel+g.rules.graze.2)}
    if !b.ended && b.age < b.life then out := out.push b else
      let t := b.shot
      if 0 < t.blast then
        for i in [0:heroes.size] do
          let h := heroes[i]!
          let q := t.blast+h.kit.radius
          if square (h.x-b.x) (h.y-b.y) ≤ q*q then heroes := heroes.set! i (h.struck g.rules now (part t.blastDamage b.might) b.source t.status)
      out := b.children out
  return (out,heroes)

/-- Enemies hurt the heroes that they touch. The strongest touch counts. -/
def touch (g : @& Horde) (now : Nat) (grid : @& FlatGround.Grid) (foes : @& Array Enemy) (heroes : Array Hero) : Array Hero := Id.run do
  let mut heroes := heroes
  for i in [0:heroes.size] do
    let h := heroes[i]!
    if h.health = 0 || now < h.safe then continue
    let (n,k) := grid.visit h.x h.y (h.kit.radius+grid.wide) (0,0) fun (n,k) j =>
      let e := foes[j]!
      let q := h.kit.radius+e.foe.radius
      if e.health = 0 || e.foe.touch = 0 || q*q < square (e.x-h.x) (e.y-h.y) then (n,k) else
      let m := part (Condition.over e.statuses (·.deals) e.foe.touch) e.rage
      if n < m then (m,e.kind) else (n,k)
    if 0 < n then heroes := heroes.set! i (h.struck g.rules now n k)
  return heroes

/-! ## Pickups -/

private def Hero.learn (r : @& Rules) (points : Nat) (h : Hero) : Hero := Id.run do
  let mut h := {h with wit := h.wit+part points h.kit.wit}
  for _ in [0:50] do
    if h.need.1 != h.level then h := {h with need := (h.level,max 1 (r.levels h.level))}
    let n := h.need.2
    if h.wit < n then break
    h := {h with wit := h.wit-n, level := h.level+1, owed := h.owed+1}
  return h

/-- A pickup gives its gifts to the hero `i`. -/
def give (g : @& Horde) (i : Nat) (w : World) : Gift → World
  | .wit n => {w with heroes := w.heroes.mapIdx fun k h => if h.up && (k = i || g.rules.shared) then h.learn g.rules n else h}
  | .mend n => {w with heroes := w.heroes.modify i (·.act w.all (.mend n))}
  | .gold n => {w with heroes := w.heroes.modify i fun h => {h with gold := h.gold+n}}
  | .fuel n => {w with heroes := w.heroes.modify i fun h => {h with fuel := min h.kit.fuel (h.fuel+n)}}
  | .pull => {w with loot := w.loot.map fun l => {l with to := l.to.or (some i)}}
  | .storm n => match w.heroes[i]? with
    | none => w
    | some h => {w with foes := w.foes.map fun e => if sees g.rules h.x h.y e then (e.struck g.rules {} n i 0 0 0).1 else e}
  | .offer => {w with heroes := w.heroes.modify i fun h => {h with owed := h.owed+1}}
  | .item => let (x,dice) := forge g w.dice; {w with dice, heroes := w.heroes.modify i fun h => {h with found := h.found ++ x.toList}}

/-- Pickups fly to a hero, and the heroes take them. -/
def collect (g : @& Horde) (w : World) : World := Id.run do
  if w.loot.isEmpty then return w
  let {loot,heroes,all,..} := w
  let mut out := Array.emptyWithCapacity loot.size
  let mut taken : Array (Nat × Nat) := #[]
  let pull := g.rules.pull
  for l in loot do
    match l.to with
    | some i =>
      let h := heroes[i]!
      if h.health = 0 then out := out.push {l with to := none} else
      let (dx,dy) := (h.x-l.x,h.y-l.y)
      if length dx dy ≤ pull+g.rules.grab then taken := taken.push (i,l.kind) else
        let v := scaled dx dy pull
        out := out.push {l with x := l.x+v.1, y := l.y+v.2}
    | none =>
      match heroes.findIdx? fun h => h.up && let r := max h.kit.magnet (g.rules.grab+h.kit.radius); square (h.x-l.x) (h.y-l.y) ≤ r*r with
      | some i => out := out.push {l with to := some i}
      | none => if (g.pickups[l.kind]?).any fun p => p.stays.any fun n => l.born+n < all then continue else out := out.push l
  let mut w := {w with loot := out}
  for (i,k) in taken do
    if let some p := g.pickups[k]? then for x in p.gifts do w := give g i w x
  return w

/-- The dead leave. They drop pickups and send their children. -/
def bury (g : @& Horde) (s : @& Stage) (w : World) : World := Id.run do
  if !w.foes.any (fun e => e.health = 0 || e.foe.leaves.any (· ≤ e.age)) then return w
  let dead := w.foes.filter (·.health = 0)
  let mut w := {w with foes := w.foes.filter fun e => e.health != 0 && !e.foe.leaves.any (· ≤ e.age)}
  for e in dead do
    w := {w with slain := w.slain.modify e.kind (·+1), heroes := w.heroes.modify e.by_ fun h => {h with kills := h.kills+1}}
    for (name,chance) in e.foe.drops do
      let some k := g.pickups.findIdx? (·.name == name) | continue
      let (n,dice) := w.dice.roll 1000
      w := {w with dice}
      for j in [0:chance/1000+(if n < chance%1000 then 1 else 0)] do
        let v := if j = 0 then (0,0) else heading (j*1300) e.foe.radius
        w := {w with loot := w.loot.push {kind := k, x := e.x+v.1, y := e.y+v.2, born := w.all}}
    if let some (name,count) := e.foe.births then
      if let some k := g.foes.findIdx? (·.name == name) then
        w := enter g s w k count (.at_ (e.x,e.y) (e.foe.radius/2+1,0))
  return w

/-! ## The whole tick -/

/-- Put the heroes at the start of a stage. -/
def open_ (g : @& Horde) (w : World) (k : Nat) : World :=
  let s := g.stage k
  let maps := match (if s.walls.isEmpty then none else s.paths) with
    | none => #[]
    | some size =>
      let ground := (g.foes.toList.filter (!·.flies)).map (·.radius) |>.eraseDups
      let own := (w.heroes.toList.map (·.kit.radius)).eraseDups.filter (!ground.contains ·)
      (ground.map (·,true) ++ own.map (·,false)).toArray.filterMap fun (r,chases) => (FlatGround.Maze.build s.toFlatGround size r).map ({maze := ·, chases})
  {w with stage := k, time := 0, foes := #[], shots := #[], balls := #[], loot := #[], maps
          heroes := w.heroes.mapIdx fun i h => let p := (s.starts[i]?).getD (s.starts.getD 0 (0,0)); {h with x := p.1, y := p.2, dx := 0, dy := 0, dash := (0,0,0), safe := max h.safe (w.all+20)}}

/-- A game with one kit for each hero. The same number of dice gives the same game. -/
def begin_ (g : @& Horde) (kits : Array Kit) (dice : Lab.Dice) : World :=
  let w := open_ g {heroes := kits.map (Hero.start g · (0,0)), dice, slain := Array.replicate g.foes.size 0, over := if g.stages.isEmpty || kits.isEmpty then some .late else none} 0
  {w with heroes := w.heroes.map fun h => {h with safe := 0}}

/-- The goal of the stage is reached. `slain` holds the kills before this tick. -/
def reached (g : @& Horde) (s : @& Stage) (w : World) (before : Array Nat) : Bool := match s.goal with
  | .survive n => n ≤ w.time
  | .clear => w.foes.isEmpty && s.spawns.all fun p => p.from_+(p.groups-1)*max 1 p.every < w.time
  | .slay name => (g.foes.findIdx? (·.name == name)).any fun k => before.getD k 0 < w.slain.getD k 0

/-- One tick. A finished game does not change. -/
def step (g : @& Horde) (w : World) (orders : @& Array Order) : World := Id.run do
  if w.over.isSome then return w
  let s := g.stage w.stage
  let before := w.slain
  let w := arrive g s w
  let {stage,time,all,heroes,foes,shots,balls,loot,dice,uid,over,slain,ends,crowd,hail := most,maps,notes} := w
  let mut heroes := heroes
  let mut foes := foes
  let mut shots := shots
  let mut balls := balls
  let mut dice := dice
  for i in [0:heroes.size] do
    let (own,rest) := pull heroes i
    heroes := rest
    let (h,l,d) := own.turn g s all foes i (orders.getD i {}) shots dice
    heroes := heroes.set! i h
    shots := l
    dice := d
  let maps := if maps.isEmpty then maps else let up := (heroes.toList.filter (·.up)).map fun h => (h.at_,h.kit.radius); maps.map (·.follow s.toFlatGround up)
  let mut clear := false
  -- One hero over open ground, for the short way.
  let bare := s.arena.isNone && s.walls.isEmpty
  let alone := heroes.size = 1 && heroes[0]!.up
  let (hx,hy) := heroes[0]!.at_
  for i in [0:foes.size] do
    let (own,rest) := pull foes i
    foes := rest
    let mut e := own
    if !e.statuses.isEmpty then
      for (g,p) in Condition.pulses e.statuses do
        if p < 0 then
          if e.age ≥ e.safe then
            let n := min e.health p.natAbs
            e := {e with health := e.health-n, by_ := g.owner}
            heroes := heroes.modify g.owner (·.did g.source n)
        else if e.health != 0 then e := {e with health := max e.health (min e.full (e.health+p.toNat))}
      e := {e with statuses := Condition.next e.statuses}
    if e.health != 0 then
      if alone && e.plain bare then e := e.follow hx hy
      else
        let (f,l,d,c) := e.turn g.rules s maps heroes balls dice
        e := f
        balls := l
        dice := d
        clear := clear || c
      if let some far := g.rules.leash then
        if let some k := if heroes.size = 1 then some 0 else nearestHero heroes e.x e.y then
          let h := heroes[k]!
          let (dx,dy) := (h.x-e.x,h.y-e.y)
          if far*far < square dx dy then
            let v := scaled dx dy (far*9/10)
            e := {e with x := h.x+v.1, y := h.y+v.2}
    foes := foes.set! i e
  if clear then balls := #[]
  let map := FlatGround.grid foes (fun e => (e.x,e.y)) (·.foe.radius)
  if g.rules.crowds then foes := spread s all map foes
  let (l,f,h,d) := volleys g s map shots foes heroes dice
  let (balls',h) := hail g s all balls h
  let h := touch g all map f h
  let mut w : World := {stage, time, all, heroes := h, foes := f, shots := l, balls := balls', loot, dice := d, uid, over, slain, ends, crowd := max crowd f.size, hail := max most balls'.size, maps, notes}
  w := bury g s (collect g w)
  for i in [0:w.heroes.size] do
    let h := w.heroes[i]!
    if 0 < h.wipe then
      w := {w with balls := w.balls.filter fun b => h.wipe*h.wipe < square (b.x-h.x) (b.y-h.y), heroes := w.heroes.set! i {h with wipe := 0}}
    if h.health = 0 then
      if let some (far,ticks) := g.rules.raise then
        let near := w.heroes.any fun f => f.up && square (f.x-h.x) (f.y-h.y) ≤ far*far
        let help := if near then h.help+1 else h.help-1
        w := {w with heroes := w.heroes.set! i (if ticks ≤ help then {h with help := 0, health := max 1 (h.kit.health/2), safe := w.all+40} else {h with help})}
  if let some f := g.rules.twist then w := f w
  w := {w with time := w.time+1, all := w.all+1}
  if w.over.isSome then return w
  if !w.heroes.any (·.up) then return {w with over := some .dead}
  if reached g s w before then
    w := {w with ends := w.ends.push w.all, heroes := w.heroes.map fun h => {h with owed := h.owed+s.offers}}
    if w.stage+1 < g.stages.size then return open_ g w (w.stage+1)
    return {w with over := some .won}
  if s.late ≤ w.time then return {w with over := some .late}
  return w

/-- A finished game does not change. -/
theorem step_over {g : Horde} {w : World} {orders : Array Order} (h : w.over.isSome) : step g w orders = w := by
  unfold step; simp [h,Id.run,pure]

end Gamelib.Horde
