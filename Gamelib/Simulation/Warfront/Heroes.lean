import Gamelib.Simulation.Warfront.Battle

/-! Lanes with waves, towers and heroes, in a small form: heroes with levels, powers that open with a level, gold, items, a home that heals, and a return after some time.

A player leads all heroes of a side. Waves walk by themselves. The body of a hero is a body of the battle, so all kinds, moods and powers of `Warfront` work for it. -/

namespace Gamelib.Warfront
open Lab (Dice Player Mind)

/-- A hero. `grow` is the boost of each level after the first one. `opens` holds for each power the level that opens it, and a power without an entry is open from the start. -/
structure Hero where
  kind : String
  grow : Boost
  opens : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- An item. `needs` lists items that go into it, and the price of a needed item that the hero owns does not come back. -/
structure Item where
  name : String
  price : Nat
  boost : Boost
  needs : List String := []
  deriving Repr, DecidableEq, Inhabited

/-- What the fall of a kind pays: gold for the hero who struck last, and experience that all heroes near it share. With `all`, each hero of the side gets the gold. -/
structure Bounty where
  kind : String
  gold : Nat := 0
  exp : Nat := 0
  all : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- The rules of a lane game.
* A wave starts in each lane after each `every` ticks. Its groups are pairs of a kind and a number. After each `ripe` waves, the kinds of the waves get the boost `swell`.
* `starts` lists the buildings of the first side. The second side gets the same ones after a half turn. A side without a body of the kinds in `cores` has lost.
* `levels` is the experience for each next level. A fallen hero pays `head` gold and experience, and `perLevel` more for each of its levels. It returns after `back` ticks, and `backLevel` more for each level.
* Heroes get one coin after each `coin` ticks. At most `reach` centimeters from the fall a hero gets experience.
* A hero within `home` centimeters of its start gets `heals` percent of its health after each ten ticks. Only there, or after a fall, it can buy, and it carries `slots` items.
* After the tick `bell`, the side with the greater health of its buildings wins. -/
structure Lanes where
  heroes : Array Hero
  items : Array Item := #[]
  bounties : List Bounty
  first : Nat := 100
  every : Nat := 300
  wave : List (String × Nat)
  ripe : Nat := 4
  swell : Boost := {health := 110,deals := 110}
  starts : List (String × Spot)
  cores : List String
  spawn : Spot
  levels : List Nat
  head : Nat := 150
  perLevel : Nat := 20
  back : Nat := 80
  backLevel : Nat := 20
  coin : Nat := 10
  reach : Nat := 900
  home : Nat := 600
  heals : Nat := 8
  slots : Nat := 4
  bell : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

namespace Lanes

/-- One hero in the game. `body` is missing while the hero waits for its return at the tick `back`. -/
structure Lead where
  hero : Nat
  body : Option Nat := none
  gold : Nat := 0
  earned : Nat := 0
  exp : Nat := 0
  level : Nat := 1
  items : List Nat := []
  back : Nat := 0
  kills : Nat := 0
  deaths : Nat := 0
  /-- Bodies without a hero that it struck last. -/
  last : Nat := 0
  deriving Repr, DecidableEq, Inhabited

structure State where
  world : World
  leads : Array (Array Lead)
  waves : Nat := 0
  /-- The number of falls that have paid already. -/
  paid : Nat := 0
  deriving Inhabited

/-- What a side sees: its bodies, the foes in sight, its heroes and the levels of the foe. -/
structure View where
  side : Nat
  time : Nat
  own : Array Body
  foes : Array Body
  leads : Array Lead
  levels : Array Nat
  deriving Inhabited

/-- A command to a hero. The first number is its position in the team. -/
inductive Move where
  | order (hero : Nat) (order : Order)
  | cast (hero power : Nat) (focus : Option Nat) (at_ : Spot)
  | buy (hero item : Nat)
  deriving Repr, DecidableEq, Inhabited

structure Game where
  war : War
  lanes : Lanes
  every : Nat := 5
  deriving Inhabited

def on (l : Lanes) (r : Rules) (g : Ground) (every : Nat := 5) : Game := {war := r.on g,lanes := l,every := max 1 every}

namespace Game
variable (g : Game)
def hero (i : Nat) : Hero := g.lanes.heroes.getD i default
def home (side : Nat) : Spot := if side = 0 then g.lanes.spawn else g.war.ground.turned g.lanes.spawn
/-- The boost of a hero by its level and its items. -/
def gear (l : Lead) : Boost := l.items.foldl (fun b i => b.also (g.lanes.items.getD i default).boost) ((List.range (l.level-1)).foldl (fun b _ => b.also (g.hero l.hero).grow) {})

/-- Close the powers that the level does not open yet. -/
private def unlock (w : World) (l : Lead) : World := match l.body with
  | none => w
  | some id => w.modify id fun b => {b with cools := b.cools.mapIdx fun i t => if l.level < (g.hero l.hero).opens.getD i 1 then 10^9 else if t = 10^9 then w.time else t}

private def enter (w : World) (side : Nat) (l : Lead) : World × Lead :=
  let (w,id) := g.war.add w (g.war.rules.kind (g.hero l.hero).kind) side (g.home side) (.push (g.home side)) (g.gear l)
  let l := {l with body := id}
  (g.unlock w l,l)

/-- Start with a team of heroes for each side, as positions in the list of heroes. -/
def begin_ (teams : Array (List Nat)) (gold : Nat := 0) (dice : Dice := .ofSeed 0) : State := Id.run do
  let mut world := g.war.empty 2 dice
  for (k,p) in g.lanes.starts do
    world := (g.war.add world (g.war.rules.kind k) 0 p).1
    world := (g.war.add world (g.war.rules.kind k) 1 (g.war.ground.turned p)).1
  let mut leads := #[]
  for side in [0:2] do
    let mut row := #[]
    for h in teams.getD side [] do
      let (w,l) := g.enter world side {hero := h,gold}
      world := w
      row := row.push l
    leads := leads.push row
  return {world,leads}

private def learn : List Nat → Lead → Lead
  | [],l => l
  | _ :: rest,l => match (g.lanes.levels[l.level-1]?) with
    | some k => if k ≤ l.exp then learn rest {l with level := l.level+1,exp := l.exp-k} else l
    | none => l

/-- Pay for all new falls, and let fallen heroes wait. -/
private def pay (s : State) : State := Id.run do
  let w := s.world
  let mut leads := s.leads
  for f in w.falls.extract s.paid w.falls.size do
    let other := 1-f.who.side
    let name := (g.war.kind f.who.kind).name
    let fallen := (leads.getD f.who.side #[]).findIdx? (·.body = some f.who.id)
    let level := (fallen.bind fun i => (leads.getD f.who.side #[])[i]?).elim 0 (·.level)
    let b : Bounty := if fallen.isSome then {kind := name,gold := g.lanes.head+g.lanes.perLevel*level,exp := g.lanes.head+g.lanes.perLevel*level} else (g.lanes.bounties.find? (·.kind == name)).getD {kind := name}
    if let some i := fallen then
      leads := leads.modify f.who.side fun row => row.modify i fun l => {l with body := none,back := w.time+g.lanes.back+g.lanes.backLevel*l.level,deaths := l.deaths+1}
    let near := (leads.getD other #[]).map fun l => (l.body.bind w.body?).any fun o => o.at_.within f.at_ g.lanes.reach
    let share := max 1 (near.countP id)
    leads := leads.modify other fun row => row.mapIdx fun i l =>
      let struck := f.by_.any fun s => l.body = some s.id
      let gold := if struck || b.all then b.gold else 0
      let exp := if near.getD i false then b.exp/share else 0
      {l with gold := l.gold+gold,earned := l.earned+gold,exp := l.exp+exp,kills := if struck && fallen.isSome then l.kills+1 else l.kills,last := if struck && fallen.isNone then l.last+1 else l.last}
  return {s with leads,paid := w.falls.size}

/-- One tick: waves, the battle, bounties, levels, returns and the home. -/
def tick (s : State) : State := Id.run do
  let mut s := {s with world := g.war.tick s.world}
  let l := g.lanes
  let t := s.world.time
  if l.first ≤ t && (t-l.first)%(max 1 l.every) = 0 then
    let mut w := s.world
    if 0 < s.waves && s.waves%(max 1 l.ripe) = 0 then
      for side in [0:2] do w := g.war.raise w side (fun k => l.wave.any fun (n,_) => g.war.rules.kind n = k) l.swell
    for lane in [0:g.war.ground.lanes.size] do
      let first := (g.war.ground.way lane false).getD 0 (0,0)
      let last := (g.war.ground.way lane true).getD 0 (0,0)
      let mut depth : Int := 0
      for (n,count) in l.wave do
        let k := g.war.rules.kind n
        for i in [0:count] do
          let shift : Spot := (-depth,(i%3 : Nat)*60-60)
          w := (g.war.add w k 0 (first.1+shift.1,first.2+shift.2) (.lane lane false)).1
          w := (g.war.add w k 1 (last.1-shift.1,last.2-shift.2) (.lane lane true)).1
          if i%3 = 2 || i+1 = count then depth := depth+90
    s := {s with world := w,waves := s.waves+1}
  if s.paid < s.world.falls.size then s := g.pay s
  let mut w := s.world
  let mut leads := s.leads
  for side in [0:leads.size] do
    let row := leads.getD side #[]
    let mut new := #[]
    for x in row do
      let mut x := if t%(max 1 l.coin) = 0 then {x with gold := x.gold+1,earned := x.earned+1} else x
      let level := x.level
      x := g.learn l.levels x
      if level < x.level then if let some id := x.body then
        w := g.unlock (g.war.equip w id (g.gear x)) x
      if x.body.isNone && x.back ≤ t then
        let (v,y) := g.enter w side x
        w := v
        x := y
      if t%10 = 0 then if let some b := x.body.bind w.body? then if b.at_.within (g.home side) l.home then
        w := w.modify b.id fun b => {b with health := min b.full (b.health+b.full*l.heals/100)}
      new := new.push x
    leads := leads.setIfInBounds side new
  return {s with world := w,leads}
def run : Nat → State → State
  | 0,s => s
  | n+1,s => run n (g.tick s)

def obey (s : State) (side : Nat) (m : Move) : State :=
  let row := s.leads.getD side #[]
  let body (h : Nat) := (row[h]?).bind (·.body)
  match m with
  | .order h o => match body h with | some id => {s with world := (g.war.obey s.world side (.order id o)).1} | none => s
  | .cast h p focus at_ => match body h with | some id => {s with world := (g.war.obey s.world side (.cast id p focus at_)).1} | none => s
  | .buy h i => match row[h]?,g.lanes.items[i]? with
    | some l,some item =>
      let parts := item.needs.filterMap fun n => g.lanes.items.findIdx? (·.name == n)
      let left := parts.foldl List.erase l.items
      let near := (l.body.bind s.world.body?).all fun b => b.at_.within (g.home side) g.lanes.home
      if l.gold < item.price || !near || !(parts.all l.items.contains) || g.lanes.slots ≤ left.length then s else
      let l := {l with gold := l.gold-item.price,items := left ++ [i]}
      {s with leads := s.leads.modify side (·.setIfInBounds h l),world := match l.body with | some id => g.war.equip s.world id (g.gear l) | none => s.world}
    | _,_ => s

def over (s : State) : Option (List Nat) :=
  let core (i : Nat) := s.world.bodies.any fun b => b.side = i && g.lanes.cores.contains (g.war.nameOf b)
  match core 0,core 1 with
  | true,false => some [0]
  | false,true => some [1]
  | false,false => some []
  | true,true => if g.lanes.bell.all (s.world.time < ·) then none else
    let health (i : Nat) := s.world.bodies.foldl (fun n b => if b.side = i && (g.war.kind b.kind).speed = 0 then n+b.health else n) 0
    some (if health 0 = health 1 then [] else if health 1 < health 0 then [0] else [1])

def view (side : Nat) (s : State) : View :=
  let l := g.war.seen s.world side
  {side,time := s.world.time,own := l.filter (·.side = side),foes := l.filter (·.side != side),leads := s.leads.getD side #[],levels := (s.leads.getD (1-side) #[]).map (·.level)}

/-- The game for players. The course of the report counts earned gold. `used` holds the items, and the kills and deaths of each hero. -/
def contest : Contest State (List Move) View where
  war := g.war
  world := (·.world)
  view := g.view
  over := g.over
  worth s i := ((s.leads.getD i #[]).map (·.earned)).sum
  used s i := (s.leads.getD i #[]).toList.flatMap fun l => let n := (g.hero l.hero).kind
    (n++" kills",l.kills) :: (n++" deaths",l.deaths) :: (n++" last",l.last) :: (n++" level",l.level) :: l.items.map fun i => ((g.lanes.items.getD i default).name,1)
  step s moves := g.run g.every ((List.range moves.size).foldl (fun s i => ((moves.getD i none).getD []).foldl (fun s m => g.obey s i m) s) s)
end Game

/-! ## Players -/

/-- A computer player for all heroes of a side.
* Hero `i` goes to the entry `i` of `ways`, or to the lane `i`. It walks home below the health `flee` in percent.
* `last` is the percent of moments in which the player waits for the last strike on a foe that three strikes would bring down. In the other moments the hero strikes what is near.
* With `brave`, a hero hunts a hero of the foe that is weaker than itself.
* `wants` is the list of items in the order of purchase. `slack` is the percent of moments in which a hero gets no new command. -/
structure Captain where
  name : String := "captain"
  ways : List Nat := []
  flee : Nat := 15
  last : Nat := 30
  brave : Bool := true
  wants : List String := []
  slack : Nat := 0
  deriving Repr, DecidableEq, Inhabited

def Captain.choose (c : Captain) (g : Game) (v : View) (mind : Mind) : Option (List Move) × Mind := Id.run do
  let w := g.war
  let mut mind := mind
  let mut out : List Move := []
  let turn (p : Spot) : Spot := if v.side = 0 then p else w.ground.turned p
  let along (b : Body) : Int := (turn b.at_).1
  let isHero (b : Body) := g.lanes.heroes.any (·.kind == w.nameOf b)
  let home := g.home v.side
  for h in [0:v.leads.size] do
    let some l := v.leads[h]? | continue
    -- Items.
    let have_ := l.items.map fun i => (g.lanes.items.getD i default).name
    let next := (c.wants.foldl (fun ((own,next) : List String × Option String) n => if own.contains n then (own.erase n,next) else (own,next.or (some n))) (have_,none)).2
    let item := next.bind fun n => g.lanes.items.findIdx? (·.name == n)
    if let some i := item then if (g.lanes.items.getD i default).price ≤ l.gold then out := .buy h i :: out
    let some b := l.body.bind fun id => v.own.find? (·.id = id) | continue
    let (r,m) := mind.roll 100
    mind := m
    if r < c.slack then continue
    let k := w.kind b.kind
    let reach := k.attacks.foldl (fun n a => max n a.range) 0
    let resting := b.at_.within home g.lanes.home && b.health*100 < b.full*90
    if resting || b.health*100 < b.full*c.flee then
      out := .order h (.go home) :: out
      continue
    -- Powers on command: a hero of the foe first, then a crowd.
    for p in [0:k.powers.size] do
      let some x := k.powers[p]? | continue
      if x.moment == .order && w.fit v.time b p then
        let near := v.foes.toList.filter fun f => b.at_.within f.at_ (x.range+k.radius+(w.kind f.kind).radius)
        let ally := x.acts.all fun a => match a with | .heal .. => true | .give _ _ area => !(area matches .focus | .foes _ | .burst _) | _ => false
        if ally then
          if let some f := (v.own.toList.filter fun f => isHero f && f.health*100 < f.full*60 && b.at_.within f.at_ (x.range+k.radius))[0]? then out := .cast h p (some f.id) f.at_ :: out
        else if let some f := near.find? isHero then out := .cast h p (some f.id) f.at_ :: out
        else if 3 ≤ near.length then if let some f := near.find? fun f => 3 ≤ near.countP fun o => o.at_.within f.at_ 200 then out := .cast h p (some f.id) f.at_ :: out
    let lane := c.ways.getD h (h%(max 1 w.ground.lanes.size))
    let inLane (o : Body) := w.ground.lanes.size ≤ 1 || o.order matches .lane _ _ && (match o.order with | .lane i _ => i = lane | _ => false)
    let mates := v.own.toList.filter fun o => inLane o && !isHero o && 0 < (w.kind o.kind).speed
    let front := mates.foldl (fun (best : Option Body) o => if best.all fun x => along x < along o then some o else best) none
    let near (f : Body) := b.at_.within f.at_ (reach+400)
    let foes := v.foes.toList.filter near
    let towers := v.foes.toList.filter fun f => (w.kind f.kind).speed = 0
    let tower := towers.find? fun f => b.at_.within f.at_ 1000
    let guarded (at_ : Spot) := towers.any fun f => let r := (w.kind f.kind).attacks.foldl (fun n a => max n a.range) 0; 0 < r && f.at_.within at_ (r+150) && v.own.countP (fun o => o.id != b.id && !isHero o && f.at_.within o.at_ r) < 2
    let rival := foes.find? fun f => isHero f && f.health*f.deals 100 < b.health*b.deals 100 && !guarded f.at_
    let hit := b.deals ((k.attacks[0]?).elim 0 (·.damage))
    let weak := foes.find? fun f => !isHero f && f.health ≤ hit+hit/4 && 0 < (w.kind f.kind).speed && !guarded f.at_
    let (r,m) := mind.roll 100
    mind := m
    let place : Spot := match front with
      | some f => f.at_.toward home (if 200 < reach then 250 else 90)
      | none => match (v.own.toList.filter fun o => (w.kind o.kind).speed = 0 && !(w.kind o.kind).attacks.isEmpty).foldl (fun (best : Option Body) o => if best.all fun x => along x < along o then some o else best) none with
        | some o => o.at_.toward home 150
        | none => home
    let order : Order := match (if c.brave then rival else none),weak,tower with
      | some f,_,_ => .hunt f.id
      | none,some f,_ => .hunt f.id
      | none,none,some f => if guarded f.at_ then .go place else .push f.at_
      | none,none,none => if r < c.last && foes.any (fun f => !isHero f && f.health ≤ 3*hit && 0 < (w.kind f.kind).speed) then .go place else .push place
    if b.order != order then out := .order h order :: out
  return (some out.reverse,mind)

def Captain.player (c : Captain) (g : Game) (late : Nat := 0) : Player View (List Move) := {name := c.name,choose := c.choose g,late}

/-! ## Mistakes in the data -/

inductive Issue where
  | battle (issue : Warfront.Issue)
  | unknown (at_ word : String)
  | twice (name : String)
  /-- A power that no level opens. -/
  | closed (hero : String) (power : Nat)
  /-- Nobody pays for the fall of this kind of the waves. -/
  | unpaid (kind : String)
  /-- The game has no lane, no wave or no core. -/
  | missing (word : String)
  /-- An item without a boost or without a price. -/
  | empty (item : String)
  | place (at_ : Spot)
  deriving Repr, DecidableEq

def Game.issues (g : Game) : List Issue :=
  let l := g.lanes
  let kinds := g.war.rules.kinds.toList.map (·.name)
  let words (at_ : String) (x known : List String) : List Issue := (x.filter (!known.contains ·)).map (.unknown at_)
  let heroes := l.heroes.toList
  let items := l.items.toList
  let names := items.map (·.name)
  g.war.rules.issues.map .battle ++ (g.war.ground.issues g.war.rules).map .battle ++
  words "heroes" (heroes.map (·.kind)) kinds ++ words "bounties" (l.bounties.map (·.kind)) kinds ++ words "wave" (l.wave.map (·.1)) kinds ++ words "starts" (l.starts.map (·.1)) kinds ++ words "cores" l.cores kinds ++ words "items" (items.flatMap (·.needs)) names ++
  (names.filter fun n => 1 < names.count n).eraseDups.map .twice ++
  (heroes.flatMap fun h => h.opens.zipIdx.filterMap fun (n,i) => if l.levels.length+1 < n then some (.closed h.kind i) else none) ++
  ((l.wave.map (·.1)).filter fun n => !l.bounties.any (·.kind == n)).map .unpaid ++
  (if g.war.ground.lanes.isEmpty then [.missing "lanes"] else []) ++ (if (l.wave.map (·.2)).sum = 0 then [.missing "wave"] else []) ++ (if l.starts.any fun x => l.cores.contains x.1 then [] else [.missing "core"]) ++
  (items.filter fun i => i.price = 0 || i.boost = {}).map (.empty ·.name) ++ ((l.spawn :: l.starts.map (·.2)).filter (!g.war.open_ ·)).map .place

end Lanes
end Gamelib.Warfront
