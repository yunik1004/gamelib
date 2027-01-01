import Gamelib.Simulation.Supply
import Gamelib.Simulation.Warfront.Battle

/-! An economy for `Warfront`: workers who walk between deposits and stores, buildings, production, studies, needs, room for units and bases far from home. Fog hides the foe, and each side remembers what it saw.

The workers are bodies of the battle, so a raid on them costs the foe real income. A building appears when its time is over. Until then its builder stands at the place, and the death of the builder ends the work without money back.
A building makes one thing at a time. -/

namespace Gamelib.Warfront
open Lab (Dice Player Mind)

/-- What comes out of a trade. A study boosts the listed kinds of the side for ever. -/
inductive Makes where
  | unit (kind : String) (count : Nat)
  | building (kind : String)
  | study (kinds : List String) (boost : Boost)
  deriving Repr, DecidableEq, Inhabited

/-- Something that a side can make. `at_` is the kind that makes it: a worker for a building, and a building for the rest. `needs` lists kinds and studies that the side must have at the start of the work. `most` limits the number that a side has or makes at once. A study comes only once. -/
structure Trade where
  name : String
  makes : Makes
  price : List (String × Nat)
  at_ : String
  time : Nat
  needs : List String := []
  most : Option Nat := none
  deriving Repr, DecidableEq, Inhabited
def Trade.kind? (t : Trade) : Option String := match t.makes with | .unit k _ | .building k => some k | .study .. => none

/-- A place with goods. Only `seats` workers dig there at the same time. -/
structure Deposit where
  item : String
  at_ : Spot
  stock : Nat
  seats : Nat := 2
  deriving Repr, DecidableEq, Inhabited

/-- A kind that digs. It needs `dig` ticks for a load. An empty list of `items` allows all of them. -/
structure Digger where
  kind : String
  load : Nat
  dig : Nat
  items : List String := []
  deriving Repr, DecidableEq, Inhabited

/-- Goods that come without a worker: `amount` for each body of the kind after each `every` ticks. -/
structure Income where
  kind : String
  item : String
  amount : Nat
  every : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The rules of an economy. `stores` lists the kinds that take loads. `uses` and `gives` are the room that kinds need and offer, and no side has more room than `most`. A side without a body of the kinds in `keeps` has lost.
`apart` is the free ground around a new building. After the tick `bell`, the side with the greater worth of all bodies wins. -/
structure Economy where
  items : List String
  trades : Array Trade
  diggers : List Digger
  stores : List String
  keeps : List String
  income : List Income := []
  uses : List (String × Nat) := []
  gives : List (String × Nat) := []
  most : Nat := 100
  apart : Nat := 60
  bell : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- The places of one map: the deposits, and for each side its first bodies and its first goods. -/
structure Realm where
  ground : Ground
  deposits : Array Deposit
  starts : Array (List (String × Spot))
  purse : List (String × Nat) := []
  deriving Repr, DecidableEq, Inhabited

/-! ## State -/

/-- A trade in work at a building. -/
abbrev Job := Supply.Job Nat
/-- A worker on the way to a building place, or at work there until `ends`. -/
structure Works where
  id : Nat
  trade : Nat
  at_ : Spot
  ends : Option Nat := none
  deriving Repr, DecidableEq, Inhabited
/-- A worker with a deposit. `ends` is the end of its digging. -/
structure Dig where
  id : Nat
  deposit : Nat
  load : Nat := 0
  item : Nat := 0
  ends : Option Nat := none
  deriving Repr, DecidableEq, Inhabited
/-- A foe that a side has seen: the last place and the last time. -/
structure Sight where
  id : Nat
  kind : Nat
  at_ : Spot
  time : Nat
  deriving Repr, DecidableEq, Inhabited

/-- What one side owns beside its bodies. `made` counts started trades, and `gained` counts all goods. -/
structure Camp where
  purse : Array Nat
  done : List String := []
  jobs : List Job := []
  works : List Works := []
  digs : List Dig := []
  sights : Array Sight := #[]
  made : List (String × Nat) := []
  gained : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- The names of an economy as positions, for a fast tick. -/
structure Realm.Table where
  digger : Array (Option Digger)
  digs : Array (List Nat)
  store : Array Bool
  keeps : Array Bool
  uses : Array Nat
  gives : Array Nat
  income : List (Nat × Nat × Nat × Nat)
  kindOf : Array Nat
  deriving Inhabited

structure Realm.State where
  world : World
  camps : Array Camp
  stocks : Array Nat
  deriving Inhabited

/-- A command of a player. A command that is not possible does nothing. Without a maker or a worker the game takes the first free one. -/
inductive Realm.Move where
  | make (trade : Nat) (maker : Option Nat := none)
  | build (trade : Nat) (at_ : Spot) (worker : Option Nat := none)
  | dig (worker deposit : Nat)
  | field (command : War.Command)
  deriving Repr, DecidableEq, Inhabited

/-- What a side knows. `own` are its bodies, `foes` the foes in sight and `sights` all foes that it has seen and that it does not know as dead. The stock of each deposit is public. -/
structure Realm.View where
  side : Nat
  time : Nat
  own : Array Body
  foes : Array Body
  camp : Camp
  stocks : Array Nat
  used : Nat
  room : Nat
  deriving Inhabited

/-- One map with its rules, ready to play. Make it with `Realm.with_`. -/
structure Realm.Game where
  war : War
  economy : Economy
  realm : Realm
  table : Realm.Table
  /-- The ticks between two choices of a player. -/
  every : Nat := 10
  deriving Inhabited

namespace Realm

/-- Join the rules of the battle, the economy and a map. -/
def with_ (m : Realm) (r : Rules) (e : Economy) (every : Nat := 10) : Game :=
  let kinds := r.kinds.map (·.name)
  let item (n : String) := e.items.idxOf n
  {war := r.on m.ground,economy := e,realm := m,every := max 1 every
   table := {
    digger := kinds.map fun k => e.diggers.find? (·.kind == k)
    digs := kinds.map fun k => (e.diggers.find? (·.kind == k)).elim [] fun d => if d.items.isEmpty then List.range e.items.length else d.items.map item
    store := kinds.map e.stores.contains
    keeps := kinds.map e.keeps.contains
    uses := kinds.map fun k => (e.uses.lookup k).getD 0
    gives := kinds.map fun k => (e.gives.lookup k).getD 0
    income := e.income.map fun i => (r.kind i.kind,item i.item,i.amount,max 1 i.every)
    kindOf := e.trades.map fun t => (t.kind?).elim r.kinds.size r.kind}}

namespace Game
variable (g : Game)

def purse (l : List (String × Nat)) : Array Nat := Supply.purse g.economy.items l
/-- The start of a game. Workers begin without a deposit. -/
def begin_ (dice : Dice := .ofSeed 0) : State :=
  let n := g.realm.starts.size
  let world := (g.realm.starts.toList.zipIdx).foldl (fun w (l,i) => l.foldl (fun w (k,p) => (g.war.add w (g.war.rules.kind k) i p).1) w) (g.war.empty n dice)
  {world,camps := .replicate n {purse := g.purse g.realm.purse},stocks := g.realm.deposits.map (·.stock)}

private def bump (l : List (String × Nat)) (n : String) : List (String × Nat) := if (l.lookup n).isSome then l.map fun x => if x.1 == n then (n,x.2+1) else x else (n,1) :: l
def used (s : State) (side : Nat) : Nat :=
  s.world.bodies.foldl (fun n b => if b.side = side then n+g.table.uses.getD b.kind 0 else n) 0 +
  ((s.camps.getD side default).jobs.map fun j => match (g.economy.trades.getD j.what default).makes with | .unit _ c => c*g.table.uses.getD (g.table.kindOf.getD j.what 0) 0 | _ => 0).sum
def room (s : State) (side : Nat) : Nat := min g.economy.most (s.world.bodies.foldl (fun n b => if b.side = side then n+g.table.gives.getD b.kind 0 else n) 0)

/-- The side has this kind or this study. -/
def has (own : Array Body) (c : Camp) (name : String) : Bool := c.done.contains name || own.any fun b => g.war.nameOf b == name
/-- How many of a trade the side has or makes now. -/
def count (own : Array Body) (c : Camp) (trade : Nat) : Nat :=
  let t := g.economy.trades.getD trade default
  let each := match t.makes with | .unit _ n => n | _ => 1
  c.jobs.countP (·.what = trade)*each+c.works.countP (·.trade = trade)+
    match t.kind? with | some _ => let k := g.table.kindOf.getD trade 0; own.countP (·.kind = k) | none => if c.done.contains t.name then 1 else 0
/-- The needs and the limit of a trade allow it, whatever it costs. -/
def allows (own : Array Body) (c : Camp) (trade : Nat) : Bool := match g.economy.trades[trade]? with
  | none => false
  | some t => t.needs.all (g.has own c) && (match t.makes with | .study .. => some 1 | _ => t.most).all (g.count own c trade < ·)
def price (trade : Nat) : Array Nat := g.purse (g.economy.trades.getD trade default).price
export Supply (pays minus)
/-- A free own body that can make the trade. A building has one job at a time, and a worker who builds is busy. -/
def maker? (own : Array Body) (c : Camp) (trade : Nat) : Option Body :=
  let k := g.war.rules.kind (g.economy.trades.getD trade default).at_
  own.find? fun b => b.kind = k && !Supply.busy c.jobs b.id && !c.works.any (·.id = b.id)
/-- No building stands too near to a new one of this kind. -/
def vacant (bodies : Array Body) (kind : Nat) (at_ : Spot) : Bool :=
  bodies.all fun b => let k := g.war.kind b.kind; 0 < k.speed || !at_.within b.at_ ((g.war.kind kind).radius+k.radius+g.economy.apart)
/-- A building of this kind fits here: on open ground, away from the listed bodies, the deposits and the places of the side that are in work. -/
def fits (bodies : Array Body) (c : Camp) (kind : Nat) (at_ : Spot) : Bool :=
  let r := (g.war.kind kind).radius
  let free (p : Spot) (o : Nat) := !p.within at_ (r+o+g.economy.apart)
  g.war.open_ at_ && ([(1,0),(-1,0),(0,1),(0,-1)] : List (Int × Int)).all (fun d => g.war.open_ (at_.1+d.1*r,at_.2+d.2*r)) &&
  g.vacant bodies kind at_ && g.realm.deposits.all (fun d => free d.at_ 60) &&
  c.works.all fun w => free w.at_ (g.war.kind (g.table.kindOf.getD w.trade 0)).radius

private def ofSide (w : World) (side : Nat) : Array Body := w.bodies.filter (·.side = side)
private def camp (s : State) (side : Nat) (f : Camp → Camp) : State := {s with camps := s.camps.modify side f}

/-- Follow one command of a side. -/
def obey (s : State) (side : Nat) (m : Move) : State :=
  let own := ofSide s.world side
  let c := s.camps.getD side default
  let pay (c : Camp) (i : Nat) : Camp := {c with purse := minus c.purse (g.price i),made := bump c.made (g.economy.trades.getD i default).name}
  match m with
  | .field command =>
    let id := match command with | .order id _ => id | .cast id .. => id
    -- A worker who gets another order leaves its work. A builder stays.
    if c.works.any (·.id = id) then s else
    let (w,ok) := g.war.obey s.world side command
    if !ok then s else if c.digs.any (·.id = id) then camp {s with world := w} side fun c => {c with digs := c.digs.filter (·.id != id)} else {s with world := w}
  | .dig id deposit =>
    match own.find? (·.id = id),g.realm.deposits[deposit]? with
    | some b,some d =>
      if !(g.table.digs.getD b.kind []).contains (g.economy.items.idxOf d.item) || c.works.any (·.id = id) || c.digs.any (fun x => x.id = id && x.deposit = deposit) then s else
      let old := (c.digs.find? (·.id = id)).getD {id,deposit}
      camp {s with world := s.world.modify id fun b => {b with order := .go d.at_,via := none}} side fun c => {c with digs := c.digs.filter (·.id != id) ++ [{old with deposit,ends := none}]}
    | _,_ => s
  | .make i maker => match g.economy.trades[i]? with
    | none => s
    | some t =>
      let b : Option Body := (match maker with | some id => own.find? fun b => b.id = id && g.war.nameOf b == t.at_ && !Supply.busy c.jobs id | none => g.maker? own c i)
      let need := match t.makes with | .unit _ n => n*g.table.uses.getD (g.table.kindOf.getD i 0) 0 | _ => 0
      if t.makes matches .building _ then s else
      match b with
      | some b => if !g.allows own c i || !pays c.purse (g.price i) || (0 < need && g.room s side < g.used s side+need) then s else
          camp s side fun c => {(pay c i : Camp) with jobs := c.jobs ++ [{what := i,maker := b.id,ends := s.world.time+t.time}]}
      | none => s
  | .build i at_ worker => match g.economy.trades[i]? with
    | none => s
    | some t =>
      let b : Option Body := match worker with | some id => own.find? fun b => b.id = id && g.war.nameOf b == t.at_ && !c.works.any (·.id = id) | none => g.maker? own c i
      if !(t.makes matches .building _) then s else
      match b with
      | some b => if !g.allows own c i || !pays c.purse (g.price i) || !g.fits s.world.bodies c (g.table.kindOf.getD i 0) at_ then s else
          camp {s with world := s.world.modify b.id fun b => {b with order := .go at_,via := none}} side fun c =>
            {(pay c i : Camp) with works := c.works ++ [{id := b.id,trade := i,at_}],digs := c.digs.filter (·.id != b.id)}
      | none => s

/-- The nearest own store of a body. -/
def store? (own : Array Body) (at_ : Spot) : Option Body :=
  own.foldl (fun best b => if g.table.store.getD b.kind false && best.all (fun (o : Body) => at_.far b.at_ < at_.far o.at_) then some b else best) none

/-- What the workers of one side change in a tick. -/
private structure Yard where
  world : World
  stocks : Array Nat
  /-- The number of workers who dig at each deposit. -/
  busy : Array Nat
  purse : Array Nat
  gained : Nat

private def send (y : Yard) (id : Nat) (to : Spot) : Yard := {y with world := y.world.modify id fun b => {b with order := .go to,via := none}}
private def heads (b : Body) (to : Spot) : Bool := match b.order with | .go p => p.1 = to.1 && p.2 = to.2 | _ => false

/-- The workers with a deposit, one after the other. `halls` are the own stores, and `out` holds the workers so far, the last one first. A worker who changes nothing makes no new object. -/
private def digging (w : World) (halls : Array Body) : List Dig → List Dig → Yard → List Dig × Yard
  | [],out,y => (out.reverse,y)
  | d :: l,out,y =>
    match w.body? d.id,g.realm.deposits[d.deposit]? with
    | some b,some place => match g.table.digger.getD b.kind none with
      | none => digging w halls l out y
      | some digger =>
        if 0 < d.load then match g.store? halls b.at_ with
          | none => digging w halls l (d :: out) y
          | some h =>
            if b.at_.within h.at_ ((g.war.kind h.kind).radius+(g.war.kind b.kind).radius+30) then
              digging w halls l ({d with load := 0} :: out) (send {y with purse := y.purse.modify d.item (·+d.load),gained := y.gained+d.load} b.id place.at_)
            else digging w halls l (d :: out) (if heads b h.at_ then y else send y b.id h.at_)
        else match d.ends with
          | some e =>
            if e ≤ w.time then
              let n := min digger.load (y.stocks.getD d.deposit 0)
              digging w halls l ({d with load := n,item := g.economy.items.idxOf place.item,ends := none} :: out)
                {y with stocks := y.stocks.modify d.deposit (·-n),busy := y.busy.modify d.deposit (·-1)}
            else digging w halls l (d :: out) y
          | none =>
            if y.stocks.getD d.deposit 0 = 0 then digging w halls l out y else
            if b.at_.within place.at_ 60 then
              if y.busy.getD d.deposit 0 < place.seats then
                digging w halls l ({d with ends := some (w.time+digger.dig)} :: out) {y with busy := y.busy.modify d.deposit (·+1)}
              else digging w halls l (d :: out) y
            else digging w halls l (d :: out) (if heads b place.at_ then y else send y b.id place.at_)
    | _,_ => digging w halls l out y

/-- The work of all sides in one tick, after the battle. -/
private def work (s : State) : State := Id.run do
  let t := s.world.time
  let mut world := s.world
  let mut stocks := s.stocks
  let mut camps := s.camps
  let mut busy : Array Nat := .replicate stocks.size 0
  for c in s.camps do for d in c.digs do if d.ends.isSome then busy := busy.modify d.deposit (·+1)
  for side in [0:s.camps.size] do
    let some c0 := s.camps[side]? | continue
    let mut c := c0
    -- Goods without a worker.
    for (k,i,n,every) in g.table.income do
      if t%every = 0 then
        let m := s.world.bodies.countP (fun b => b.side = side && b.kind = k)*n
        c := {c with purse := c.purse.modify i (·+m),gained := c.gained+m}
    -- Workers.
    if !c.digs.isEmpty then
      let halls := s.world.bodies.filter fun b => b.side = side && g.table.store.getD b.kind false
      let (digs,y) := g.digging s.world halls c.digs [] {world,stocks,busy,purse := c.purse,gained := c.gained}
      world := y.world
      stocks := y.stocks
      busy := y.busy
      c := {c with digs,purse := y.purse,gained := y.gained}
    -- Buildings.
    let mut works := []
    for x in c.works do
      let some b := s.world.body? x.id | continue
      -- The other side can finish a building here first. Then the work ends, and the goods come back.
      let ready := match x.ends with | some e => e ≤ t | none => b.at_.within x.at_ 60
      if ready && !g.vacant world.bodies (g.table.kindOf.getD x.trade 0) x.at_ then
        c := {c with purse := c.purse.mapIdx fun i n => n+(g.price x.trade).getD i 0}
        continue
      match x.ends with
      | some e =>
        if e ≤ t then world := (g.war.add world (g.table.kindOf.getD x.trade 0) side x.at_).1
        else works := x :: works
      | none =>
        let ends := if b.at_.within x.at_ 60 then some (t+(g.economy.trades.getD x.trade default).time) else none
        works := {x with ends} :: works
    c := {c with works := works.reverse}
    -- Units and studies. A lost building ends its job.
    let (ended,jobs) := Supply.due t (c.jobs.filter fun j => (s.world.body? j.maker).isSome)
    for j in ended do
      let some b := s.world.body? j.maker | continue
      let trade := g.economy.trades.getD j.what default
      match trade.makes with
      | .unit _ n =>
        let mid : Spot := (g.realm.ground.wide/2,g.realm.ground.deep/2)
        let door := b.at_.toward mid ((g.war.kind b.kind).radius+60)
        for i in [0:n] do world := (g.war.add world (g.table.kindOf.getD j.what 0) side (door.1+20*i,door.2)).1
      | .study kinds boost =>
        world := g.war.raise world side (fun k => (g.war.rules.kinds[k]?).any fun k => kinds.contains k.name) boost
        c := {c with done := trade.name :: c.done}
      | _ => pure ()
    c := {c with jobs}
    camps := camps.set! side c
  return {world,camps,stocks}

def tick (s : State) : State := g.work {s with world := g.war.tick s.world}
def run : Nat → State → State
  | 0,s => s
  | n+1,s => run n (g.tick s)

/-- The end of a walk, for a game in which nobody stands idle after `Order.go`.
A body `near` centimeters from its goal or nearer guards this place, as after `Order.push`. A ghost, such as a worker, gets `Order.hold`. Bodies that dig or build keep their order. Call it after each step. -/
def arrive (s : State) (near : Nat := 60) : State :=
  let there (b : Body) : Bool := match b.order with
    | .go to => b.at_.within to near && !s.camps.any fun c => c.digs.any (·.id = b.id) || c.works.any (·.id = b.id)
    | _ => false
  if !s.world.bodies.any there then s else
  {s with world := {s.world with bodies := s.world.bodies.map fun b => if there b then (match b.order with
    | .go to => {b with order := if (g.war.kind b.kind).ghost then .hold else .push to}
    | _ => b) else b}}

/-- Each side remembers the foes that it sees now, and forgets a remembered foe when it sees the place without it. -/
def remember (s : State) : State := {s with camps := s.camps.mapIdx fun side c =>
  let seen := (g.war.seen s.world side).filter fun b => s.world.foes b.side side
  let eyes := s.world.bodies.filter fun b => !s.world.foes b.side side
  let old := c.sights.filter fun x => !seen.any (·.id = x.id) && !eyes.any fun e => e.at_.within x.at_ ((g.war.kind e.kind).sight/2)
  {c with sights := old ++ seen.map fun b => {id := b.id,kind := b.kind,at_ := b.at_,time := s.world.time}}}

def view (side : Nat) (s : State) : View :=
  let l := g.war.seen s.world side
  {side,time := s.world.time,own := l.filter (·.side = side),foes := l.filter fun b => s.world.foes b.side side,camp := s.camps.getD side default,stocks := s.stocks,used := g.used s side,room := g.room s side}

def over (s : State) : Option (List Nat) :=
  let w := s.world
  let teams := (w.bodies.toList.filter fun b => g.table.keeps.getD b.kind false).foldl (fun l b => let t := w.teams.getD b.side 0; if l.contains t then l else t :: l) []
  let sides (l : List Nat) := (List.range w.teams.size).filter fun i => l.contains (w.teams.getD i i)
  if teams.length ≤ 1 then some (sides teams)
  else if g.economy.bell.any (· ≤ w.time) then
    let all := teams.map fun t => (t,((sides [t]).map fun i => g.war.army w i fun _ => true).sum)
    let top := all.foldl (fun n x => max n x.2) 0
    let best := (all.filter (·.2 = top)).map (·.1)
    some (if best.length = 1 then sides best else [])
  else none

/-- The game for players. Each player gives any number of commands at one moment, and `every` ticks follow. -/
def contest : Contest State (List Move) View where
  war := g.war
  world := (·.world)
  view := g.view
  sides := g.realm.starts.size
  over := g.over
  used s i := (s.camps.getD i default).made
  step s moves :=
    let s := (List.range moves.size).foldl (fun s i => ((moves.getD i none).getD []).foldl (fun s m => g.obey s i m) s) s
    g.remember (g.run g.every s)
end Game

/-! ## Players with a plan -/

/-- A plan of a computer player. All names are names of trades.
* `steps` are a build order: reach these numbers, one step after the other. The player saves goods for the first step that is not reached. It skips a step whose trade the game does not have. After the steps, `mix` gives the wanted ratio of units. `answers` replaces the mix as long as the player remembers a foe of this kind.
* `worker` is the trade for a new worker, up to `workers` of them. During the steps, only goods beyond the next step pay for workers. So write the first workers as steps too. `house` is the trade that gives room, and the player makes it if less than `margin` room is left, and two more for each building that makes units.
* As long as fighters of a foe stand at the own buildings, units come before all steps.
* `spare` gives buildings and their greatest numbers for goods that are left over after the steps, for example when all makers are busy.
* `share` is the wanted ratio of workers for each item. `crew` is the greatest number of workers at one deposit.
* The army attacks from the worth `attack` on, or if the side has no more room for units, and turns around below `flee` percent of it. A careful player also stays home if it remembers a greater army of the foe near its goal.
* New units wait at home until they are worth `group` together. Then they follow an army that already attacks. Single units would fall one by one.
* `scout` sends a worker to the foe at this tick.
* `slack` is the percent of moments in which the player does nothing. -/
structure Plan where
  name : String
  worker : String
  steps : List (String × Nat) := []
  mix : List (String × Nat) := []
  answers : List (String × List (String × Nat)) := []
  spare : List (String × Nat) := []
  workers : Nat := 14
  house : Option String := none
  margin : Nat := 1
  share : List (String × Nat) := []
  crew : Nat := 6
  attack : Nat := 600
  flee : Nat := 30
  careful : Bool := false
  group : Nat := 200
  scout : Option Nat := none
  slack : Nat := 0
  deriving Repr, DecidableEq, Inhabited

namespace Plan

/-- Places around a spot. The first ones lie in the direction `front`, so that both sides of a field build in the same way. -/
private def spots (at_ : Spot) (near : Nat) (front : Int) : List Spot :=
  ([near,near+180,near+360,near+540,near+720,near+900] : List Int).flatMap fun r => ([(10,0),(7,7),(0,10),(-7,7),(-10,0),(-7,-7),(0,-10),(7,-7),(9,4),(4,9),(-4,9),(-9,4),(-9,-4),(-4,-9),(4,-9),(9,-4)] : List (Int × Int)).map fun d => (at_.1+front*(d.1*r/10),at_.2+d.2*r/10)

/-- The nearest deposit with goods that is far from all own stores, for a new base. -/
def frontier (g : Game) (v : View) : Option Spot :=
  let stores := v.own.filter fun b => g.table.store.getD b.kind false
  let home : Spot := (stores[0]?).elim (0,0) (·.at_)
  let l := (List.range g.realm.deposits.size).filterMap fun i => (g.realm.deposits[i]?).bind fun d =>
    if 0 < v.stocks.getD i 0 && stores.all fun b => !b.at_.within d.at_ 900 then some d.at_ else none
  l.foldl (fun best p => if best.all fun q => home.far p < home.far q then some p else best) none

/-- The place of the first store of a side, or of its first body. -/
private def homeOf (g : Game) (v : View) : Spot := ((v.own.find? fun b => g.table.store.getD b.kind false).or v.own[0]?).elim (0,0) (·.at_)
private def tradeOf (e : Economy) (n : String) : Nat := (e.trades.findIdx? (·.name == n)).getD e.trades.size

/-- What a plan wants to buy, the most urgent first. A wish that holds `true` keeps its goods until it can start. -/
private def wishes (p : Plan) (g : Game) (v : View) : List (Nat × Bool) := Id.run do
  let e := g.economy
  let c := v.camp
  let trade := tradeOf e
  let count := g.count v.own c
  -- Fighters of a foe at the own buildings. Workers who look around do not count.
  let alarm := v.foes.any fun f => let k := g.war.kind f.kind; 0 < k.speed && !k.attacks.isEmpty && (g.table.digs.getD f.kind []).isEmpty && v.own.any fun b => (g.war.kind b.kind).speed = 0 && b.at_.within f.at_ 1000
  let known (n : String) := v.camp.sights.any fun x => (g.war.kind x.kind).name == n
  let mix := ((p.answers.find? fun a => known a.1).map (·.2)).getD p.mix
  -- The unit that is the farthest behind its share comes first.
  let units := ((mix.map fun (n,k) => (trade n,count (trade n)*1000/max 1 k)).mergeSort fun a b => a.2 ≤ b.2).flatMap fun (i,_) => [(i,false),(i,false)]
  let mut wishes : List (Nat × Bool) := []
  if let some h := p.house then
    -- Each building that makes units can fill more room before the next house stands.
    let makers := v.own.countP fun b => (g.war.kind b.kind).speed = 0 && e.trades.any fun t => t.at_ == g.war.nameOf b && (t.makes matches .unit ..)
    let soon := v.room+(c.works.countP (·.trade == trade h))*g.table.gives.getD (g.table.kindOf.getD (trade h) 0) 0
    if soon < e.most && soon < v.used+p.margin+2*makers then wishes := [(trade h,true)]
  if alarm then wishes := wishes ++ units
  -- A step without a trade in this game must not stop the plan.
  let next := p.steps.find? fun (n,k) => trade n < e.trades.size && count (trade n) < k
  match next with
  | some (n,_) => wishes := wishes ++ [(trade n,true)] ++ if count (trade p.worker) < p.workers then [(trade p.worker,false)] else []
  | none =>
    if count (trade p.worker) < p.workers then wishes := wishes ++ [(trade p.worker,false)]
    wishes := wishes ++ units ++ (p.spare.filter fun (n,k) => count (trade n) < k).map fun (n,_) => (trade n,false)
  return wishes

/-- A place for a new building, and the free worker who is the nearest one. -/
private def site? (g : Game) (v : View) (c : Camp) (i : Nat) (trader : String) : Option (Spot × Body) := do
  let home := homeOf g v
  let k := g.table.kindOf.getD i 0
  let store := g.table.store.getD k false
  let base := if store then (frontier g v).getD home else home
  let at_ ← (spots base (if store then 260 else 420) (if 2*home.1 ≤ g.realm.ground.wide then 1 else -1)).find? (g.fits (v.own++v.foes) c k)
  let free := v.own.filter fun b => g.war.nameOf b == trader && !c.works.any (·.id = b.id)
  let b ← free.foldl (fun (best : Option Body) b => if best.all fun o => b.at_.far at_ < o.at_.far at_ then some b else best) none
  return (at_,b)

/-- Buy what the plan wants as long as the goods last. The answer holds the commands and the camp after them. -/
private def buys (p : Plan) (g : Game) (v : View) : Array Move × Camp := Id.run do
  let e := g.economy
  let mut out : Array Move := #[]
  let mut c := v.camp
  let mut used := v.used
  for (i,saves) in p.wishes g v do
    let some t := e.trades[i]? | continue
    if !g.allows v.own c i then continue
    let price := g.price i
    let need := match t.makes with | .unit _ n => n*g.table.uses.getD (g.table.kindOf.getD i 0) 0 | _ => 0
    let ready := Game.pays c.purse price && (need = 0 || used+need ≤ v.room)
    let done : Camp := {c with purse := Game.minus c.purse price}
    match t.makes with
    | .building _ =>
      if ready then
        if let some (at_,b) := site? g v c i t.at_ then
          out := out.push (.build i at_ (some b.id))
          c := {done with works := c.works ++ [{id := b.id,trade := i,at_}],digs := c.digs.filter (·.id != b.id)}
          continue
    | _ =>
      if ready then
        if let some b := g.maker? v.own c i then
          out := out.push (.make i (some b.id))
          c := {done with jobs := c.jobs ++ [{what := i,maker := b.id,ends := 0}]}
          used := used+need
          continue
    -- Keep the goods for a step of the plan. A step that waits for a free building needs them later.
    if saves then c := done
  return (out,c)

/-- Send workers without work, and workers at an empty deposit, to the goods that are the farthest behind their share. -/
private def digging (p : Plan) (g : Game) (v : View) (scout : Int) (out : Array Move) (camp : Camp) : Array Move × Camp := Id.run do
  let e := g.economy
  let mut out := out
  let mut c := camp
  for b in v.own do
    let items := g.table.digs.getD b.kind []
    if items.isEmpty || c.works.any (·.id = b.id) || c.digs.any (·.id = b.id) || scout = b.id then continue
    let on (i : Nat) := c.digs.countP fun d => (g.realm.deposits[d.deposit]?).any fun x => e.items.idxOf x.item = i
    let stores := v.own.filter fun b => g.table.store.getD b.kind false
    let free := (List.range g.realm.deposits.size).filterMap fun i => (g.realm.deposits[i]?).bind fun d =>
      let item := e.items.idxOf d.item
      if 0 < v.stocks.getD i 0 && items.contains item && c.digs.countP (·.deposit = i) < p.crew && stores.any (·.at_.within d.at_ 900) then
        let share := max 1 ((p.share.lookup d.item).getD 1)
        some (i,on item*1000/share,b.at_.far d.at_) else none
    if let some (i,_,_) := free.foldl (fun (best : Option (Nat × Nat × Nat)) x => if best.all fun o => x.2.1 < o.2.1 || (x.2.1 = o.2.1 && x.2.2 < o.2.2) then some x else best) none then
      out := out.push (.dig b.id i)
      c := {c with digs := {id := b.id,deposit := i} :: c.digs}
  return (out,c)

/-- The orders of the army, and whether it attacks. `was` tells whether it attacked before, and `foe` is the place where the foe starts. -/
private def marches (p : Plan) (g : Game) (v : View) (c : Camp) (was : Bool) (foe : Spot) : Array Move × Bool := Id.run do
  let e := g.economy
  let home := homeOf g v
  let mut out : Array Move := #[]
  let raid := v.foes.find? fun f => v.own.any fun b => (g.war.kind b.kind).speed = 0 && b.at_.within f.at_ 1000
  let army := v.own.filter fun b => let k := g.war.kind b.kind; 0 < k.speed && !k.attacks.isEmpty && (g.table.digs.getD b.kind []).isEmpty
  let worth := (army.map g.war.worthOf).foldl (·+·) 0
  let target := (c.sights.toList.filter fun x => (g.war.kind x.kind).speed = 0).foldl (fun (best : Option Sight) x => if best.all fun o => home.far x.at_ < home.far o.at_ then some x else best) none
  let goal := target.elim foe (·.at_)
  let danger := ((c.sights.filter fun x => let k := g.war.kind x.kind; !k.attacks.isEmpty && x.at_.within goal 1200 && v.time ≤ x.time+600).map fun x => (g.war.kind x.kind).worth).foldl (·+·) 0
  let go := if was then p.attack*p.flee ≤ 100*worth else (p.attack ≤ worth || e.most ≤ v.used+2) && (!p.careful || danger ≤ worth)
  let mid : Spot := (g.realm.ground.wide/2,g.realm.ground.deep/2)
  let wait := home.toward mid 600
  let to := match raid with
    | some f => if go && was then goal else f.at_
    | none => if go then goal else wait
  let fresh (b : Body) := b.at_.within wait 700
  let new := ((army.filter fresh).map g.war.worthOf).foldl (·+·) 0
  for b in army do
    let stays := go && was && raid.isNone && new < p.group && new < worth && fresh b
    let to := if stays then wait else to
    let order := if was && !go then .go to else .push to
    if b.order != order && !(b.at_.within to 250 && (!go || stays)) then out := out.push (.field (.order b.id order))
  return (out,go)

/-- The commands of the plan for one view. `Mind.note` holds the state of the army, one while it attacks, and the worker who looks around. -/
def choose (p : Plan) (g : Game) (v : View) (mind : Mind) : Option (List Move) × Mind :=
  let (lazy_,mind) := mind.roll 100
  if lazy_ < p.slack then (none,mind) else
  let scout := mind.note.getD 1 (-1)
  let was := 0 < mind.note.getD 0 0
  let (out,c) := p.buys g v
  let (out,c) := p.digging g v scout out c
  let foe : Spot := ((g.realm.starts.getD ((v.side+1)%max 1 g.realm.starts.size) [])[0]?).elim (0,0) (·.2)
  let leaves := if p.scout.any (· ≤ v.time) && scout < 0 then v.own.find? fun b => !(g.table.digs.getD b.kind []).isEmpty && !c.works.any (·.id = b.id) else none
  let (out,scout) := match leaves with | some b => (out.push (.field (.order b.id (.go foe))),(b.id : Int)) | none => (out,scout)
  let (l,go) := p.marches g v c was foe
  (some (out ++ l).toList,{mind with note := #[if go then 1 else 0,scout]})

/-- A computer player with this plan. `late` is its reaction time in moments of choice. -/
def player (p : Plan) (g : Game) (late : Nat := 0) : Player View (List Move) := {name := p.name,choose := p.choose g,late}
end Plan

/-! ## Mistakes in the data -/

inductive Issue where
  | battle (issue : Warfront.Issue)
  /-- A word of a trade, a deposit or a list does not exist. -/
  | unknown (at_ word : String)
  | twice (trade : String)
  /-- Nobody can ever make this trade from the first bodies of any side. -/
  | closed (trade : String)
  /-- A trade that is free and takes no time. -/
  | free (trade : String)
  /-- No worker of any side can dig this item, and no income gives it. -/
  | noSource (item : String)
  /-- The kind needs more room than any side can have. -/
  | room (kind : String)
  /-- A side without a store, a worker or a body that keeps it in the game. -/
  | start (side : Nat) (missing : String)
  /-- No way leads from the first body of side zero to the deposit or the first body of a side. -/
  | cut (at_ : Spot)
  deriving Repr, DecidableEq

/-- Mistakes in an economy and a map. The search for closed trades knows only needs and makers and not prices. -/
def Game.issues (g : Game) : List Issue :=
  let e := g.economy
  let r := g.war.rules
  let kinds := r.kinds.toList.map (·.name)
  let trades := e.trades.toList
  let studies := (trades.filter (·.makes matches .study ..)).map (·.name)
  let start := (g.realm.starts.toList.flatMap fun l => l.map (·.1)).eraseDups
  let grow (l : List String) := (l ++ (trades.filter fun t => l.contains t.at_ && t.needs.all l.contains).map fun t => (t.kind?).getD t.name).eraseDups
  let reached := (List.range (trades.length+1)).foldl (fun l _ => grow l) start
  let words (at_ : String) (l known : List String) : List Issue := (l.filter (!known.contains ·)).map (.unknown at_)
  let home : Spot := ((g.realm.starts.getD 0 [])[0]?).elim (0,0) (·.2)
  let cost := if g.war.rocky then g.war.distances (g.war.cellOf home) else #[]
  let cut (p : Spot) := !g.war.open_ p || (g.war.rocky && FlatGround.Cells.nowhere ≤ cost.getD (g.war.cellOf p) FlatGround.Cells.nowhere)
  r.issues.map .battle ++
  (trades.flatMap fun t => words t.name (t.at_ :: (match t.makes with | .unit k _ | .building k => [k] | .study l _ => l)) kinds ++ words t.name t.needs (kinds++studies) ++ words t.name (t.price.map (·.1)) e.items) ++
  words "stores" e.stores kinds ++ words "keeps" e.keeps kinds ++ words "room" ((e.uses++e.gives).map (·.1)) kinds ++ words "diggers" (e.diggers.map (·.kind)) kinds ++ words "diggers" (e.diggers.flatMap (·.items)) e.items ++
  words "income" (e.income.map (·.kind)) kinds ++ words "income" (e.income.map (·.item)) e.items ++ words "deposits" (g.realm.deposits.toList.map (·.item)) e.items ++ words "starts" start kinds ++ words "purse" (g.realm.purse.map (·.1)) e.items ++
  (let l := trades.map (·.name); (l.filter fun n => 1 < l.count n).eraseDups.map .twice) ++
  (trades.filter fun t => !reached.contains ((t.kind?).getD t.name) || !reached.contains t.at_).map (.closed ·.name) ++
  (trades.filter fun t => t.time = 0 && (t.price.map (·.2)).sum = 0).map (.free ·.name) ++
  (e.items.filter fun i => !(e.income.any (·.item == i)) && !(g.realm.deposits.any (·.item == i) && e.diggers.any fun d => d.items.isEmpty || d.items.contains i)).map .noSource ++
  (e.uses.filter fun (_,n) => e.most < n).map (.room ·.1) ++
  (g.realm.starts.toList.zipIdx.flatMap fun (l,i) =>
    let has (n : String) (ok : List String) : List Issue := if l.any fun (k,_) => ok.contains k then [] else [.start i n]
    has "keeps" e.keeps ++ if e.diggers.isEmpty then [] else has "store" e.stores ++ has "worker" (e.diggers.map (·.kind))) ++
  (((g.realm.deposits.toList.map fun (d : Deposit) => d.at_) ++ g.realm.starts.toList.filterMap fun (l : List (String × Spot)) => (l[0]?).map Prod.snd).filter cut).map .cut

end Realm
end Gamelib.Warfront
