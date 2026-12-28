import Gamelib.Simulation.Horde.Pilot
import Gamelib.Verification.Balance.Party
import Gamelib.Verification.Balance.Sample

/-! Whole games of `Horde` with a report that tells why a game ended as it did, and samples of many seeds. -/

namespace Gamelib.Horde

/-! ## One game -/

/-- The state of one hero at the end. All lists use names of the game. -/
structure Result where
  health : Nat
  level : Nat
  kills : Nat
  /-- The damage and the uses of each weapon, also of a weapon that is gone. -/
  dealt : List (String × Nat)
  uses : List (String × Nat)
  /-- The damage from each kind of enemy that hurt the hero. -/
  taken : List (String × Nat)
  picks : List (String × Nat)
  gear : List (String × Item)
  gold : Nat
  grazes : Nat
  mended : Nat
  /-- The ticks of all lost lives. -/
  falls : List Nat
  force : Nat
  deriving Repr, Inhabited, DecidableEq

/-- The game at one tick, for its course: the health of all heroes in percent, the enemies, the shots of the enemies, the level of the first hero and the damage so far. -/
structure Mark where
  tick : Nat
  health : Nat
  foes : Nat
  balls : Nat
  level : Nat
  dealt : Nat
  deriving Repr, Inhabited, DecidableEq

structure Report where
  ending : End
  ticks : Nat
  /-- The stage of the end, and the tick at which each stage before it ended. -/
  stage : Nat
  ends : List Nat
  heroes : List Result
  slain : List (String × Nat)
  /-- The most enemies and the most enemy shots at one time. -/
  crowd : Nat
  hail : Nat
  /-- Pickups on the ground at the end. -/
  litter : Nat
  course : List Mark := []
  deriving Repr, Inhabited, DecidableEq
def Report.won (r : Report) : Bool := r.ending == .won
def Report.hero (r : Report) : Result := r.heroes.headD default
def Result.total (h : Result) : Nat := (h.dealt.map (·.2)).sum
def Result.took (h : Result) (name : String) : Nat := (h.picks.countP (·.1 == name))
/-- The enemy that took the most health. -/
def Result.killer (h : Result) : Option String := (h.taken.foldl (init := (none : Option (String × Nat))) fun best x => if best.all (·.2 < x.2) then some x else best).map (·.1)

def World.report (g : @& Horde) (w : World) (course : List Mark := []) : Report :=
  let names := g.foes.toList.map (·.name)
  let some_ := fun (l : List (String × Nat)) => l.filter (0 < ·.2)
  {ending := w.over.getD .late, ticks := w.all, stage := w.stage, ends := w.ends.toList, slain := some_ (names.zip w.slain.toList), crowd := w.crowd, hail := w.hail, litter := w.loot.size, course
   heroes := w.heroes.toList.map fun h => {
    health := h.health, level := h.level, kills := h.kills, dealt := h.sources.toList.zip h.dealt.toList, uses := h.sources.toList.zip h.uses.toList, taken := some_ (names.zip h.taken.toList)
    picks := h.picks.toList, gear := h.gear, gold := h.gold, grazes := h.grazes, mended := h.mended, falls := h.falls.reverse, force := h.kit.force}}

/-- A hero with its player. -/
structure Seat where
  kit : Kit
  player : Player
  deriving Inhabited

/-- The choices between two ticks: offers of upgrades and items. An offer without an upgrade is lost. -/
def choose (g : @& Horde) (seats : @& Array Seat) (w : World) (minds : Array Lab.Mind) : World × Array Lab.Mind := Id.run do
  if !w.heroes.any (fun h => h.owed != 0 || !h.found.isEmpty) then return (w,minds)
  let mut w := w
  let mut minds := minds
  for i in [0:w.heroes.size] do
    let some seat := seats[i]? | continue
    for _ in [0:w.heroes[i]!.owed] do
      let mut h := w.heroes[i]!
      h := {h with owed := h.owed-1}
      -- Each new offer costs one of the rerolls.
      for _ in [0:h.rerolls+1] do
        let (offer,dice) := draw g h w.dice
        w := {w with dice}
        if offer.isEmpty then break
        let (k,m) := seat.player.pick h (let (now,h') := (w.all,h); offer.map fun k => (g.upgrades[k]!,Thunk.mk fun _ => h'.take g now k)) minds[i]!
        minds := minds.set! i m
        match k.bind (offer[·]?) with
        | some k =>
          h := h.take g w.all k
          break
        | none => if h.rerolls = 0 then break else h := {h with rerolls := h.rerolls-1}
      w := {w with heroes := w.heroes.set! i h}
    let mut h := w.heroes[i]!
    for x in h.found do
      let new := h.wear g w.all x
      if seat.player.wear h new then h := new
    w := {w with heroes := w.heroes.set! i {h with found := []}}
  return (w,minds)

/-- A game between two ticks: its world, the orders that still hold and the minds of the players. -/
structure Game where
  world : World
  orders : Array Order
  minds : Array Lab.Mind
  deriving Inhabited

def Game.begin_ (g : @& Horde) (seats : @& Array Seat) (seed : Lab.Dice) : Game :=
  let world := Horde.begin_ g (seats.map (·.kit)) seed
  {world, orders := seats.map fun _ => {}, minds := (Array.range seats.size).map fun i => {dice := ⟨Lab.scramble (seed.state+0x51AFD7ED558CCD*(i+1).toUInt64)⟩}}

/-- The players look and choose, and then the world moves by one tick. -/
def Game.next (g : @& Horde) (seats : @& Array Seat) (x : Game) : Game := Id.run do
  let {world,orders,minds} := x
  if world.over.isSome then return {world,orders,minds}
  let mut orders := orders
  let (w,l) := choose g seats world minds
  let mut minds := l
  for i in [0:seats.size] do
    let p := seats[i]!.player
    if (w.all+i)%max 1 p.every ≠ 0 then
      -- A power is one press.
      if orders[i]!.cast.isSome then orders := orders.modify i ({· with cast := none})
    else if w.heroes[i]!.up then
      let (o,m) := p.think g (look g w i p.late) minds[i]!
      orders := orders.set! i o
      minds := minds.set! i m
  return {world := step g w orders, orders, minds}

/-- The hero `i` gets a new order in this tick. -/
def Game.asks (seats : @& Array Seat) (x : Game) (i : Nat) : Bool := match seats[i]?,x.world.heroes[i]? with
  | some s,some h => (x.world.all+i)%max 1 s.player.every = 0 && h.up
  | _,_ => false
/-- The computer player of a seat for `party`. -/
def Player.lab (g : Horde) (p : Player) : Lab.Player View Order := {name := p.name, choose := fun v m => let (o,m) := p.think g v m; (some o,m)}
/-- The game as a `Lab.Party`. Use it to give a hero a player of your own, or to add rules around a tick: `{g.party seats with step := ...}`. The time of reaction, the time between two orders and the choice of upgrades and items come from `seats`.
The heroes see the world before these choices, and `play` shows them the world after them. So the two can differ a little. -/
def party (g : Horde) (seats : Array Seat) : Lab.Party Game Order View := {
  seats := seats.size, asks := Game.asks seats, view := fun i x => look g x.world i ((seats[i]?.map (·.player.late)).getD 0)
  step := fun x moves =>
    if x.world.over.isSome then x else
    let (world,minds) := choose g seats x.world x.minds
    let orders := x.orders.mapIdx fun i o => ((moves[i]?).join).getD {o with cast := none}
    {world := Horde.step g world orders, orders, minds}
  over := fun x => x.world.over.map fun e => if e == .won then List.range seats.size else []
  worth := fun x i => ((x.world.heroes[i]?.map (·.health)).getD 0 : Nat)}

/-- Play up to `limit` ticks. The course has one mark for each `every` ticks. -/
def play (g : @& Horde) (seats : @& Array Seat) (seed : Lab.Dice) (limit : Nat := 40000) (every : Nat := 200) : Report := Id.run do
  let mut x := Game.begin_ g seats seed
  let mut course := #[]
  for t in [0:limit] do
    if x.world.over.isSome then break
    if every != 0 && t%every = 0 then
      let w := x.world
      course := course.push {tick := t, health := w.heroes.foldl (fun n h => n+h.health*100/max 1 h.kit.health) 0/max 1 w.heroes.size, foes := w.foes.size, balls := w.balls.size
                             level := (w.heroes[0]?.map (·.level)).getD 0, dealt := w.heroes.foldl (fun n h => n+h.dealt.sum) 0 : Mark}
    x := x.next g seats
  return x.world.report g course.toList

/-- One hero alone. -/
def solo (g : @& Horde) (kit : Kit) (p : Player) (seed : Lab.Dice) (limit : Nat := 40000) : Report := play g #[{kit, player := p}] seed limit

/-! ## Many games -/

/-- The reports for the seeds from `first` on. -/
def sample (g : @& Horde) (seats : @& Array Seat) (runs : Nat) (first : Nat := 0) (limit : Nat := 40000) (tasks : Nat := 8) : List Report :=
  Lab.sweepWith runs (fun _ => g.own) (fun g k => play g seats (.ofSeed (first+k)) limit) tasks

def rate (l : List Report) : Rat := Lab.share l (·.won)
/-- Games that a limit of ticks stopped. If this is not zero, look for a game that never ends. -/
def unfinished (l : List Report) : Nat := l.countP (·.ending == .late)
def average (l : List Report) (f : Report → Nat) : Rat := ((l.map f).sum : Nat)/(max 1 l.length : Nat)

/-- Add the numbers of equal names. -/
def total (l : List (List (String × Nat))) : List (String × Nat) := l.flatten.foldl (init := []) fun out (n,k) => if out.any (·.1 == n) then out.map fun (m,j) => if m == n then (m,j+k) else (m,j) else out ++ [(n,k)]
/-- The part of all damage that each weapon does, in percent. -/
def credit (l : List Report) : List (String × Nat) :=
  let t := total (l.flatMap fun r => r.heroes.map (·.dealt))
  let all := (t.map (·.2)).sum
  t.map fun (n,k) => (n,k*100/max 1 all)
/-- The part of all lost health that each enemy takes, in percent. -/
def blame (l : List Report) : List (String × Nat) :=
  let t := total (l.flatMap fun r => r.heroes.map (·.taken))
  let all := (t.map (·.2)).sum
  t.map fun (n,k) => (n,k*100/max 1 all)

/-- The win rate of the games in which the first hero has an upgrade, the rate of the others, and the number of the games with it. Read it for players who choose by chance. A late upgrade comes only in long games, so
its rate is too high. `Horde.gifts` does not have this error. -/
def withPick (l : List Report) (name : String) : Rat × Rat × Nat :=
  let (a,b) := l.partition fun r => 0 < r.hero.took name
  (rate a,rate b,a.length)

/-- The win rate if the hero starts with one upgrade more, for each upgrade that is open at the start, in the same seeds. An upgrade with needs has no entry. -/
def gifts (g : @& Horde) (kit : Kit) (p : Player) (runs : Nat) (first : Nat := 0) (limit : Nat := 40000) : List (String × Rat) :=
  let h := Hero.start g kit (0,0)
  (g.upgrades.toList.filter (·.open_ g h)).map fun u => (u.name,rate (sample g #[{kit := u.apply 1 kit, player := p}] runs first limit))

/-- The same game without an upgrade. -/
def without (g : Horde) (name : String) : Horde := {g with upgrades := g.upgrades.filter (·.name != name)}

end Gamelib.Horde
