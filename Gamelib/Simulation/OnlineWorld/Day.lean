import Gamelib.Simulation.OnlineWorld.World

/-! One day of an online world. The players come in the order of their minutes. Each one signs up for battles, works, sells, buys gear and grants a wish. A group starts as soon as its last member
signs up.

A player is a simple rule: it compares the pay of the works with an error, asks about the usual price, and pays at most what a good is worth in its own time. Prices come only from these offers and
bids. -/

namespace Gamelib.OnlineWorld
open Supply (Bill)

/-- The world with numbers instead of names, for speed. -/
structure Plan where
  world : OnlineWorld
  takes : Array (Bill Nat)
  gives : Array (Bill Nat)
  trades : Array (Option Nat)
  uses : Array (Bill Nat)
  scraps : Array (Bill Nat)
  /-- How much each kind likes each work. -/
  likes : Array (Array Nat)
  /-- The battles, the one with the best pieces first. -/
  order : Array Nat
  /-- The goods that are gear. -/
  gears : Array (Nat × Nat)
  /-- The greatest amount of each good that a player keeps: enough for two evenings with each battle. -/
  packs : Array Nat
  deriving Inhabited

/-- Make the numbers. A name without a good disappears here, so call `OnlineWorld.issues` first. -/
def _root_.Gamelib.OnlineWorld.plan (w : OnlineWorld) : Plan :=
  let bill (l : Bill) : Bill Nat := l.filterMap fun (n,k) => (w.goods.findIdx? (·.name == n)).map (·,k)
  let uses := w.contents.map (bill ·.uses)
  {world := w, takes := w.works.map (bill ·.takes), gives := w.works.map (bill ·.gives), trades := w.works.map fun k => k.trade.bind fun t => w.trades.findIdx? (·.1 == t)
   uses, scraps := w.contents.map (bill ·.scraps), likes := w.kinds.map fun k => w.works.map fun x => (k.likes.lookup x.name).getD 100
   order := (Array.range w.contents.size).qsort fun a b => (w.contents[b]!).loot < (w.contents[a]!).loot || (w.contents[b]!).loot = (w.contents[a]!).loot && a < b
   gears := w.goods.zipIdx.filterMap fun (g,i) => g.wears.map (i,·)
   packs := Array.range w.goods.size |>.map fun g => uses.foldl (fun n b => n+2*((b.lookup g).getD 0)) 0}

/-- A number from the weights, as the place in the list. -/
private def draw (dice : Lab.Dice) (l : List Nat) : Nat × Lab.Dice :=
  let (n,dice) := dice.roll l.sum
  let rec go : List Nat → Nat → Nat → Nat
    | [],_,k => k-1
    | a :: l,n,k => if n < a then k else go l (n-a) (k+1)
  (go l n 0,dice)
private def roleOf (n : Nat) : Role := match n with | 0 => .defend | 1 => .heal | _ => .harm

/-- The world before its first day. All players exist, and each one waits for the first day of its own. -/
def Plan.begin_ (p : @& Plan) (seed : Nat) : State := Id.run do
  let w := p.world
  let mut dice := Lab.Dice.ofSeed seed
  let mut people := #[]
  for h : k in [0:w.kinds.size] do
    let kind := w.kinds[k]
    let (a,b,c) := kind.roles
    for _ in [0:kind.count] do
      let (role,d) := draw dice [a,b,c]
      let (other,d) := draw d [a,b,c]
      let (two,d) := d.chance kind.second
      let (trade,d) := draw d (w.trades.map (·.2))
      let (skill,d) := d.roll (kind.skill.2-kind.skill.1+1)
      let (born,d) := d.roll (kind.joins.2-kind.joins.1+1)
      dice := d
      -- The second role is never the first one.
      let other := if other = role then (role+1)%3 else other
      people := people.push {kind := k, role := roleOf role, second := if two then some (roleOf other) else none, trade, skill := kind.skill.1+skill, born := kind.joins.1+born
                             slots := .replicate w.slots w.gear, bag := .replicate w.goods.size 0
                             locks := .replicate w.contents.size 0, marks := .replicate w.contents.size 0, gain := kind.joins.1+born : Person}
  return {people, books := .replicate w.goods.size {}, prices := w.goods.map (·.guess), flow := .replicate w.goods.size (people.size/20), rounds := .replicate w.works.size 0
          yields := .replicate w.works.size 100, sources := .replicate (w.works.size+3) 0, sinks := .replicate sinkNames.length 0
          minutes := .replicate w.works.size 0, value := .replicate w.works.size 0, groups := .replicate w.contents.size (0,
            0), dry := .replicate w.contents.size 0, waits := .replicate (3*w.contents.size) {}, week := .replicate w.kinds.size {}, dice}

/-- `Array.modify` as a call of its own. In its place the compiler keeps a second user of the array and copies all entries. -/
@[noinline] private def _root_.Array.change {A : Type} (l : Array A) (i : Nat) (f : A → A) : Array A := l.modify i f

namespace State
private def mint (s : State) (k n : Nat) : State := if n = 0 then s else {s with minted := s.minted+n, sources := s.sources.modify k (·+n)}
private def burn (s : State) (k n : Nat) : State := if n = 0 then s else {s with burned := s.burned+n, sinks := s.sinks.modify k (·+n)}

/-- Trade in one book. The book leaves the state for this time, so nothing copies its orders. -/
@[inline] private def trade (s : State) (g : Nat) (f : Book → Book × Array Fill) : State × Array Fill :=
  let (book,books) := s.books.swapAt! g {}
  let (book,fills) := f book
  ({s with books := books.set! g book},fills)

/-- Buy up to `amount` units for at most `limit` coins each, first from the cheaper one of the market and the shop. The rest becomes a bid if `waits`. `p` is the player with the number `i`, who is
not in `s.people` now. -/
private def purchase (w : @& OnlineWorld) (s : State) (day i : Nat) (p : Person) (g limit amount : Nat) (waits : Bool) : State × Person := Id.run do
  let shop := (w.goods[g]!).shop
  let mut s := s
  let mut p := p
  let limit := match shop with | some c => min limit c | none => limit
  if limit = 0 || amount = 0 then return (s,p)
  if w.market ≤ p.level then
    let (s',fills) := s.trade g (·.buy limit (min amount (p.coin/limit)))
    s := s'
    if !fills.isEmpty then
      for f in fills do
        let coins := f.price*f.amount
        let cut := coins*w.cut/100
        p := {p with coin := p.coin-coins, bag := p.bag.modify g (·+f.amount)}
        if f.owner = i then p := {p with coin := p.coin+(coins-cut)} else s := {s with people := s.people.change f.owner fun q => {q with coin := q.coin+(coins-cut)}}
        s := s.burn 2 cut
      let left := amount-Book.Fill.units fills
      if left = 0 then return (s,p)
      return ← rest s p left
  rest s p amount
where rest (s : State) (p : Person) (left : Nat) : Id (State × Person) := do
  match (w.goods[g]!).shop with
  | some c =>
    if c ≤ limit then
      let n := min left (p.coin/max 1 c)
      return (s.burn 1 (n*c),{p with coin := p.coin-n*c, bag := p.bag.modify g (·+n)})
  | none => pure ()
  if waits && w.market ≤ p.level then
    -- Nobody shows the whole limit. A bid lies at most a tenth above the usual price.
    let bid := min limit (s.prices[g]!*11/10+1)
    let n := min left (p.coin/bid)
    return ({s with books := s.books.change g (·.bid i bid n (day+w.lasts))},{p with coin := p.coin-n*bid})
  return (s,p)

/-- Sell all of a good above `keep`. The player asks about the usual price, goes below the best offer by one coin, and takes a bid that is nearly as good. If the game pays more, the good goes to
the vendor. -/
private def market (w : @& OnlineWorld) (s : State) (day i : Nat) (p : Person) (g keep : Nat) (flips : Bool) : State × Person := Id.run do
  let have_ := p.bag[g]!
  if have_ ≤ keep then return (s,p)
  let amount := have_-keep
  let good := w.goods[g]!
  let usual := s.prices[g]!
  let (roll,dice) := s.dice.roll 9
  let (offer,bid) := (s.books[g]!.bestOffer,s.books[g]!.bestBid)
  let near := usual*(96+roll+(if flips then 4 else 0))/100
  let ask := match offer with | some o => max (usual*92/100) (min near (o-1)) | none => near
  let ask := max 1 ask
  let mut s := {s with dice}
  let mut p := p
  if w.market ≤ p.level && good.vendor < ask*(100-w.cut)/100 then
    let mut left := amount
    if bid.any (ask*97/100 ≤ ·) then
      let (s',fills) := s.trade g (·.sell (ask*97/100) amount)
      s := s'
      for f in fills do
        let coins := f.price*f.amount
        let cut := coins*w.cut/100
        p := {p with coin := p.coin+(coins-cut)}
        if f.owner = i then p := {p with bag := p.bag.modify g (·+f.amount)} else s := {s with people := s.people.change f.owner fun q => {q with bag := q.bag.modify g (·+f.amount)}}
        s := s.burn 2 cut
      left := amount-Book.Fill.units fills
    let fee := min p.coin (ask*left*w.post/1000)
    s := {s with books := s.books.change g (·.offer i ask left (day+w.lasts))}.burn 2 fee
    return (s,{p with coin := p.coin-fee, bag := p.bag.modify g (·-amount)})
  if good.vendor = 0 then return (s,p)
  return (s.mint (w.works.size+1) (good.vendor*amount),{p with coin := p.coin+good.vendor*amount, bag := p.bag.modify g (·-amount)})

/-- The coins that a player gives for 100 minutes: the usual income, or a part of the purse of a rich player. -/
private def time (w : @& OnlineWorld) (p : @& Person) : Nat := max (max w.wage p.pay) (p.coin/max 1 w.thrift)

/-- The usual worth of a bill, after the cut of the market or at the vendor. -/
private def worth (w : @& OnlineWorld) (s : @& State) (l : @& Bill Nat) : Nat := l.foldl (fun n (g,k) => n+k*max (w.goods[g]!).vendor (s.prices[g]!*(100-w.cut)/100)) 0
private def price (w : @& OnlineWorld) (s : @& State) (l : @& Bill Nat) : Nat := l.foldl (fun n (g,k) => n+k*(match (w.goods[g]!).shop with | some c => min c s.prices[g]! | none => s.prices[g]!)) 0

/-- What 100 minutes of each work pay at the usual prices, seen from the market of this moment. If more goods wait there than people buy on a usual day, the price counts for a part. -/
def pays (p : @& Plan) (s : @& State) : Array Int := p.world.works.mapIdx fun k x =>
  let sold := p.gives[k]!.foldl (init := 0) fun n (g,a) =>
    let book := s.books[g]!
    let need := s.flow[g]!+book.wanted
    let price := s.prices[g]!*(100-p.world.cut)/100
    n+a*max (p.world.goods[g]!).vendor (if book.stock ≤ need then price else price*need/book.stock)
  ((x.coin*100+sold*s.yields[k]! : Nat)-(100*(x.fee+price p.world s p.takes[k]!) : Nat) : Int)/(max 1 x.minutes : Nat)

/-- Give points for a work or a battle, and raise the level. -/
private def learn (w : @& OnlineWorld) (day n : Nat) (p : Person) : Person := Id.run do
  if w.cap ≤ p.level then return p
  let mut xp := p.xp+n
  let mut level := p.level
  for _ in [0:w.cap] do
    if level < w.cap && w.need level ≤ xp then
      xp := xp-w.need level
      level := level+1
  if level = p.level then return {p with xp}
  return {p with xp, level, gain := day, grown := if level = w.cap then some day else none}

/-- Work for some minutes. The answer holds the minutes that went by. -/
private def labor (q : @& Plan) (s : State) (day i : Nat) (p : Person) (k minutes tired : Nat) (did : Nat) : State × Person × Nat := Id.run do
  let w := q.world
  let x := w.works[k]!
  let mut s := s
  let mut p := p
  let mut n := minutes/max 1 x.minutes
  if let some m := x.most then n := min n (m-did)
  if x.fee != 0 then n := min n (p.coin/x.fee)
  if n = 0 then return (s,p,0)
  let takes := q.takes[k]!
  let gives := q.gives[k]!
  if !takes.isEmpty then
    -- The most that this player can pay for the goods without a loss.
    let gain := worth w s gives+x.coin-x.fee
    let cost := max 1 (price w s takes)
    for (g,a) in takes do
      let missing := n*a-p.bag[g]!
      if missing != 0 then
        let limit := min ((s.prices[g]!)*6/5+1) ((s.prices[g]!)*gain*95/(100*cost))
        (s,p) := s.purchase w day i p g limit missing true
    n := Supply.afford (p.bag[·]!) takes n
    if n = 0 then return (s,p,0)
    p := {p with bag := Supply.spend p.bag takes n}
  let used := s.rounds[k]!+n
  let crowd := match x.room with | some room => if used ≤ room then 100 else 100*room/used | none => 100
  let part := crowd*tired
  let coin := n*x.coin*tired/100
  -- The rest of a division becomes a unit by chance, so small amounts do not disappear.
  for (g,a) in gives do
    let all := n*a*part
    let (roll,dice) := s.dice.roll 10000
    s := {s with dice}
    let units := all/10000+(if roll < all%10000 then 1 else 0)
    p := {p with bag := p.bag.modify g (·+units)}
  let fee := n*x.fee
  let value := (worth w s gives*n*part/10000+coin)-fee-price w s takes*n
  let spent := n*x.minutes
  let day_ := s.week[p.kind]!
  s := {s with rounds := s.rounds.set! k used, minutes := s.minutes.modify k (·+spent), value := s.value.modify k (·+value)
               week := s.week.set! p.kind {day_ with earned := day_.earned+value, worked := day_.worked+spent}}
  s := (s.mint k coin).burn 0 fee
  p := {p with coin := p.coin+coin-fee, pay := (3*p.pay+100*value/max 1 spent)/4}
  return (s,learn w day (n*x.xp*tired*w.helps day p.level/10000) p,spent)

/-- A player in a queue: the number, the minute of the sign-up and the last minute of play. -/
abbrev Ticket := Nat × Nat × Nat

/-- A player for whom an early battle has no new points and no new thing. Such a player comes as a guide. -/
private def guides (c : @& Content) (k : Nat) (p : @& Person) : Bool := c.levels.any (·.2 < p.level) && !c.lasting.any (p.marks[k]! < ·.2)

/-- The battles in which a player wants to fight today, and what is left of the minutes. -/
private def wants (q : @& Plan) (s : State) (day i : Nat) (p : Person) (minutes : Nat) : State × Person × Array Nat × Nat := Id.run do
  let w := q.world
  let mut s := s
  let mut p := p
  let mut left := minutes
  let mut out := #[]
  let gear := p.gear/max 1 w.slots
  let low := p.worst.2
  let mut better := false
  for k in q.order do
    let c := w.contents[k]!
    if let some (from_,_) := c.levels then
      -- Somebody who learns comes for the points and the lasting thing. Somebody who has both comes for the coins of a guide, and more often if they pay well.
      if from_ ≤ p.level && c.open_.contains (day%7) && p.locks[k]! < c.weekly && c.minutes ≤ left && 10 ≤ c.odds.at_ ((c.flat.getD gear)+c.eases*(c.tries-1)) p.skill then
        let (roll,dice) := s.dice.roll 100
        s := {s with dice}
        let pays := (c.guide+c.coin)*5000/(max 1 c.minutes*max 1 (time w p))
        if !guides c k p then
          left := left-c.minutes
          out := out.push k
        else if c.guide != 0 && roll < pays then out := out.push k
    else if p.level = w.cap && low < c.loot then
      better := true
      if c.open_.contains (day%7) && c.gear ≤ gear && p.locks[k]! < c.weekly && c.minutes ≤ left && 10 ≤ c.odds.at_ (gear+c.eases*(c.tries-1)) p.skill then
        for (g,a) in q.uses[k]! do
          -- A player keeps the goods for two evenings, so an empty market does not stop the next one.
          if p.bag[g]! < 2*a then
            (s,p) := s.purchase w day i p g (time w p*(w.goods[g]!).worth/100) (2*a-p.bag[g]!) true
        left := left-c.minutes
        out := out.push k
  if p.level = w.cap && !better && p.done.isNone then p := {p with done := some day}
  return (s,p,out,left)

/-- The group fights, and each member gets the results. -/
private def fight (q : @& Plan) (s : State) (day k : Nat) (team : Array Nat) : State := Id.run do
  let w := q.world
  let c := w.contents[k]!
  let uses := q.uses[k]!
  let mut s := s
  let mut gear := 0
  let mut skill := 0
  let lacks (p : Person) := c.lasting.any (p.marks[k]! < ·.2)
  let fresh := team.any fun i => lacks s.people[i]!
  for i in team do
    let p := s.people[i]!
    let ready := Supply.afford (p.bag[·]!) uses 1 = 1
    gear := gear+c.flat.getD (p.gear/max 1 w.slots)-(if ready then 0 else c.dry)
    skill := skill+p.skill
    if !ready then s := {s with dry := s.dry.modify k (·+1)} else if !uses.isEmpty then s := {s with people := s.people.change i fun p => {p with bag := Supply.spend p.bag uses}}
  let n := max 1 team.size
  let mut won := false
  let mut tries := 0
  for t in [0:max 1 c.tries] do
    if !won then
      tries := tries+1
      let (ok,dice) := s.dice.chance (c.odds.at_ (gear/n+c.eases*t) (skill/n))
      s := {s with dice}
      won := ok
  s := {s with groups := s.groups.modify k fun (a,b) => (a+1,b+(if won then 1 else 0))}
  for i in team do
    let fee := min (s.people[i]!).coin (tries*c.fee)
    s := {s with people := s.people.change i fun p => {p with coin := p.coin-fee}}.burn 3 fee
    if won then
      let coin := c.coin+(if fresh && !lacks s.people[i]! then c.guide else 0)
      s := s.mint w.works.size coin
      let (found,dice) := s.dice.chance c.chance
      let (slot,dice) := dice.roll w.slots
      s := {s with dice, people := s.people.change i fun p => Id.run do
        let mut p := {p with coin := p.coin+coin, locks := p.locks.modify k (·+1), marks := p.marks.modify k (·+1)}
        if c.lasting.any (p.marks[k]! = ·.2) then p := {p with gain := day}
        if c.xp != 0 then p := learn w day (c.xp*w.helps day p.level/100) p
        if found then
          if p.slots[slot]! < c.loot then p := {p with slots := p.slots.set! slot c.loot, gain := day}
          else p := {p with bag := Supply.gain p.bag q.scraps[k]!}
        if c.marks != 0 && c.marks ≤ p.marks[k]! then
          let (j,low) := p.worst
          if low < c.loot then p := {p with slots := p.slots.set! j c.loot, marks := p.marks.modify k (·-c.marks), gain := day}
        return p}
  return s

/-- The question about a missing role: move players from the queues with players to spare to the queues that need them. The old minute of the sign-up stays. -/
private def lend (q : @& Plan) (s : @& State) (queues : Array (Array Ticket)) (late agree now k at_ : Nat) : Array (Array Ticket) := Id.run do
  let c := q.world.contents[k]!
  let need := #[c.seats.1,c.seats.2.1,c.seats.2.2]
  let here (t : Ticket) := now ≤ t.2.2
  let guide (t : Ticket) := guides c k s.people[t.1]!
  if !(List.range 3).any fun r => queues[at_+r]!.any fun t => t.2.1+late ≤ now && here t && !guide t then return queues
  let mut queues := queues
  for r in [0:3] do
    for _ in [0:need[r]!-queues[at_+r]!.countP here] do
      let spare (free : Bool) := (List.range 3).findSome? fun o =>
        let l := queues[at_+o]!
        if o = r || l.countP here ≤ need[o]! then none else (l.findIdx? fun t => here t && guide t == free && t.1*37%100 < agree).map (o,·)
      let some (o,j) := (spare true).orElse fun _ => spare false | break
      let t := queues[at_+o]![j]!
      queues := (queues.modify (at_+o) (·.eraseIdxIfInBounds j)).modify (at_+r) (·.push t)
  return queues

/-- Start a group if each role has enough players who are still there. -/
private def gather (q : @& Plan) (s : State) (queues : Array (Array Ticket)) (day now k at_ : Nat) : State × Array (Array Ticket) := Id.run do
  let c := q.world.contents[k]!
  let need := #[c.seats.1,c.seats.2.1,c.seats.2.2]
  let mut s := s
  let mut queues := match q.world.lend with
    | some (late,agree) => if c.levels.isSome then s.lend q queues late agree now k at_ else queues
    | none => queues
  if !(List.range 3).all fun r => need[r]! ≤ queues[at_+r]!.size then return (s,queues)
  -- An early battle needs somebody who learns. These players get the seats first, and guides fill the rest.
  let guide (t : Ticket) := guides c k s.people[t.1]!
  if c.levels.isSome then
    for r in [0:3] do queues := queues.modify (at_+r) fun l => let l := l.filter fun t => now ≤ t.2.2 || !guide t; l.filter (!guide ·) ++ l.filter guide
    if (List.range 3).all fun r => (queues[at_+r]![0]?).all guide then return (s,queues)
  for r in [0:3] do
    let gone := queues[at_+r]!.countP (·.2.2 < now)
    if gone != 0 then
      s := {s with waits := s.waits.modify (3*k+r) fun x => {x with missed := x.missed+gone}}
      queues := queues.modify (at_+r) (·.filter (now ≤ ·.2.2))
  if !(List.range 3).all fun r => need[r]! ≤ queues[at_+r]!.size then return (s,queues)
  let mut team := #[]
  for r in [0:3] do
    for t in queues[at_+r]!.extract 0 need[r]! do
      team := team.push t.1
      let free := guide t
      s := {s with waits := if free then s.waits else s.waits.modify (3*k+r) fun x => {x with found := x.found+1, minutes := x.minutes+(now-t.2.1)}
                   people := s.people.change t.1 fun p => if p.met.isSome then {p with played := if free then p.played+c.minutes else p.played} else {p with met := some (p.played-(t.2.2-now))}}
    queues := queues.modify (at_+r) fun l => l.extract need[r]! l.size
  return (s.fight q day k team,queues)

/-- The place of the first queue of a battle. Each battle has three queues for each bracket. -/
private def places (w : @& OnlineWorld) : Array Nat × Nat := w.contents.foldl (fun (l,n) c => (l.push n,n+3*max 1 c.brackets)) (#[],0)

/-- The whole visit of one player, apart from the battles. The answer names the battles for the sign-up. -/
private def visit (q : @& Plan) (s : State) (pays : @& Array Int) (day i : Nat) (p : Person) (minutes : Nat) : State × Person × Array Nat := Id.run do
  let w := q.world
  let kind := w.kinds[p.kind]!
  let mut s := s
  let mut p := p
  let mut fights := #[]
  let mut left := minutes
  if !kind.program && kind.raids != 0 then
    let budget := minutes*kind.raids/100
    let (s',p',f,rest) := s.wants q day i p budget
    s := s'
    p := p'
    fights := f
    left := minutes-(budget-rest)
  -- Work in up to six parts. A work without its goods leaves the list of this visit.
  let part := max 30 (minutes/5)
  let mut closed : Array Nat := .replicate w.works.size 0
  let mut worked := 0
  let likes := q.likes[p.kind]!
  let wage := time w p
  for _ in [0:8] do
    if left < 5 then break
    let mut best : Option (Nat × Int) := none
    for h : k in [0:w.works.size] do
      let x := w.works[k]
      if closed[k]! < (x.most.getD 1000000) && x.level ≤ p.level && x.minutes ≤ left && (q.trades[k]!).all (· = p.trade) && (!kind.program || x.simple) then
        let climb : Int := if p.level < w.cap then (x.xp*wage/max 1 x.minutes : Nat) else 0
        let (roll,dice) := s.dice.roll (2*kind.blur+1)
        s := {s with dice}
        let score := (pays[k]!+climb)*(likes[k]!*(100-kind.blur+roll) : Nat)
        if 0 < score && best.all (·.2 < score) then best := some (k,score)
    let some (k,_) := best | break
    let tired := match w.tires with | some (m,n) => if m ≤ worked then n else 100 | none => 100
    let (s',p',spent) := s.labor q day i p k (min left part) tired closed[k]!
    s := s'
    p := p'
    if spent = 0 then closed := closed.set! k 1000000 else
      worked := worked+spent
      left := left-spent
      closed := closed.modify k (·+spent/max 1 (w.works[k]!).minutes)
  for g in [0:w.goods.size] do
    if p.bag[g]! != 0 then
      let keep := if kind.raids != 0 && !kind.program then q.packs[g]! else 0
      (s,p) := s.market w day i p g keep kind.flips
  if p.level = w.cap && !kind.program then
    -- Gear from the market, one piece on a day.
    let (slot,low) := p.worst
    for (g,level) in q.gears do
      if low+1 < level && low = p.worst.2 then
        let before := p.bag[g]!
        (s,p) := s.purchase w day i p g (time w p*(w.goods[g]!).worth*(level-low)/100) 1 false
        if before < p.bag[g]! then p := {p with bag := p.bag.modify g (·-1), slots := p.slots.set! slot level, gain := day}
    if let some (_,c) := w.wishes[p.wishes]? then
      if 2*c ≤ p.coin then
        s := s.burn 4 c
        p := {p with coin := p.coin-c, wishes := p.wishes+1, gain := day}
  if kind.flips && w.goods.size != 0 then
    let (g,dice) := s.dice.roll w.goods.size
    s := {s with dice}
    if (w.goods[g]!).shop.isNone then (s,p) := s.purchase w day i p g (s.prices[g]!*88/100) (p.coin/(3*max 1 s.prices[g]!)) false
  return (s,p,fights)

/-- The end of a day: old orders go home, the usual prices move, and the records grow. -/
private def night (q : @& Plan) (s : State) (day : Nat) : State := Id.run do
  let w := q.world
  let mut s := s
  let mut volumes := #[]
  for g in [0:w.goods.size] do
    let book := s.books[g]!
    let usual := s.prices[g]!
    let (book',offers,bids) := book.close day
    volumes := volumes.push book.units
    -- Half of the way to the mean price of the day. If more goods wait than went, the price falls by three percent more, and if more bids wait than goods, it rises by three percent more.
    let next := if book.units != 0 then (usual+book.coins/book.units+1)/2 else usual
    let (over,under) := (book.stock,book.wanted)
    let step := max 1 (usual*3/100)
    let next := if book.units+under < over then next-min next step else if over < under then next+step else next
    s := {s with flow := s.flow.modify g fun n => (6*n+book.units)/7}
    s := {s with books := s.books.set! g book', prices := s.prices.set! g (max 1 next)}
    for o in offers do s := {s with people := s.people.change o.owner fun p => {p with bag := p.bag.modify g (·+o.amount)}}
    for o in bids do s := {s with people := s.people.change o.owner fun p => {p with coin := p.coin+o.amount*o.price}}
  -- A trade or an old bid can pay somebody who has left.
  for i in [0:s.people.size] do
    let p := s.people[i]!
    if p.gone.isSome && p.coin != 0 then s := {s with people := s.people.change i fun p => {p with coin := 0}}.burn 6 p.coin
  let yields := w.works.mapIdx fun k x => match x.room with | some room => if s.rounds[k]! ≤ room then 100 else 100*room/s.rounds[k]! | none => 100
  let full := day%7 = 6 || day+1 = w.days
  let mut heads := 0
  let mut coins := s.books.foldl (fun n b => n+b.escrow) 0
  let mut week := s.week
  for p in s.people do
    if p.born ≤ day && p.gone.isNone then
      heads := heads+1
      coins := coins+p.coin
      if full then week := week.modify p.kind fun x => {x with heads := x.heads+1, gear := x.gear+p.gear, level := x.level+p.level, coins := x.coins+p.coin}
  s := {s with yields, rounds := .replicate w.works.size 0, days := s.days.push {heads, coins, prices := s.prices, volumes, minted := s.minted, burned := s.burned}}
  if full then s := {s with weeks := s.weeks.push week, lines := s.lines.push s.waits, week := .replicate w.kinds.size {}}
  return s

/-- One day. -/
def day (q : @& Plan) (s : State) : State := Id.run do
  let w := q.world
  let day := s.days.size
  let mut s := s
  let (places,size) := places w
  let mut queues : Array (Array Ticket) := .replicate size #[]
  -- The visits of the day by quarters of an hour.
  let mut visits : Array (Array (Nat × Nat)) := .replicate 96 #[]
  let mut farmers := #[]
  -- The coins of each player in bids, for the dues.
  let mut lying : Array Nat := #[]
  if day%7 = 0 && w.dues.isSome && w.duesOnBids then
    lying := s.books.foldl (fun l b => b.bids.foldl (fun l o => l.modify o.owner (·+o.amount*o.price)) l) (.replicate s.people.size 0)
  for i in [0:s.people.size] do
    let p := s.people[i]!
    if p.gone.isSome || day < p.born then continue
    let kind := w.kinds[p.kind]!
    if p.born = day then
      s := {s with people := s.people.change i fun p => {p with coin := p.coin+w.coin}}.mint (w.works.size+2) w.coin
    let (a,dice) := s.dice.roll 10000
    let (b,dice) := dice.roll 10
    let (c,dice) := dice.roll (2*kind.spread+1)
    let (e,dice) := dice.roll 61
    let (f,dice) := dice.roll 1000
    s := {s with dice}
    if kind.program then
      farmers := farmers.push i
      if f < w.finds then
        s := {s with people := s.people.change i fun p => {p with coin := 0, bag := p.bag.map fun _ => 0, level := 0, xp := 0, pay := 0}}.burn 5 (s.people[i]!).coin
    if a < kind.leaves || (kind.patience < day-p.gain && b = 0) then
      s := {s with people := s.people.change i fun p => {p with coin := 0, bag := p.bag.map fun _ => 0, gone := some day}}.burn 6 (s.people[i]!).coin
      continue
    if day%7 = 0 then
      s := {s with people := s.people.change i fun p => {p with locks := p.locks.map fun _ => 0}}
      if let some (free,part) := w.dues then
        let coin := (s.people[i]!).coin
        let due := min coin ((coin+lying.getD i 0-free)*part/1000)
        s := {s with people := s.people.change i fun p => {p with coin := p.coin-due}}.burn 7 due
    let minutes := (kind.minutes.getD (day%7) 0)*(70+e)/100
    if minutes != 0 then
      let start := (kind.login+c-min kind.spread (kind.login+c))%1440
      visits := visits.modify (start/15) (·.push (i,min 1440 minutes))
  for slot in [0:96] do
    let now := 15*slot
    if w.lend.isSome then
      for h : k in [0:w.contents.size] do
        if (w.contents[k]).levels.isSome then
          for b in [0:max 1 (w.contents[k]).brackets] do (s,queues) := s.gather q queues day now k (places[k]!+3*b)
    let pays := if visits[slot]!.isEmpty then #[] else pays q s
    for (i,minutes) in visits[slot]! do
      let p := s.people[i]!
      let (s',p,fights) := s.visit q pays day i p minutes
      s := s'
      let kind := w.kinds[p.kind]!
      let role := p.role
      let second := p.second
      let skill := p.skill
      let cheat := kind.cheats != 0 && farmers.size != 0
      let purse := p.coin
      s := {s with people := s.people.set! i {p with played := p.played+minutes}}
      if cheat then
        let (a,dice) := s.dice.roll 1000
        let (k,dice) := dice.roll farmers.size
        s := {s with dice}
        if a < kind.cheats then
          let from_ := farmers[k]!
          let n := (s.people[from_]!).coin
          -- Only a purse with more coins than the own one is worth the money.
          if purse < n then s := {s with people := (s.people.change from_ fun p => {p with coin := 0}).modify i fun p => {p with coin := p.coin+n}}
      for k in fights do
        let c := w.contents[k]!
        let at_ := places[k]!+3*min (max 1 c.brackets-1) (skill*max 1 c.brackets/(100*max 1 ((c.odds.cells.getD 0 #[]).size)))
        let need := #[c.seats.1,c.seats.2.1,c.seats.2.2]
        -- A player with two roles takes the one that the queue misses more.
        let role := match second with | some r => if queues[at_+r.index]!.size*need[role.index]! < queues[at_+role.index]!.size*need[r.index]! then r else role | none => role
        queues := queues.modify (at_+role.index) (·.push (i,now,now+minutes))
        (s,queues) := s.gather q queues day now k at_
  for h : k in [0:w.contents.size] do
    for b in [0:max 1 (w.contents[k]).brackets] do
      for r in [0:3] do
        let n := queues[places[k]!+3*b+r]!.countP fun t => !guides w.contents[k] k s.people[t.1]!
        s := {s with waits := s.waits.modify (3*k+r) fun x => {x with missed := x.missed+n}}
  return s.night q day

end State

/-- Play all days of a world. The same seed gives the same world. -/
def _root_.Gamelib.OnlineWorld.play (w : OnlineWorld) (seed : Nat := 0) : State :=
  let q := anew w.plan
  w.days.fold (init := q.begin_ seed) fun _ _ s => s.day q

end Gamelib.OnlineWorld
