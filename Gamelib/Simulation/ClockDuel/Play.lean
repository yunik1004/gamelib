import Gamelib.Simulation.ClockDuel.Pilot

/-! The rules of a `ClockDuel` in motion: single steps on the state, the parts of a turn, and whole battles. -/

namespace Gamelib.ClockDuel

/-! ## The battle -/

/-- Take the used cards as a new deck. -/
def Side.renew (r : Rules) (s : Side) (d : Lab.Dice) : Side × Lab.Dice :=
  if !s.deck.isEmpty then (s,d) else if s.used.isEmpty then ({s with empty := true},d) else
  let (deck,d) := d.shuffle s.used
  ({s with deck,used := #[],renewed := s.renewed+1,shares := (deck.countP r.isClimax,deck.size) :: s.shares,dealt := (deck.countP r.isClimax,deck.size)},d)

/-- A battle in progress. `sides` holds the first and the second player. -/
structure State where
  one : Side
  two : Side
  dice : Lab.Dice
  /-- Points without a check that each side still has to take for a new deck. -/
  owed : Nat × Nat := (0,0)
  deriving Repr, Inhabited

namespace State
variable (r : Rules)

def side (s : State) (first : Bool) : Side := if first then s.one else s.two
def edit (s : State) (first : Bool) (f : Side → Side) : State := if first then {s with one := f s.one} else {s with two := f s.two}
def viewOf (s : State) (first : Bool) : View := view (s.side first) (s.side !first)
def roll (s : State) (n : Nat) : Nat × State := let (k,dice) := s.dice.roll n; (k,{s with dice})
/-- A side has lost, so the battle ends. -/
def over (s : State) : Bool := s.one.dead r || s.two.dead r

/-- Take the top card. A deck that is empty after it becomes a new deck at once. With `shown`, everybody sees the card. -/
def top (s : State) (first : Bool) (shown : Bool := false) : Option Nat × State :=
  let x := s.side first
  match x.deck.back? with
  | none => (none,s.edit first ({· with empty := true}))
  | some c =>
    let x := {x with deck := x.deck.pop,dealt := if shown then (x.dealt.1 - (r.isClimax c).toNat,x.dealt.2-1) else x.dealt}
    let (y,dice) := x.renew r s.dice
    let s := {s with dice}.edit first fun _ => y
    (some c,if x.renewed < y.renewed then {s with owed := if first then (s.owed.1+r.penalty,s.owed.2) else (s.owed.1,s.owed.2+r.penalty)} else s)

def draw (s : State) (first : Bool) : Nat → State
  | 0 => s
  | n+1 => match s.top r first with
    | (none,s) => s
    | (some c,s) => draw (s.edit first fun x => {x with hand := x.hand.push c}) first n

/-- Seven cards in the clock give a level. The player keeps the card with a new color, or else the least useful one, as the level card. -/
def rise (s : State) (first : Bool) : State := (List.range 2).foldl (init := s) fun s _ =>
  let x := s.side first
  if x.clock.size < r.clock then s else
  let l := x.clock.extract 0 r.clock
  let score (i : Nat) : Int := (if x.levels.any fun y => (r.card y).color = (r.card l[i]!).color then 0 else 40) - worth r (x.level+1) l[i]! - (if r.isClimax l[i]! then 60 else 0)
  let i := (Lab.best? (Array.range l.size) score).getD 0
  s.edit first fun x => {x with levels := l[i]! :: x.levels,used := x.used ++ l.eraseIdxIfInBounds i,clock := x.clock.extract r.clock x.clock.size}

/-- Take the points for new decks. They cannot be cancelled. -/
def pay (s : State) (first : Bool) : Nat → State
  | 0 => s
  | fuel+1 =>
    let n := if first then s.owed.1 else s.owed.2
    if n = 0 || (s.side first).dead r then s else
    let s := {s with owed := if first then (n-1,s.owed.2) else (s.owed.1,n-1)}
    match s.top r first true with
    | (none,s) => s
    | (some c,s) => pay ((s.edit first fun x => {x with clock := x.clock.push c}).rise r first) first fuel

/-- Reveal damage for a side. The answer holds the points that counted. With `sure`, no climax card stops the damage, and the climax cards count as points too. -/
def hurt (s : State) (first : Bool) (n : Nat) (sure : Bool := false) : Nat × State := Id.run do
  let mut s := s
  let mut open_ : Array Nat := #[]
  for _ in [0:n] do
    let (c,t) := s.top r first true
    s := t
    let some c := c | break
    open_ := open_.push c
    if !sure && r.isClimax c then
      return (0,(s.edit first fun x => {x with used := x.used ++ open_}).pay r first 8)
  s := (s.edit first fun x => {x with clock := x.clock ++ open_}).rise r first
  return (open_.size,s.pay r first 8)

/-- Take the best unit from the used cards. -/
def salvage (s : State) (first : Bool) : State :=
  let x := s.side first
  match Lab.best? ((Array.range x.used.size).filter fun i => (r.card x.used[i]!).kind = .unit) fun i => worth r x.level x.used[i]! with
  | none => s
  | some i => s.edit first fun x => {x with hand := x.hand.push x.used[i]!,used := x.used.eraseIdxIfInBounds i}

/-- One step of a text of `first`. `slot` is the place of the unit in the front row. -/
def act (s : State) (first : Bool) (slot : Option Nat) : Act → State
  | .draw n => (s.draw r first n).pay r first 8
  | .salvage n => (List.range n).foldl (fun s _ => s.salvage r first) s
  | .search n => Id.run do
    let mut s := s
    let mut l := #[]
    for _ in [0:n] do
      let (c,t) := s.top r first true
      s := t
      if let some c := c then l := l.push c
    let i := (Lab.best? (Array.range l.size) fun i => worth r (s.side first).level l[i]!).getD 0
    if h : i < l.size then s := s.edit first fun x => {x with hand := x.hand.push l[i],used := x.used ++ l.eraseIdx i}
    return s.pay r first 8
  | .heal n => s.edit first fun x => {x with clock := x.clock.extract 0 (x.clock.size-n),used := x.used ++ x.clock.extract (x.clock.size-n) x.clock.size}
  | .burn n => (s.hurt r (!first) n).2
  | .stock n => ((List.range n).foldl (init := s) fun s _ => match s.top r first with | (some c,s) => s.edit first fun x => {x with stock := c :: x.stock} | (none,s) => s).pay r first 8
  | .power n => match slot with | some k => s.edit first fun x => {x with front := x.front.modify k (·.map fun b => {b with power := b.power+n})} | none => s
  | .soul n => match slot with | some k => s.edit first fun x => {x with front := x.front.modify k (·.map fun b => {b with soul := b.soul+n})} | none => s
  | .recycle n =>
    let x := s.side first
    let climax := x.used.filter r.isClimax
    let rest := x.used.filter (!r.isClimax ·)
    let (deck,dice) := s.dice.shuffle (x.deck ++ climax ++ rest.extract 0 n)
    {s with dice}.edit first fun x => {x with deck,used := rest.extract n rest.size,dealt := (x.dealt.1+climax.size,x.dealt.2+climax.size+min n rest.size)}

/-- Pay from the stock. The newest cards go first. -/
def spend (s : State) (first : Bool) (n : Nat) : State := s.edit first fun x => {x with stock := x.stock.drop n,used := x.used ++ (x.stock.take n).toArray}

/-- The power of a unit in the front row now. -/
def powerAt (x : Side) (k : Nat) : Nat := match x.front.getD k none with
  | none => 0
  | some b => (r.card b.card).power + b.power + (x.climax.elim 0 fun c => (r.card c).power) + (x.back.toList.map fun c => (c.map fun c => (r.card c).assist).getD 0).sum
end State

/-- Make one play: pay for the card, lay it down and follow its text. -/
def State.enact (r : Rules) (s : State) (first : Bool) (a : Play) : State := Id.run do
  let mut s := s
  let i := a.card
  let c := (s.side first).hand[i]!
  s := (s.spend first (r.card c).cost).edit first fun x => {x with hand := x.hand.eraseIdxIfInBounds i}
  let slot ← match a with
    | .front _ k =>
      s := s.edit first fun x => {x with used := x.used ++ ((x.front.getD k none).map (·.card)).toArray,front := x.front.setIfInBounds k (some {card := c})}
      pure (some k)
    | .back _ k => s := s.edit first fun x => {x with back := x.back.setIfInBounds k (some c)}; pure none
    | .event _ => s := s.edit first fun x => {x with used := x.used.push c}; pure none
  for e in (r.card c).enter do s := s.act r first slot e
  return s

/-! ## One turn. Each step gives the new state and writes its part of the record. -/

/-- The parts of a `Record` that grow during a battle. -/
structure Log where
  turns : Nat := 0
  lead : Array Int := #[]
  blows : Array Blow := #[]
  blocks : Array (Bool × Nat × Block) := #[]
  combos : Array (Bool × String) := #[]
  played : Array (Bool × Nat) := #[]
  steady : (Nat × Nat) × (Nat × Nat) := ((0,0),(0,0))
  rises : Array (Bool × Nat × Nat) := #[]
  /-- The levels of both sides at the end of the last turn. -/
  known : Nat × Nat := (0,0)

namespace State
variable (r : Rules) (p : Pilot)

/-- Put a card into the clock and draw. A random player makes a random choice of the card. -/
def swap (s : State) (first : Bool) : State :=
  let (x,s) := s.roll 100
  let v := s.viewOf first
  let (card,s) : Option Nat × State := if x < p.slip then let (i,s) := s.roll (v.hand.size+1); (if i < v.hand.size then some i else none,s) else (chooseClock r p v,s)
  match card with
  | none => s
  | some i =>
    let s := (s.edit first fun x => {x with clock := x.clock.push x.hand[i]!,hand := x.hand.eraseIdxIfInBounds i}).rise r first
    if (s.side first).dead r then s else (s.draw r first r.swap).pay r first 8

/-- The reason why no unit of the hand can enter an empty place, if the hand has units. -/
def stuck (s : State) (first : Bool) : Option Block :=
  let v := s.viewOf first
  let reasons := (v.hand.toList.filter fun c => (r.card c).kind = .unit).map (blocked r v.mine)
  if v.mine.front.any (·.isNone) && !reasons.isEmpty && !reasons.contains .none then
    some (if reasons.contains .stock then .stock else if reasons.contains .color then .color else .level)
  else none

/-- Up to twelve plays. -/
def playHand (s : State) (first : Bool) (log : Log) : State × Log := Id.run do
  let mut s := s
  let mut played := log.played
  for _ in [0:12] do
    if s.over r then break
    let v := s.viewOf first
    let l := plays r v
    let (x,s') := s.roll 100
    let (j,s') := s'.roll l.length
    s := s'
    let some a := (if x < p.slip then l[j]? else choosePlay r v) | break
    played := played.push (first,v.hand[a.card]!)
    s := s.enact r first a
  return (s,{log with played})

/-- Lay down a climax card if the player wants to. -/
def playClimax (s : State) (first : Bool) (log : Log) : State × Log :=
  let v := s.viewOf first
  match chooseClimax r p v with
  | none => (s,log)
  | some i =>
    let c := v.hand[i]!
    let s := s.edit first fun x => {x with hand := x.hand.eraseIdxIfInBounds i,climax := some c}
    ((r.card c).enter.foldl (fun s e => s.act r first none e) s,{log with played := log.played.push (first,c)})

/-- The texts of an attacker: its own one, and the combo if its climax card lies on the table. -/
def declare (s : State) (first : Bool) (k : Nat) (card : Card) (log : Log) : State × Log :=
  let s := card.strike.foldl (fun s e => s.act r first (some k) e) s
  match card.combo with
  | none => (s,log)
  | some (name,acts) =>
    if (s.side first).climax.any fun c => (r.card c).name == name then
      (acts.foldl (fun s e => s.act r first (some k) e) s,{log with combos := log.combos.push (first,card.name)})
    else (s,log)

/-- Turn up the top card and put it into the stock. Its triggers change the points of the attack. -/
def trigger (s : State) (first : Bool) (soul : Nat) : Nat × State := Id.run do
  let (c,t) := s.top r first true
  let mut s := t
  let mut soul := soul
  let some c := c | return (soul,s)
  for x in (r.card c).trigger do
    match x with
    | .soul => soul := soul+1
    | .drag => soul := soul-1
    | .draw => s := s.draw r first 1
    | .salvage => s := s.salvage r first
    | .stock => match s.top r first with
      | (some c,t) => s := t.edit first fun x => {x with stock := c :: x.stock}
      | (none,t) => s := t
  return (soul,(s.edit first fun x => {x with stock := c :: x.stock}).pay r first 8)

/-- The attack of the unit on place `k`. `total` is the number of climax cards in the whole deck of the other side. -/
def attack (total : Nat) (s : State) (first : Bool) (k : Nat) (card : Card) (log : Log) : State × Log := Id.run do
  let (s',log) := s.declare r first k card log
  let mut s := s'
  let mut log := log
  if s.over r then return (s,log)
  let some b := (s.side first).front.getD k none | return (s,log)
  let foe := (s.side !first).front.getD k none
  let points := card.soul + b.soul + ((s.side first).climax.elim 0 fun c => (r.card c).soul)
  let (mine,theirs) := (powerAt r (s.side first) k,powerAt r (s.side !first) k)
  let level := (foe.map fun b => (r.card b.card).level).getD 0
  let v := s.viewOf first
  let (x,s') := s.roll 100
  let (coin,s') := s'.roll 2
  let aside := foe.isSome && if x < p.slip then coin = 0 && level < points else chooseSide r p total v points mine theirs level
  let (n,s') := s'.trigger r first (if foe.isNone then points+1 else if aside then points-level else points)
  s := s'
  let mut soul := n
  if (s.side first).dead r then return (s,log)
  let mut sure := false
  if r.steady && 1 < soul then
    let v := s.viewOf first
    let (x,s') := s.roll 100
    let (coin,s') := s'.roll 2
    s := s'
    sure := if x < p.slip then coin = 0 else chooseSteady r p total v soul
    let count (l : Nat × Nat) := (l.1 + sure.toNat,l.2+1)
    log := {log with steady := if first then (count log.steady.1,log.steady.2) else (log.steady.1,count log.steady.2)}
    if sure then soul := half soul
  let y := s.side !first
  let state : Reveal.State := ⟨r.pile y.deck.toList,r.pile y.used.toList⟩
  let (n,s') := s.hurt r (!first) soul sure
  s := s'
  log := {log with blows := log.blows.push ⟨first,log.turns-1,y.level,soul,state,n,sure⟩}
  if !(s.side !first).dead r && foe.isSome && !aside then
    let fell (s : State) (who : Bool) := s.edit who fun x => {x with front := x.front.modify k (·.map ({· with down := true}))}
    if mine ≤ theirs then s := fell s first
    if theirs ≤ mine then s := fell s !first
  return (s,log)

/-- The units of the front row attack from the first place to the last one, with at most `count` attacks. -/
def attacks (total count : Nat) (s : State) (first : Bool) (log : Log) : State × Log := Id.run do
  let mut s := s
  let mut log := log
  let mut done := 0
  for k in [0:r.front] do
    if done = count || s.over r then break
    let some b := (s.side first).front.getD k none | continue
    done := done+1
    (s,log) := s.attack r p total first k (r.card b.card) log
  return (s,log)

/-- Units that lost a battle and the climax card leave, and the player keeps the best cards of a hand that is too large. -/
def finish (s : State) (first : Bool) (log : Log) : State × Log :=
  let s := [true,false].foldl (init := s) fun s who => s.edit who fun x => {x with
    used := x.used ++ (x.front.toList.filterMap fun b => b.bind fun b => if b.down then some b.card else none).toArray ++ x.climax.toArray
    front := x.front.map fun b => b.bind fun b => if b.down then none else some {card := b.card}
    climax := none}
  let hand := (s.side first).hand
  let s := if hand.size ≤ r.keep then s else
    let order := (List.range hand.size).mergeSort fun a b => worth r (s.side first).level hand[a]! ≤ worth r (s.side first).level hand[b]!
    let gone := order.take (hand.size - r.keep)
    s.edit first fun x => {x with used := x.used ++ (gone.map (hand[·]!)).toArray,hand := (((List.range hand.size).filter (!gone.contains ·)).map (hand[·]!)).toArray}
  let risen (who : Bool) (x : Side) (before : Nat) := ((List.range (x.level-before)).map fun i => (who,before+1+i,log.turns-1)).toArray
  (s,{log with
    lead := log.lead.push ((s.two.damage r : Int) - s.one.damage r)
    rises := log.rises ++ risen true s.one log.known.1 ++ risen false s.two log.known.2
    known := (s.one.level,s.two.level)})

/-- One whole turn. `total` is the number of climax cards in the deck of the other side. The turn stops when the battle is over. -/
def turn (total : Nat) (s : State) (first : Bool) (log : Log) : State × Log :=
  let log := {log with turns := log.turns+1}
  let s := ((s.draw r first 1).pay r first 8).swap r p first
  if (s.side first).dead r then (s,log) else
  let log := match s.stuck r first with | some why => {log with blocks := log.blocks.push (first,(s.side first).level,why)} | none => log
  let (s,log) := s.playHand r p first log
  if s.over r then (s,log) else
  let (s,log) := s.playClimax r p first log
  let (s,log) := s.attacks r p total (if log.turns = 1 then r.opening else r.front) first log
  s.finish r first log
end State

/-! ## The battle -/

/-- Shuffle a deck and set up the empty places of a side. -/
def Side.start (r : Rules) (l : Deck) (d : Lab.Dice) : Side × Lab.Dice :=
  let (deck,d) := d.shuffle l.list.toArray
  ({deck,dealt := (deck.countP r.isClimax,deck.size),front := .replicate r.front none,back := .replicate r.back none},d)

/-- Play one battle. The first player has one attack in the first turn. -/
def play (r : Rules) (one two : Deck) (pilots : Pilot × Pilot) (seed : Lab.Dice) : Record := Id.run do
  let totals := (one.list.countP r.isClimax,two.list.countP r.isClimax)
  let (x,d) := Side.start r one seed
  let (y,d) := Side.start r two d
  let mut s : State := {one := x,two := y,dice := d}
  let mut log : Log := {}
  s := (s.draw r true r.hand).draw r false r.hand
  let hands := (s.one.hand.toList,s.two.hand.toList)
  -- Exchange climax cards and cards that need a high level.
  for first in [true,false] do
    let bad (c : Nat) := r.isClimax c || 2 ≤ (r.card c).level
    let n := (s.side first).hand.countP bad
    s := (s.edit first fun x => {x with used := x.used ++ x.hand.filter bad,hand := x.hand.filter (!bad ·)}).draw r first n
  for t in [0:r.turns] do
    if s.over r then break
    let first := t%2 == 0
    (s,log) := if first then s.turn r pilots.1 totals.2 true log else s.turn r pilots.2 totals.1 false log
  let won := if s.one.dead r then (if s.two.dead r then none else some false) else if s.two.dead r then some true else none
  return {
    won,turns := log.turns,course := ⟨log.lead.toList,won⟩,blows := log.blows.toList,blocks := log.blocks.toList,combos := log.combos.toList,played := log.played.toList
    steady := log.steady,rises := log.rises.toList,renewed := (s.one.renewed,s.two.renewed),shares := s.one.shares ++ s.two.shares,damage := (s.one.damage r,s.two.damage r),hands}

end Gamelib.ClockDuel
