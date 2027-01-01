import Gamelib.Simulation.CardFight
import Gamelib.Space.Climb

/-! Play a whole run of a deck-building game: a route over a branching map, card fights, rewards, shops, rests and events. All content comes from
the tables of the design. -/

namespace Gamelib

inductive DeckRun.Room where
  | fight | elite | rest | shop | event | chest | boss
  deriving Repr, DecidableEq, Inhabited

/-- One answer to an event. Each number is a change. The player cannot take an answer that costs more gold than the player owns. -/
structure DeckRun.Deal where
  text : String
  gold : Int := 0
  health : Int := 0
  /-- Change of the greatest health. -/
  most : Int := 0
  cards : List Nat := []
  relics : Nat := 0
  /-- Cards that leave the deck and cards that improve. -/
  remove : Nat := 0
  improve : Nat := 0
  deriving Repr, DecidableEq, Inhabited

structure DeckRun.Event where
  name : String
  deals : List DeckRun.Deal
  deriving Repr, DecidableEq, Inhabited

/-- The tables of a run. A list such as `fights` starts a new group of enemies at each given floor. Each group holds the possible sets of enemies.
Relics can appear once in a run. -/
structure DeckRun where
  rules : CardFight.Rules
  map : Climb.Spec DeckRun.Room
  deck : List Nat
  health : Nat
  gold : Nat := 0
  fights : List (Nat × List (List Nat))
  elites : List (Nat × List (List Nat))
  bosses : List (List Nat)
  events : List DeckRun.Event := []
  /-- The weight of each card rank in an offer. A card with a rank past the end of the list is never offered. -/
  ranks : List Nat := [1]
  offers : Nat := 3
  fightGold : Nat × Nat := (10,20)
  eliteGold : Nat × Nat := (25,35)
  /-- Percent of the greatest health that a rest returns. -/
  rest : Nat := 30
  /-- The price of a card for each rank. -/
  prices : List Nat := [50]
  shopCards : Nat := 5
  relicPrice : Nat := 150
  shopRelics : Nat := 2
  /-- The price to remove a card and its growth for each use. -/
  removePrice : Nat := 75
  removeGrowth : Nat := 25
  deriving Repr, DecidableEq, Inhabited

namespace DeckRun
open Lab (Dice)

structure State where
  health : Nat
  most : Nat
  gold : Nat
  deck : List Nat
  relics : List Nat := []
  removed : Nat := 0
  /-- Gold that the player spent. -/
  spent : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- One visited room. `turns` and `busiest` are zero without a fight. `busiest` is the most plays of one turn. -/
structure Visit where
  floor : Nat
  room : Room
  before : Nat
  after : Nat
  turns : Nat := 0
  busiest : Nat := 0
  /-- Gold after the room. -/
  gold : Nat := 0
  /-- Gold that the player spent in the room. -/
  spent : Nat := 0
  /-- The set of enemies. -/
  foes : List Nat := []
  deriving Repr, DecidableEq, Inhabited

structure Result where
  visits : List Visit := []
  won : Bool := false
  /-- A fight reached the limit of turns. The run counts as lost. -/
  stalled : Bool := false
  state : State
  deriving Repr, DecidableEq, Inhabited

/-- The floor on which the run was lost. -/
def Result.fell (r : Result) : Option Nat := if r.won then none else (r.visits.getLast?).map (·.floor)

/-- A player for a whole run. Ratings are in points, and a missing card or relic has the rating zero. The rating of an improved card minus the rating of the card itself is the worth of the
improvement in a deck as large as the first one. Without a rating for the improved card, the player sees no gain. -/
structure Player where
  fight : CardFight.Pilot := {}
  /-- What each room is worth on the way. -/
  taste : List (Room × Int) := []
  /-- The worth of the rooms while the health is below `fear` percent. -/
  careful : List (Room × Int) := []
  fear : Nat := 0
  cards : List (Nat × Int) := []
  relics : List (Nat × Int) := []
  /-- Points that each copy in the deck takes from the rating of a card. -/
  copy : Int := 15
  /-- The least rating that a card needs, and the additional need for each card above the start. -/
  least : Int := 20
  bulk : Int := 1
  /-- The player rests below this percent of health and improves a card above it. -/
  restAt : Nat := 60
  /-- The turns that the player expects in a fight, above zero. They matter only for the improvement of cards with `once`: see `drawn`. -/
  turns : Nat := 5
  /-- Points for one health in an event. -/
  life : Int := 4
  /-- All choices outside fights by chance. -/
  blind : Bool := false
  deriving Repr, DecidableEq, Inhabited

variable (t : DeckRun)

def Player.rate (p : Player) (deck : List Nat) (card : Nat) : Int := (p.cards.lookup card).getD 0 - p.copy*deck.count card
/-- The rating that a new card needs. -/
def Player.need (p : Player) (deck : List Nat) : Int := p.least + p.bulk*((deck.length : Int) - t.deck.length)

/-- The group for a floor: the last one that starts at or below it. -/
def group (l : List (Nat × List (List Nat))) (floor : Nat) : List (List Nat) := ((l.filter (·.1 ≤ floor)).getLast?).elim [] (·.2)

private def one {A : Type} (l : List A) (d : Dice) : Option A × Dice := let (k,d) := d.roll l.length; (l[k]?,d)

/-- Draw different cards by rank. The list is shorter if not enough cards exist. -/
def offer (count : Nat) (dice : Dice) : List Nat × Dice := Id.run do
  let mut out := []
  let mut d := dice
  let all := t.rules.cards.toList.zipIdx
  let ranks := t.ranks.zipIdx
  for _ in [0:count] do
    let rows := ranks.filterMap fun (w,rank) =>
      let l := all.filterMap fun (c,i) => if c.rank = rank && !out.contains i then some i else none
      if l.isEmpty || w = 0 then none else some (l,w)
    let (n,d') := d.roll (rows.map (·.2)).sum
    let mut n := n
    let mut found : List Nat := []
    for (l,w) in rows do
      if found.isEmpty then
        if n < w then found := l else n := n-w
    let (c,d') := one found d'
    d := d'
    out := out ++ c.toList
  return (out,d)

/-- Relics that the player does not own, in a random order. -/
def newRelics (s : State) (count : Nat) (dice : Dice) : List Nat × Dice := Id.run do
  let mut left := (List.range t.rules.relics.size).filter (!s.relics.contains ·)
  let mut out := []
  let mut d := dice
  for _ in [0:count] do
    let (x,d') := one left d
    d := d'
    if let some x := x then
      out := out ++ [x]
      left := left.erase x
  return (out,d)

private def top {A : Type} (l : List A) (f : A → Int) : Option A := l.maxOn? f

/-- Take the best offered card, or none. -/
def pickCard (p : Player) (s : State) (cards : List Nat) (dice : Dice) : State × Dice :=
  let (k,d) := dice.roll (cards.length+1)
  let choice := if p.blind then cards[k]? else (top cards (p.rate s.deck)).filter fun c => p.need t s.deck ≤ p.rate s.deck c
  ({s with deck := choice.toList ++ s.deck},d)

/-- Remove the card with the lowest rating. The last card stays. -/
def removeCard (p : Player) (s : State) (dice : Dice) : State × Dice :=
  let (k,d) := dice.roll s.deck.length
  let bad := if p.blind then s.deck[k]? else top s.deck fun c => -(p.cards.lookup c).getD 0
  (if s.deck.length < 2 then s else {s with deck := bad.elim s.deck s.deck.erase},d)

/-- How often one card of a deck with `size` cards comes into the hand in a fight. A card with `once` counts at most once. Extra draws and cards that stay in the hand do not count. -/
def drawn (p : Player) (once : Bool) (size : Nat) : Rat :=
  let n : Rat := (p.turns*t.rules.hand : Nat)/(max 1 size : Nat)
  if once then min 1 n else n

/-- The points that a player gains if one copy of `card` becomes `up`: the difference of the ratings, times the draws in this deck for each draw in the first deck.
A player without a rating for `up` sees no gain. -/
def gain (p : Player) (deck : List Nat) (card up : Nat) : Int :=
  let once := (t.rules.cards[card]?).any (·.once)
  let first := t.drawn p once t.deck.length
  let more := (p.cards.lookup up).elim 0 (· - (p.cards.lookup card).getD 0)
  if first ≤ 0 then 0 else ((more : Rat)*t.drawn p once deck.length/first).floor

/-- The cards of a deck that can improve, with their improved versions. -/
def upgrades (deck : List Nat) : List (Nat × Nat) := deck.filterMap fun c => ((t.rules.cards[c]?).bind (·.up)).map (c,·)
private def upgrade (deck : List Nat) (x : Nat × Nat) : List Nat := x.2 :: deck.erase x.1
/-- The improvement with the greatest gain. -/
def bestUpgrade (p : Player) (deck : List Nat) : Option (Nat × Nat) := top (t.upgrades deck) fun (c,up) => t.gain p deck c up

/-- Improve the card with the greatest gain. -/
def improveCard (p : Player) (s : State) (dice : Dice) : State × Dice :=
  let can := t.upgrades s.deck
  let (k,d) := dice.roll can.length
  ({s with deck := (if p.blind then can[k]? else t.bestUpgrade p s.deck).elim s.deck (upgrade s.deck)},d)

/-- The points of the best `count` improvements, one after the other. A deck without such a card gains nothing. -/
def gains (p : Player) (deck : List Nat) : Nat → Int
  | 0 => 0
  | n+1 => match t.bestUpgrade p deck with
    | some x => t.gain p deck x.1 x.2 + gains p (upgrade deck x) n
    | none => 0

private def pay (s : State) (n : Nat) : State := {s with gold := s.gold-n,spent := s.spent+n}

/-- Visit a shop. The player buys relics first, then removes one card with a rating of zero or less and then buys cards. Nobody pays for the last card, because it stays. -/
def shop (p : Player) (s : State) (dice : Dice) : State × Dice := Id.run do
  let (relics,d) := t.newRelics s t.shopRelics dice
  let (cards,d) := t.offer t.shopCards d
  let mut s := s
  let mut d := d
  let mut skip := false
  for x in relics.mergeSort fun a b => (p.relics.lookup b).getD 0 ≤ (p.relics.lookup a).getD 0 do
    if p.blind then
      let (b,d') := d.chance 50
      skip := b
      d := d'
    if t.relicPrice ≤ s.gold && !skip then s := {pay s t.relicPrice with relics := x :: s.relics}
  let price := t.removePrice + t.removeGrowth*s.removed
  if price ≤ s.gold && 1 < s.deck.length && (p.blind || s.deck.any fun c => (p.cards.lookup c).getD 0 ≤ 0) then
    let (s',d') := removeCard p s d
    s := {pay s' price with removed := s.removed+1}
    d := d'
  for c in cards.mergeSort fun a b => p.rate s.deck b ≤ p.rate s.deck a do
    if p.blind then
      let (b,d') := d.chance 50
      skip := b
      d := d'
    let price := t.prices.getD ((t.rules.cards[c]?).elim 0 (·.rank)) 0
    if price ≤ s.gold && (if p.blind then !skip else p.need t s.deck ≤ p.rate s.deck c) then s := {pay s price with deck := c :: s.deck}
  return (s,d)

private def shift (n : Nat) (by_ : Int) : Nat := ((n : Int) + by_).toNat

/-- Apply an answer of an event. -/
def Deal.apply (p : Player) (s : State) (deal : Deal) (dice : Dice) : State × Dice := Id.run do
  let most := max 1 (shift s.most deal.most)
  let spent := s.spent + (-deal.gold).toNat
  let mut s := {s with spent,most,gold := shift s.gold deal.gold,health := min most (shift s.health deal.health),deck := deal.cards ++ s.deck}
  let mut d := dice
  for _ in [0:deal.remove] do (s,d) := removeCard p s d
  for _ in [0:deal.improve] do (s,d) := improveCard t p s d
  let (relics,d') := t.newRelics s deal.relics d
  return ({s with relics := relics ++ s.relics},d')

/-- The points of an answer for a player. Improvements count with `gains` for the deck with the new cards of the answer.
Health above the greatest health does not count. An answer that leaves less than a quarter of the health is the last choice. -/
def Deal.score (p : Player) (s : State) (deal : Deal) : Int :=
  let healed := min ((s.most : Int) + deal.most - s.health) deal.health
  deal.gold + p.life*(healed + deal.most) + 120*(deal.relics : Int) + 60*(deal.remove : Int) + t.gains p (deal.cards ++ s.deck) deal.improve +
    (deal.cards.map fun c => (p.cards.lookup c).getD 0).sum - (if 4*((s.health : Int) + deal.health) < s.most then 1000 else 0)

def event (p : Player) (s : State) (dice : Dice) : State × Dice :=
  let (e,d) := one t.events dice
  let deals := (e.elim [] (·.deals)).filter fun deal => 0 ≤ (s.gold : Int) + deal.gold
  let (k,d) := d.roll deals.length
  match if p.blind then deals[k]? else top deals (·.score t p s) with
  | some deal => deal.apply t p s d
  | none => (s,d)

/-- The rewards after a won fight or elite: gold, a relic after an elite and a card. -/
def reward (p : Player) (s : State) (elite : Bool) (dice : Dice) : State × Dice :=
  let (low,high) := if elite then t.eliteGold else t.fightGold
  let (n,d) := dice.roll (high+1-low)
  let relics := s.relics.filterMap (t.rules.relics[·]?)
  let s := {s with gold := s.gold + (low+n)*(100 + (relics.map (·.gold)).sum)/100,health := min s.most (s.health + (relics.map (·.mend)).sum)}
  let (new,d) := t.newRelics s (if elite then 1 else 0) d
  let s := {s with relics := new ++ s.relics}
  let (cards,d) := t.offer t.offers d
  pickCard t p s cards d

/-- Play a run over a map. `gift` changes the state before each floor, such as a card to test. A route that ends below the last floor is lost. -/
def play (p : Player) (map : Climb Room) (dice : Dice) (gift : Nat → State → State := fun _ s => s) : Result := Id.run do
  let mut s : State := {health := t.health,most := t.health,gold := t.gold,deck := t.deck}
  let mut d := dice
  let mut rest := map.floors
  let mut open_ := List.range ((map.floors.head?).elim 0 (·.size))
  let mut out := #[]
  let mut stalled := false
  let mut floor := 0
  for f in map.floors do
    s := gift floor s
    let taste := if 100*s.health < p.fear*s.most then p.careful else p.taste
    let (k,d') := d.roll open_.length
    d := d'
    let choice := if p.blind then open_[k]? else Climb.lead (fun r => (taste.lookup r).getD 0) rest open_
    let some node := choice.bind (f[·]?) | return {visits := out.toList,state := s}
    let before := s.health
    let paid := s.spent
    let mut visit : Visit := {floor,room := node.room,before,after := before}
    match node.room with
    | .rest =>
      let hurt := 100*s.health < p.restAt*s.most
      let (coin,d') := d.chance 50
      d := d'
      if if p.blind then coin else hurt then s := {s with health := min s.most (s.health + s.most*t.rest/100)}
      else (s,d) := improveCard t p s d
    | .shop => (s,d) := t.shop p s d
    | .event =>
      (s,d) := t.event p s d
    | .chest =>
      let (new,d') := t.newRelics s 1 d
      s := {s with relics := new ++ s.relics}
      d := d'
    | room =>
      let sets := match room with | .boss => t.bosses | .elite => group t.elites floor | _ => group t.fights floor
      let (foes,d') := one sets d
      let foes := foes.getD []
      let (start,d') := CardFight.start t.rules s.deck s.relics foes s.most s.health d'
      let (g,d') := start.finish t.rules p.fight d'
      d := d'
      visit := {visit with turns := g.turn,busiest := g.busiest,foes}
      stalled := !g.over
      s := {s with health := if g.cleared then g.health else 0}
      if s.health != 0 && room != .boss then (s,d) := t.reward p s (room == .elite) d
    out := out.push {visit with after := s.health,gold := s.gold,spent := s.spent-paid}
    if s.health = 0 then return {visits := out.toList,stalled,state := s}
    open_ := node.next
    rest := rest.drop 1
    floor := floor+1
  return {visits := out.toList,won := !out.isEmpty,state := s}

/-- Draw a map that passes `ok` and play it. A missing map is a lost run without a visit. -/
def run (p : Player) (ok : Climb Room → Bool) (dice : Dice) (gift : Nat → State → State := fun _ s => s) : Result :=
  match t.map.drawWith ok 100 dice with
  | (some map,d) => t.play p map d gift
  | (none,_) => {state := {health := 0,most := t.health,gold := 0,deck := t.deck}}

/-- Faults of the tables, on top of `CardFight.Rules.issues`: a floor without enemies, an event without a free answer, a wrong price or an unknown card. -/
def issues : List String := Id.run do
  let mut out := t.rules.issues.toArray
  let cards := t.rules.cards.size
  if t.health = 0 then out := out.push "the player starts without health"
  if t.deck.isEmpty then out := out.push "the deck is empty"
  if t.deck.any (cards ≤ ·) then out := out.push "the deck names an unknown card"
  for (name,l) in [("fight",t.fights.map (·.2)),("elite",t.elites.map (·.2)),("boss",[t.bosses])] do
    if l.isEmpty || l.any fun g => g.isEmpty || g.any (·.isEmpty) then out := out.push s!"a {name} has no enemy"
    if l.any (·.any (·.any (t.rules.kinds.size ≤ ·))) then out := out.push s!"a {name} names an unknown enemy"
  for (name,l) in [("fight",t.fights),("elite",t.elites)] do
    if (l.map (·.1)).mergeSort != l.map (·.1) then out := out.push s!"the groups of the {name} are not in the order of the floors"
  for k in [0:t.rules.kinds.size] do
    unless ((t.fights ++ t.elites).flatMap (·.2) ++ t.bosses).any (·.contains k) do
      out := out.push s!"no fight uses enemy '{((t.rules.kinds[k]?).getD default).name}'"
  for e in t.events do
    unless e.deals.any (0 ≤ ·.gold) do out := out.push s!"event '{e.name}' has no free answer"
    if e.deals.any (·.cards.any (cards ≤ ·)) then out := out.push s!"event '{e.name}' names an unknown card"
  if t.prices.length < t.ranks.length then out := out.push "a card rank has no price"
  let needs := (t.map.rooms.map (·.1) ++ t.map.fixed.map (·.2) ++ [t.map.base,t.map.top]).eraseDups
  if needs.contains .event && t.events.isEmpty then out := out.push "the map has events, but no event exists"
  return out.toList

end DeckRun
end Gamelib
