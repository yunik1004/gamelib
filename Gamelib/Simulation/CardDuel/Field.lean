import Gamelib.Simulation.CardDuel.Pilot
import Gamelib.Verification.Balance.Match
import Gamelib.Verification.Balance.Sample
import Gamelib.Verification.Balance.Stages

/-! Many duels between decks: win rates, the advantage of the first player, length, comebacks, duels without a decision, the worth of single cards and a search for better decks. The computer
players follow simple rules, so compare versions of a design with these numbers. They do not predict a field of real players. -/

namespace Gamelib.CardDuel
open Lab (Dice rate)

/-- One duel in short, from the view of the first entry. -/
structure Report where
  /-- The first entry won. Without a winner the answer is `none`. -/
  won : Option Bool
  /-- The first entry had the first turn. -/
  began : Bool
  /-- The turns in their order. In the record, the side `false` began. -/
  log : List Turn
  endless : Bool := false
  /-- Cards of the first entry and of the second one that left the deck during the duel. -/
  drawn : List Nat := []
  against : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- `mine` and `theirs` are the deck lists of both entries. -/
def report (d : CardDuel) (began : Bool) (mine theirs : List Nat := []) : Report :=
  let left (list : List Nat) (s : Side) := (d.seat s).deck.foldl (·.erase ·) list
  {drawn := left mine (if began then 0 else 1),against := left theirs (if began then 1 else 0),won := match d.result with | some (.won s) => some ((s = 0) = began) | _ => none,began,log := d.log.reverse,endless := d.endless}

/-- Play `runs` duels. Each seed serves for two duels, and each entry begins once. -/
def versus (r : Rules) (x y : Entry) (runs : Nat) (first : Nat := 0) : List Report :=
  Lab.sweepWith runs (fun _ => anew (r,x,y)) fun (r,x,y) k =>
    let dice := Dice.ofSeed (first+k/2)
    if k % 2 = 0 then report (play r x y dice) true x.deck.cards y.deck.cards else report (play r y x dice) false x.deck.cards y.deck.cards

/-- `Lab.rate`, `Lab.openers`, `Lab.Pairs` and `Lab.courses` read these reports. The lead in the course belongs to the first entry. -/
instance : Lab.Match Report := {won := (·.won),began := (·.began),course := fun x => ⟨x.log.map fun t => if x.began then t.lead else -t.lead,x.won⟩}

/-- All duels between the entries. Each pair is played once, with seeds of its own. -/
abbrev Table := Lab.Pairs Report
def table (r : Rules) (l : List Entry) (runs : Nat) (first : Nat := 0) : Table :=
  let a := l.toArray
  .of a.size runs (fun i j start => versus r (a.getD i default) (a.getD j default) runs start) first

/-! ## Tables of any size -/

/-- One duel of any number of players in short. Seats are in the order of turns, and seat 0 begins. -/
structure Seating where
  /-- The number of the entry in each seat. -/
  who : List Nat
  /-- The seats that won. A team wins with all its seats, also with those that are out. -/
  won : List Nat
  turns : Nat
  /-- Each seat that left the table before the end, with the turn. -/
  outs : List (Nat × Nat)
  endless : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Play `runs` duels in which all entries sit at one table. The entries move on by one seat from duel to duel, so each one sits in each seat equally often if `runs` is a multiple of their number. `r.players`
must be the number of entries. -/
def seatings (r : Rules) (l : List Entry) (runs : Nat) (first : Nat := 0) : List Seating :=
  Lab.sweepWith runs (fun _ => anew (r,l)) fun (r,l) k =>
    let n := l.length
    let who := (List.range n).map fun s => (s+k) % n
    let seats := who.map (l.getD · default)
    let dice := Dice.ofSeed (first+k/n)
    let (d,moves) := playTableMoves r seats dice
    let out (d : CardDuel) (s : Nat) : Bool := (d.seat ⟨s⟩).out
    let (e,outs) := moves.foldl (init := (startTable r (seats.map fun x => (x.deck,x.style.keeps r)) dice,([] : List (Nat × Nat)))) fun (e,outs) m =>
      let next := e.step r m
      if e.sides.length = next.sides.length then (next,outs) else (next,outs ++ ((List.range n).filter fun s => out next s && !out e s).map (·,e.turn))
    {who,won := match d.result with | some (.won t) => (List.range n).filter fun s => d.allied t ⟨s⟩ | _ => [],turns := e.turn,outs := if d.over then outs.filter (·.2 < e.turn) else outs,endless := d.endless}

/-- The part of the duels that an entry won. With equal players of no team, one divided by the number of players is even. -/
def entryRate (l : List Seating) (i : Nat) : Rat := (l.countP fun x => x.won.any fun s => x.who.getD s 0 = i : Nat)/(max 1 l.length : Nat)
/-- The part of the duels that a seat won. It shows what the order of turns is worth. -/
def seatRate (l : List Seating) (s : Nat) : Rat := (l.countP (·.won.contains s) : Nat)/(max 1 l.length : Nat)
/-- The turns that the first player who left had to watch. -/
def Seating.wait (x : Seating) : Nat := (x.outs.head?).elim 0 fun o => x.turns-o.2

/-! ## The course of a duel -/

def Report.turns (x : Report) : Nat := x.log.length
def Report.moves (x : Report) : Nat := (x.log.map fun t => t.moves + t.answers).sum
/-- The most moves in one turn. The other player waits for them. -/
def Report.longest (x : Report) : Nat := (x.log.map (·.moves)).foldl max 0
/-- Seconds with a time for each move and for each turn. Both numbers are assumptions until a person plays. -/
def Report.seconds (x : Report) (move turn : Nat) : Nat := x.moves*move + x.turns*turn

/-- The duel ends in or before this turn. Turn 1 belongs to the player who begins, so a duel with `by 1` ends before the other player acts. -/
def Report.by (x : Report) (turn : Nat) : Bool := x.won.isSome && x.turns ≤ turn
/-- The winner in the numbering of the record. -/
def Report.side? (x : Report) : Option Side := x.won.map fun w => if w = x.began then 0 else 1
/-- The winner had less than the other player at the end of a turn in the second half, by at least `margin` points. -/
def Report.comeback (x : Report) (margin : Int) : Bool :=
  x.side?.any fun s => (x.log.drop (x.log.length/2)).dropLast.any fun t => if s = 1 then margin ≤ t.lead else t.lead ≤ -margin
/-- The same player has the lead at the end of each turn from `turn` on, and wins. -/
def Report.settled (x : Report) (turn : Nat) : Bool :=
  x.side?.any fun s => (x.log.drop (turn-1)).all fun t => if s = 1 then t.lead < 0 else 0 < t.lead
/-- The loser made fewer than `moves` moves in the first `turns` turns of its own. Such a duel was no game. -/
def Report.nongame (x : Report) (turns moves : Nat) : Bool :=
  x.side?.any fun s => ((((x.log.filter (·.side != s)).take turns).map fun t => t.moves).sum) < moves
/-- The loser had a chance to answer in the last turn, or in any turn of the winner. -/
def Report.heard (x : Report) (anyTurn : Bool := false) : Bool :=
  x.side?.any fun s => let l := x.log.filter (·.side == s); if anyTurn then l.any (0 < ·.chances) else (l.getLast?).any (0 < ·.chances)

/-! ## Cards -/

/-- Replace all copies of a card in the deck. -/
def Entry.swap (e : Entry) (card by_ : Nat) : Entry := {e with deck := {e.deck with cards := e.deck.cards.map fun c => if c = card then by_ else c}}

/-- The mean win rate of one entry against a field of others. All calls with the same `first` use the same seeds, and `table` with this `first` uses some of them too. Choose another `first` to test a
result of `table`. -/
def against (r : Rules) (e : Entry) (field : List Entry) (runs : Nat) (first : Nat := 0) : Rat :=
  Lab.fieldRate (fun _ j => j) (Lab.sweep field.length (fun i => (rate (versus r e (field.getD i default) runs (first+100000*i)),1)) field.length) (0 : Rat)

/-- The mean win rate of one entry against a field lies in the target. The duels stop as soon as the answer is clear, see `Lab.Band.holds`. `most` is the limit for each other entry. -/
def inBand (b : Lab.Band) (r : Rules) (e : Entry) (field : List Entry) (most : Nat) (first : Nat := 0) : Bool :=
  b.holds most fun start count => let n := count*field.length; (against r e field count (first+start/2)*n,n)

/-- One duel of an entry against a field, for a long trial such as `Lab.StoredTrials`. The seed gives the dice, the opponent and the player who begins. A duel without a winner counts for the player
who began it. Each entry begins every second duel, so such duels count one half on average. -/
def wonAt (r : Rules) (e : Entry) (field : List Entry) (seed : Nat) : Bool :=
  let first := seed%2 = 0
  let f := field.getD (seed/2%(max 1 field.length)) default
  let d := if first then play r e f (Dice.ofSeed seed) else play r f e (Dice.ofSeed seed)
  match d.result with | some (.won s) => (s = 0) = first | _ => first

/-- The same cards in another order of the list: 0 as it stands, 1 from the end to the start, and each other number an order by chance. -/
def Deck.reorder (x : Deck) (k : Nat) : Deck := if k = 0 then x else if k = 1 then {x with cards := x.cards.reverse,vault := x.vault.reverse} else
  let mix (l : List Nat) := (deal l.length l (Dice.ofSeed (1000+k))).1
  {x with cards := mix x.cards,vault := mix x.vault}

/-- Won duels and all duels of a deck in several orders of its list, each order with `runs` duels against each deck of the field on seeds of its own. A duel without a winner counts one half. `duel` plays
one duel, and the first entry begins. Give another player to test this player. -/
def orderRates (r : Rules) (e : Entry) (field : List Entry) (orders : List Nat) (runs : Nat) (first : Nat := 0) (duel : Rules → Entry → Entry → Dice → CardDuel := play) : List (Nat × Rat × Nat) :=
  orders.map fun k =>
    let x : Entry := {e with deck := e.deck.reorder k}
    let foes := field.toArray
    let n := runs*field.length
    let points := Lab.sweep n fun i =>
      let y := foes.getD (i%field.length) default
      let dice := Dice.ofSeed (first+10000000*k+i/2/field.length*field.length+i%field.length)
      let swap := i/field.length%2 = 1
      match (if swap then duel r y x dice else duel r x y dice).result with | some (.won s) => if (s = 0) != swap then 2 else 0 | _ => 1
    (k,(points.sum : Nat)/2,n)

/-- The orders whose rate lies more than `z` standard deviations away from the rate of all other orders together, with both rates. A list has no order for people. So each row is a fault: something in the
rules or in the player reads the order. An empty answer says only that no difference is clear with so many duels. -/
def orderFaults (rows : List (Nat × Rat × Nat)) (z : Rat := 7/2) : List (Nat × Rat × Rat) :=
  let won := (rows.map (·.2.1)).sum
  let all := (rows.map (·.2.2)).sum
  let p := (won+1)/(all+2 : Nat)
  rows.filterMap fun (k,w,n) =>
    if n = 0 || n = all then none else
    let a := w/n
    let b := (won-w)/(all-n : Nat)
    if z^2*p*(1-p)*(1/(n : Rat)+1/(all-n : Nat)) < (a-b)^2 then some (k,a,b) else none

/-- `against` for several entries at the same time, with the entries. -/
def trials (r : Rules) (l : List Entry) (field : List Entry) (runs : Nat) (first : Nat := 0) : List (Entry × Rat) :=
  Lab.sweep l.length fun i => let e := l.getD i default; (e,against r e field runs first)

/-- What each card adds to its deck: the win rate of the deck minus the rate of a deck with a plain card in its place. -/
def cardWorth (r : Rules) (e : Entry) (field : List Entry) (plain : Nat → Nat) (runs : Nat) (first : Nat := 0) : List (Nat × Rat) :=
  let base := against r e field runs first
  (e.deck.cards.eraseDups).map fun c => (c,base - against r (e.swap c (plain c)) field runs first)

/-- The duels of one entry of a table, each from the view of this entry. -/
def _root_.Gamelib.Lab.Pairs.of_ (t : Table) (i : Nat) : List Report :=
  t.rows.flatMap fun ((a,b),l) => if a = i then l else if b = i then l.map fun x => {x with won := x.won.map (!·),began := !x.began,drawn := x.against,against := x.drawn} else []

/-- The win rate in duels in which a card left the deck, minus the mean of this number over all cards of the list. It needs no extra duels. Long duels show more cards, so do not read the rate itself.
A card that a losing player waits for looks better than it is. Confirm a surprise with `cardWorth`. -/
def drawnWorth (l : List Report) (cards : List Nat) : List (Nat × Rat) :=
  let rows := cards.eraseDups.map fun c => (c,rate (l.filter (·.drawn.contains c)))
  let mean := Lab.mean (rows.map (·.2))
  rows.map fun (c,x) => (c,x-mean)

/-- Points of a card in a rough price list of the designer, to compare it with the cost. -/
structure Prices where
  attack : Rat := 1
  health : Rat := 1
  trait : String → Rat := fun _ => 1
  effect : Effect → Aim → Rat
  /-- An ability that can work more than once counts this many times. -/
  again : Rat := 2

def Card.points (c : Card) (p : Prices) (traits : List String) : Rat :=
  (if c.kind == .unit then p.attack*c.attack + p.health*c.health else 0) + (traits.map p.trait).sum +
  (c.abilities.map fun a => (a.does.map fun e => p.effect e a.aim).sum * match a.moment with | .play | .enter | .leave => 1 | _ => if a.once then 1 else p.again).sum

/-- Hands of up to `size` cards with which a player wins in one turn, from the full life of the other player and an empty field, with this mana. Only the smallest hands are listed. The search keeps
`beam` plans, so it can miss a hand. `cards` lists the candidates, each as often as a deck can hold it. -/
def knockouts (r : Rules) (cards vault : List Nat) (size mana : Nat) (y : Style := {beam := 30,depth := 16}) : List (List Nat) := Id.run do
  let mut found : List (List Nat) := []
  let holds (hand part : List Nat) : Bool := part.all fun c => part.count c ≤ hand.count c
  for k in [1:size+1] do
    let hands := ((Lab.groups cards.mergeSort k).filter (·.length = k) ++ if k = 1 then cards.map ([·]) else []).eraseDups.filter fun h => !found.any (holds h)
    let wins := Lab.sweepWith hands.length (fun _ => anew (r,hands,vault,y)) fun (r,hands,vault,y) i =>
      let hand := hands.getD i []
      let d : CardDuel := {turn := 3,a := {life := r.life,hand,vault,mana,most := mana,summons := r.summons,deck := List.replicate 10 0},b := {life := r.life,deck := List.replicate 10 0}}
      if (plans r y d).any fun (n,_) => n = 1000000 then some hand else none
    found := found ++ wins.filterMap id
  return found

/-- Faults of a deck list: a wrong number of cards, an unknown card, a card that cannot be in a deck and too many copies. `limits` changes the number of copies for some cards. -/
def Deck.issues (x : Deck) (r : Rules) (size : Nat) (limits : List (Nat × Nat) := []) : List String :=
  let name (c : Nat) := (r.cards[c]?).elim "unknown card" (·.name)
  (if x.cards.length = size then [] else [s!"'{x.name}' has {x.cards.length} cards in place of {size}"]) ++
  (x.cards ++ x.vault).eraseDups.filterMap fun c =>
    let most := (limits.lookup c).getD ((r.cards[c]?).elim 0 (·.copies))
    let place := (r.cards[c]?).any fun k => k.vault == x.vault.contains c && !(k.vault && x.cards.contains c)
    if !place then some s!"'{name c}' is in a wrong place of '{x.name}'"
    else if most < (x.cards ++ x.vault).count c then some s!"'{x.name}' has too many copies of '{name c}'" else none

/-- Clans of the cards in a deck and beside it. The clan 0 is common and not in the list. -/
def Deck.clans (x : Deck) (r : Rules) : List Nat :=
  ((x.cards ++ x.vault).filterMap fun c => (r.cards[c]?).bind fun x => if x.clan = 0 then none else some x.clan).eraseDups

/-- The list has no issue, at most one clan and at most `vault` cards beside the deck. -/
def Deck.legal (x : Deck) (r : Rules) (size : Nat) (vault : Nat := 0) : Bool := x.issues r size == [] && (x.clans r).length ≤ 1 && x.vault.length ≤ vault

/-- Change up to `swaps` cards by chance. The new cards come from `pool` and keep the limit of copies. -/
def mutate (r : Rules) (pool : Array Nat) (limits : List (Nat × Nat)) (swaps : Nat) (cards : List Nat) (dice : Dice) : List Nat × Dice := Id.run do
  let mut cards := cards
  let mut dice := dice
  let (n,d) := dice.roll swaps
  dice := d
  for _ in [0:n+1] do
    let (i,d) := dice.roll cards.length
    let (j,d) := d.roll pool.size
    dice := d
    let c := pool.getD j 0
    let most := (limits.lookup c).getD ((r.cards[c]?).elim 0 (·.copies))
    if cards.count c < most then cards := cards.set i c
  return (cards,dice)

/-- Search for a better list against a field. Each round tries `brood` changed lists on `runs` duels for each entry of the field, and keeps the best one if it beats the present list on the same
seeds. New rounds use new seeds, because a list that fits old seeds often fails on others. The search stops near its start, so begin with different lists. Use at most 2000 duels, because the seeds of
two rounds are 1000 apart. It finds less than real players do. -/
def improve (r : Rules) (e : Entry) (field : List Entry) (pool : List Nat) (rounds brood runs : Nat) (first : Nat := 0) (limits : List (Nat × Nat) := []) : Entry := Id.run do
  let pool := pool.toArray
  let mut best := e
  let mut dice := Dice.ofSeed (first+9)
  for k in [0:rounds] do
    let seeds := first + 1000*k
    let mut next : List Entry := []
    for _ in [0:brood] do
      let (cards,d) := mutate r pool limits 3 best.deck.cards dice
      dice := d
      next := {best with deck := {best.deck with cards}} :: next
    let old := against r best field runs seeds
    let (e,_) := (trials r next field runs seeds).foldl (fun a b => if a.2 < b.2 then b else a) (best,old)
    best := e
  return best

/-- Try each card of `pool` once with all the copies that the deck still allows. They take the places of the first cards of `weak`. The four best lists play twice as many duels again on new seeds,
and the best one stays if it beats the present list there. A search by chance can miss a strong card, because it never touches it. This round touches each card, so use it before `improve`. It misses
cards that are strong only together. -/
def refit (r : Rules) (e : Entry) (field : List Entry) (pool weak : List Nat) (runs : Nat) (first : Nat := 0) (limits : List (Nat × Nat) := []) : Entry :=
  let tries := pool.filterMap fun c =>
    let now := e.deck.cards.count c
    let most := (limits.lookup c).getD ((r.cards[c]?).elim 0 (·.copies))
    let row := (weak.filter (· != c)).flatMap fun w => List.replicate (e.deck.cards.count w) w
    let gone := row.take (most-now)
    if gone.isEmpty then none else some {e with deck := {e.deck with cards := List.replicate gone.length c ++ gone.foldl (·.erase ·) e.deck.cards}}
  let rows := (trials r tries field runs first).mergeSort fun a b => b.2 ≤ a.2
  (trials r ((rows.take 4).map (·.1)) field (2*runs) (first+500)).foldl (fun a b => if a.2 < b.2 then b else a) (e,against r e field (2*runs) (first+500)) |>.1

/-- Put `copies` of a card into a deck for the same number of other cards. Try each card of `out` as the one that leaves, on the seeds from `first` on. The answer holds the best list and what it
gains in `check` duels against each deck on other seeds, so a lucky choice does not count. Use it for the cards of a new release. -/
def slotIn (r : Rules) (e : Entry) (field : List Entry) (card copies : Nat) (out : List Nat) (runs : Nat) (first : Nat := 0) (check : Nat := 3*runs) : Entry × Rat :=
  let with_ (gone : List Nat) : Entry := {e with deck := {e.deck with cards := List.replicate copies card ++ gone.foldl (·.erase ·) e.deck.cards}}
  -- A card with fewer copies leaves together with the next one of the list.
  let row := out.flatMap fun c => List.replicate (e.deck.cards.count c) c
  let tries := ((List.range (row.length+1-copies)).map fun i => (row.drop i).take copies).eraseDups.map with_
  let best := (trials r tries field runs first).foldl (fun a b => if a.2 < b.2 then b else a) (e,-1)
  (best.1,against r best.1 field check (first+50000) - against r e field check (first+50000))

end Gamelib.CardDuel
