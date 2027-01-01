import Gamelib.Core.Deck.Groups
import Gamelib.Verification.Balance.Match
import Gamelib.World.Rule
import Gamelib.World.Rules.TurnsText

/-! Questions about whole decks. This module holds no rule. A `Bout` plays two decks against each other in the world, `Bout.table` plays every deck against every other one, and `Kit.series` plays a
match of several games with changes from a side deck. `opening` gives the exact chance of a first hand, and `turned` the exact chances of cards that are turned up until one stops them.

Limits: win rates come from computer players, so they say how these players do, and not how people do. Look at the number of games before you trust a rate, for example with `Lab.Band`. -/

namespace Gamelib.World.Rules.Turns
open Text
open Lab (Dice Match Pairs Series)

/-! ## Deck against deck -/

/-- The result of one game: the winner, who began and the number of ticks. -/
structure Result where
  won : Option Bool
  began : Bool := true
  steps : Nat := 0
  deriving Repr, BEq, Inhabited
instance : Match Result := {won := (·.won),began := (·.began),course := fun r => ⟨[],r.won⟩}

/-- How two decks of the type `D` play one game.
* `game` holds all rules with the players.
* `build` makes the world: the first deck, the second one, whether the first one begins, and the dice for the order of the cards.
* `won` tells the winner: `true` for the first deck. The game runs until somebody has won, `over` holds or `ticks` have passed. A game without a winner is a draw. -/
structure Bout (D : Type) (σ : Type) where
  game : Rule σ
  build : D → D → Bool → Dice → World
  won : World → Option Bool
  over : World → Bool := fun _ => false
  ticks : Nat := 3000

/-- Play one game. -/
def Bout.play (b : Bout D σ) (x y : D) (first : Bool) (dice : Dice) : Result :=
  let w := run b.game (b.build x y first dice) b.ticks fun w => (b.won w).isSome || b.over w
  {won := b.won w,began := first,steps := w.steps}
/-- Each deck against each other one, `runs` games for a pair, and each deck begins in every second game. Read it with `Lab.Pairs.rate`, `mean` and `rates`. -/
def Bout.table (b : Bout D σ) (decks : Array D) (runs : Nat) (seed : Nat := 0) : Pairs Result :=
  Pairs.of decks.size runs (fun i j start => match decks[i]?,decks[j]? with
    | some x,some y => (List.range runs).map fun k => b.play x y (k%2 == 0) (.ofSeed (start+k))
    | _,_ => []) seed

/-- Cards of an owner in an order by chance: the first `hand` ones in the hand and the rest in the deck. -/
def deal (owner : Id) (cards : List Thing) (hand : Nat) (dice : Dice) : List Thing :=
  let order := (dice.shuffle cards.toArray).1.toList
  order.zipIdx.map fun (t,k) =>
    let zone := if k < hand then "hand" else "deck"
    {t with facts := ("zone",zone) :: ("open",zoneOpen zone) :: t.facts.filter (fun f => f.1 != "zone" && f.1 != "open"),ties := (owner,"owner",1) :: t.ties.filter (·.2.1 != "owner"),
            meters := ("place",⟨-k.real,1e15,-1e15⟩) :: t.meters.filter (·.1 != "place")}

/-- A deck with a side deck. `plan` names the changes before a game: each card that goes out, with the one that comes in. It knows the first deck of the other player, the number of the game, counted
from 0, and whether this player begins. -/
structure Kit (C : Type) where
  deck : List C
  side : List C := []
  plan : List C → Nat → Bool → List (C × C) := fun _ _ _ => []

/-- The deck after some changes. A change whose cards are not there does nothing, so the deck keeps its size and no card comes from nowhere. -/
def Kit.swap [BEq C] (k : Kit C) (l : List (C × C)) : List C :=
  (l.foldl (init := (k.deck,k.side)) fun (d,s) (a,b) => if d.contains a && s.contains b then (b :: d.erase a,a :: s.erase b) else (d,s)).1

/-- A match of several games, see `Lab.bestOf`. The first game is played with the first decks. Before each later one both players change their first deck by their plan. Who lost begins the next
game, if
`next` says nothing else. -/
def Kit.series [BEq C] [Match R] (a b : Kit C) (best : Nat) (play : List C → List C → Bool → Dice → R) (dice : Dice) (began : Bool := true) (next : Bool → Bool := (!·)) : Series R :=
  Lab.bestOf best (fun k first d => if k == 0 then play a.deck b.deck first d else play (a.swap (a.plan b.deck k first)) (b.swap (b.plan a.deck k (!first))) first d) next dice began

/-! ## Exact chances of cards -/

/-- The exact chance that `ok` holds for a hand of `n` cards. Cards that are equal count as one kind, so map the deck to what matters first, for example to names. `keep` gives the cards that stay
when a player may change the first hand once. The others come from the rest of the deck, and only then the refused cards go back. Then `later` more cards are drawn. The order of the hand in `ok`
says nothing. More cards than the deck holds give 0. -/
def opening [BEq B] (deck : List B) (n : Nat) (ok : List B → Bool) (keep : List B → List B := id) (later : Nat := 0) : Rat :=
  let kinds := deck.eraseDups
  let cards (l : List Nat) : List B := (kinds.zip l).flatMap fun (b,k) => List.replicate k b
  Deck.openingChance (kinds.map deck.count) n (fun l => let stay := keep (cards l); kinds.map stay.count) later fun l => ok (cards l)

private def fill : List (B → Bool) → List B → Bool
  | [],_ => true
  | t :: l,hand => (List.range hand.length).any fun k => (hand[k]?).any t && fill l (hand.eraseIdx k)
/-- A hand can meet all needs at once, each one with so many cards. One card counts for one need only, also if it fits two of them. -/
def meets (needs : List (Nat × (B → Bool))) (hand : List B) : Bool := fill (needs.flatMap fun (n,t) => List.replicate n t) hand

/-- A deck of which only the numbers are known: cards that count and cards that stop, and the same for the used pile. An empty deck is made new from the used pile. -/
structure Pack where
  plain : Nat
  stops : Nat
  usedPlain : Nat := 0
  usedStops : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Turn up `n` cards, one after the other, until a card stops it. Each row holds the number of cards that count, the deck after it and the chance: `n` if nothing stopped it, and 0 if something
did. The
cards that were turned up go onto the used pile at the end, but with `out` those that count leave the game, for example as damage on the table. If both piles are empty, fewer cards count. -/
def turned (n : Nat) (p : Pack) (out : Bool := false) : List (Nat × Pack × Rat) := go n p 0 1
where go : Nat → Pack → Nat → Rat → List (Nat × Pack × Rat)
  | 0,p,k,c => [(k,if out then p else {p with usedPlain := p.usedPlain + k},c)]
  | n+1,p,k,c =>
    let p := if p.plain + p.stops == 0 then {plain := p.usedPlain,stops := p.usedStops} else p
    let all := p.plain + p.stops
    if all == 0 then [(k,if out then p else {p with usedPlain := k},c)] else
    (if p.plain == 0 then [] else go n {p with plain := p.plain - 1} (k+1) (c*p.plain/all)) ++
    if p.stops == 0 then [] else [(0,{p with stops := p.stops - 1,usedPlain := p.usedPlain + k,usedStops := p.usedStops + 1},c*p.stops/all)]

/-- The sum of the cards that count over several attacks, one after the other from the same deck. Each sum has its exact chance, and the chances add up to 1. -/
def turnedSum (attacks : List Nat) (p : Pack) (out : Bool := false) : List (Nat × Rat) :=
  let add {A : Type} [BEq A] (l : List (A × Rat)) (a : A) (c : Rat) : List (A × Rat) := if l.any (·.1 == a) then l.map fun (b,d) => if b == a then (b,d+c) else (b,d) else (a,c) :: l
  let rows := attacks.foldl (init := [((0,p),(1 : Rat))]) fun rows n => rows.foldl (init := []) fun acc ((sum,p),c) =>
    (turned n p out).foldl (init := acc) fun acc (k,q,d) => add acc (sum+k,q) (c*d)
  (rows.foldl (init := []) fun acc ((sum,_),c) => add acc sum c).mergeSort fun a b => a.1 ≤ b.1

end Gamelib.World.Rules.Turns
