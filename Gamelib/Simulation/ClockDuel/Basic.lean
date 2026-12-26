import Gamelib.Core.Deck.Reveal
import Gamelib.Verification.Balance.Match

/-! Cards, decks and the state of a `ClockDuel`, the `View` of a player without hidden cards, and the record of a battle. -/

namespace Gamelib.ClockDuel

/-! ## Data -/

inductive Kind where
  | unit | event | climax
  deriving Repr, DecidableEq, Inhabited

/-- What the card gives when an attack turns it up on the way to the stock. `soul` adds one to the damage of this attack, and `drag` takes one away. `salvage` takes a unit from the used cards. -/
inductive Trigger where
  | soul | drag | draw | salvage | stock
  deriving Repr, DecidableEq, Inhabited

/-- One step of a text. Power and soul count to the end of the turn. -/
inductive Act where
  | draw (n : Nat)
  /-- Take the best units from the used cards to the hand. -/
  | salvage (n : Nat)
  /-- Show the top cards, take the best one and put the others to the used cards. -/
  | search (n : Nat)
  /-- Move the newest cards of the clock to the used cards. -/
  | heal (n : Nat)
  /-- Damage for the other side that can be cancelled. -/
  | burn (n : Nat)
  | stock (n : Nat)
  | power (n : Nat)
  | soul (n : Nat)
  /-- Put the used climax cards and as many other used cards back into the deck and shuffle it. -/
  | recycle (others : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- `enter` happens when the card is played and `strike` when the unit attacks. `combo` happens at an attack of the unit while the climax card with this name lies on the table.
For a climax card `power` and `soul` go to each unit of the front row. -/
structure Card where
  name : String
  kind : Kind := .unit
  color : Nat := 0
  level : Nat := 0
  cost : Nat := 0
  power : Nat := 0
  soul : Nat := 0
  trigger : List Trigger := []
  enter : List Act := []
  strike : List Act := []
  combo : Option (String × List Act) := none
  /-- Power for the front row while the unit stands in the back row. -/
  assist : Nat := 0
  deriving Repr, DecidableEq, Inhabited

structure Rules where
  cards : Array Card
  size : Nat := 50
  /-- The most climax cards and the most copies of one card in a deck. -/
  climaxes : Nat := 8
  copies : Nat := 4
  hand : Nat := 5
  keep : Nat := 7
  /-- Cards in the clock for one level, and the level that loses. -/
  clock : Nat := 7
  last : Nat := 4
  /-- Cards that a player draws after putting one hand card into the clock. -/
  swap : Nat := 2
  /-- Damage without a check for a new deck. -/
  penalty : Nat := 1
  front : Nat := 3
  back : Nat := 2
  /-- Attacks of the first player in the first turn. -/
  opening : Nat := 1
  /-- An attacker can attack steadily: the attack has half its points, rounded down, and no climax card stops it. The choice comes after the turned-up card. -/
  steady : Bool := false
  /-- A battle stops after this many turns of both sides together. -/
  turns : Nat := 60
  deriving Repr, DecidableEq, Inhabited

def Rules.card (r : Rules) (c : Nat) : Card := r.cards.getD c default
def Rules.isClimax (r : Rules) (c : Nat) : Bool := (r.card c).kind = .climax

/-- A deck as numbers of cards with the number of copies. -/
abbrev Deck := List (Nat × Nat)
def Deck.list (d : Deck) : List Nat := d.flatMap fun (c,n) => List.replicate n c

inductive Issue where
  | size (deck : String) (cards : Nat)
  | climaxes (deck : String) (cards : Nat)
  | copies (deck card : String) (n : Nat)
  | unknown (deck : String) (card : Nat)
  /-- A combo names a climax card that the deck does not have. -/
  | lonely (deck card : String)
  | badCard (name : String)
  deriving Repr, DecidableEq

/-- Broken cards and decks. -/
def Rules.issues (r : Rules) (decks : List (String × Deck)) : List Issue :=
  ((r.cards.toList.filter fun c => c.name == "" || r.last ≤ c.level || (c.kind = .unit && (c.power = 0 || c.soul = 0)) || (c.kind = .climax && c.combo.isSome)).map fun c => .badCard c.name) ++
  decks.flatMap fun (name,d) =>
    let l := Deck.list d
    let climax := l.countP r.isClimax
    (if l.length = r.size then [] else [.size name l.length]) ++ (if climax ≤ r.climaxes then [] else [.climaxes name climax]) ++
    (l.eraseDups.filterMap fun c => if r.cards.size ≤ c then some (.unknown name c) else if r.copies < l.count c then some (.copies name (r.card c).name (l.count c)) else none) ++
    (l.eraseDups.filterMap fun c => (r.card c).combo.bind fun (k,_) => if l.any fun x => (r.card x).name == k then none else some (.lonely name (r.card c).name))

/-- The deck for `Reveal`: cards that count as damage and climax cards. -/
def Rules.pile (r : Rules) (l : List Nat) : Reveal.Pile := let c := l.countP r.isClimax; ⟨l.length-c,c⟩

/-! ## State -/

structure Body where
  card : Nat
  /-- Power and soul to the end of the turn. -/
  power : Nat := 0
  soul : Nat := 0
  down : Bool := false
  deriving Repr, DecidableEq, Inhabited

structure Side where
  /-- The top card is the last one. -/
  deck : Array Nat
  hand : Array Nat := #[]
  stock : List Nat := []
  used : Array Nat := #[]
  /-- The newest card is the last one. -/
  clock : Array Nat := #[]
  levels : List Nat := []
  front : Array (Option Body)
  back : Array (Option Nat)
  climax : Option Nat := none
  /-- New decks so far. -/
  renewed : Nat := 0
  /-- The share of climax cards in each new deck, as a number of climax cards and of all cards. -/
  shares : List (Nat × Nat) := []
  /-- What everybody knows about the deck: the climax cards and all cards of the last new deck without those that lay open since then. The cards that the player has drawn still count. -/
  dealt : Nat × Nat := (0,0)
  /-- The side has no card in the deck and none among the used cards. -/
  empty : Bool := false
  deriving Repr, DecidableEq, Inhabited

def Side.level (s : Side) : Nat := s.levels.length
/-- All damage of the battle. -/
def Side.damage (r : Rules) (s : Side) : Nat := r.clock*s.level + s.clock.size
def Side.dead (r : Rules) (s : Side) : Bool := r.last ≤ s.level || s.empty

/-- What everybody can see of a side. `deck`, `hand` and `stock` are numbers of cards. -/
structure Open where
  deck : Nat
  hand : Nat
  stock : Nat
  used : Array Nat
  clock : Array Nat
  levels : List Nat
  front : Array (Option Body)
  back : Array (Option Nat)
  /-- The climax cards and all cards of the last new deck without those that lay open since then. -/
  dealt : Nat × Nat
  deriving Repr, DecidableEq, Inhabited

/-- What a player knows: the own open cards and the hand, and the open cards of the other side. The two decks, the stock cards and the other hand are not here. -/
structure View where
  hand : Array Nat
  mine : Open
  theirs : Open
  deriving Repr, DecidableEq, Inhabited

def Side.shown (s : Side) : Open :=
  ⟨s.deck.size,s.hand.size,s.stock.length,s.used,s.clock,s.levels,s.front,s.back,s.dealt⟩

def view (a b : Side) : View := ⟨a.hand,a.shown,b.shown⟩

/-- Other decks of the same size, another hand of the other side and other cards in its stock give the same view. So no choice of a player can depend on them. -/
theorem view_hidden (a b : Side) (mine theirs hand : Array Nat) (stock : List Nat) (h1 : mine.size = a.deck.size) (h2 : theirs.size = b.deck.size)
    (h3 : hand.size = b.hand.size) (h4 : stock.length = b.stock.length) :
    view {a with deck := mine} {b with deck := theirs,hand,stock} = view a b := by simp [view,Side.shown,h1,h2,h3,h4]

/-- What a player believes about the chance of a cancel. `blind` ignores it and wants the greatest number. `usual` takes the share of climax cards in the whole deck. `seen` counts the open cards
since the last new deck. -/
inductive Odds where
  | blind | usual | seen
  deriving Repr, DecidableEq, Inhabited

/-- * `slip` is the chance of a choice by chance, in percent.
* `odds` is the knowledge for the choice of an attack.
* `steady` fixes the choice of a steady attack: never or always. With `none` the player compares both attacks.
* `patient` is the least number of attackers for a climax card.
* `swap` lets the player put cards into the clock to draw. -/
structure Pilot where
  slip : Nat := 0
  odds : Odds := .seen
  steady : Option Bool := none
  patient : Nat := 2
  swap : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- Why a hand has no unit for an empty place in the front row. -/
inductive Block where
  | level | color | stock | none
  deriving Repr, DecidableEq, Inhabited

/-- One attack. `soul` is the number of points, `pile` holds the cards of the deck and the used cards of the other side before the attack, and `done` is the damage that counted. -/
structure Blow where
  first : Bool
  turn : Nat
  level : Nat
  soul : Nat
  state : Reveal.State
  done : Nat
  /-- A steady attack. No climax card stops it. -/
  sure : Bool := false
  deriving Repr, DecidableEq, Inhabited

structure Record where
  won : Option Bool
  turns : Nat
  course : Lab.Course
  blows : List Blow
  /-- The side, its level and the reason, for each turn in which the hand has units but none of them can enter an empty place in the front row. -/
  blocks : List (Bool × Nat × Block)
  /-- Each use of a combo: the side and the name of the unit. -/
  combos : List (Bool × String)
  /-- Each card that a player has played, with the side. -/
  played : List (Bool × Nat)
  /-- Steady attacks and all attacks for which the rules allow a choice, of both sides. -/
  steady : (Nat × Nat) × (Nat × Nat)
  /-- The turn at which each side has reached each level. -/
  rises : List (Bool × Nat × Nat)
  renewed : Nat × Nat
  shares : List (Nat × Nat)
  damage : Nat × Nat
  /-- The first hands before the exchange of cards. -/
  hands : List Nat × List Nat
  deriving Repr, Inhabited

end Gamelib.ClockDuel
