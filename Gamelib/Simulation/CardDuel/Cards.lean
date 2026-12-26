/-! The cards and the rules of a duel as data. A card has a cost, and each of its abilities has a zone, a moment, conditions, a target and effects. `CardDuel.Basic` says what an effect does,
and `CardDuel.Play` holds the course of a duel. -/

namespace Gamelib

namespace CardDuel

inductive Kind where
  | unit
  | spell
  /-- A trap waits face down. It can answer from the next turn on. -/
  | trap
  deriving Repr, DecidableEq, Inhabited

inductive Zone where
  | deck | hand | field | set | grave
  /-- Cards beside the deck. Both players know them. An ability brings them into play. -/
  | vault
  deriving Repr, DecidableEq, Inhabited

/-- Lasting words on a unit.
* `guard`: the other player must attack this unit before others.
* `swift`: it can attack in the turn in which it arrives.
* `shield`: the first damage or the first lost clash does nothing.
* `drain`: its damage in an attack heals its owner.
* `venom`: its damage defeats each unit.
* `leap`: it can attack the player past all units. -/
structure Traits where
  guard : Bool := false
  swift : Bool := false
  shield : Bool := false
  drain : Bool := false
  venom : Bool := false
  leap : Bool := false
  deriving Repr, DecidableEq, Inhabited

def Traits.join (a b : Traits) : Traits :=
  ⟨a.guard || b.guard,a.swift || b.swift,a.shield || b.shield,a.drain || b.drain,a.venom || b.venom,a.leap || b.leap⟩

/-- Cards that a cost, a condition or a target accepts. `clan` 0 accepts each clan. `only` names one card, and `either` accepts each card of its list. `most` limits the printed cost and `weak` the
attack. -/
structure Filter where
  kind : Option Kind := none
  clan : Nat := 0
  only : Option Nat := none
  most : Option Nat := none
  weak : Option Nat := none
  either : List Nat := []
  deriving Repr, DecidableEq, Inhabited

inductive Whose where | own | foe | both
  deriving Repr, DecidableEq, Inhabited

/-- What a player can answer. -/
inductive Event where
  /-- A unit arrived. -/
  | arrival
  /-- A unit attacks. -/
  | strike
  /-- An effect waits on the chain. -/
  | link
  deriving Repr, DecidableEq, Inhabited

/-- When an ability works. The owner of the card is always "you". -/
inductive Moment where
  /-- You play the card from the hand. This is the text of a spell. -/
  | play
  /-- The unit arrives in any way. -/
  | enter
  /-- The unit goes from the field to the grave. -/
  | leave
  /-- Start and end of your turn. -/
  | dawn | dusk
  /-- Another unit of yours arrives, or another unit of yours leaves for the grave. -/
  | ally | fall
  /-- You play a spell. -/
  | cast
  /-- You use it in your main phase. -/
  | act
  /-- You use it after one of these events of the other player, in the turn of any player. A set card must wait for the next turn. -/
  | answer (to : List Event)
  deriving Repr, DecidableEq, Inhabited

inductive Aim where
  | none
  | unit (whose : Whose) (filter : Filter := {})
  /-- A unit or a player. -/
  | any (whose : Whose := .foe)
  /-- A card of your own deck, hand, grave or vault. -/
  | card (zone : Zone) (filter : Filter := {})
  /-- A face-down card of the other player. -/
  | cover
  /-- The thing that you answer: the unit that arrived, the attacker or the effect. -/
  | event
  deriving Repr, DecidableEq, Inhabited

/-- A number that the effect reads when it resolves. -/
inductive Count where
  /-- The cards that you played in this turn, with this one. -/
  | cast
  /-- Your units on the field that fit. -/
  | units (filter : Filter := {})
  | grave (filter : Filter := {})
  deriving Repr, DecidableEq, Inhabited

/-- One step of a text. A step without a target does nothing if it needs one. -/
inductive Effect where
  /-- Damage to the target. In a clash of attack numbers it defeats a unit with at most this attack. -/
  | hurt (n : Nat)
  | hurtAll (whose : Whose) (n : Nat)
  /-- Damage to the other player. -/
  | burn (n : Nat)
  | burnBy (count : Count) (n : Nat)
  | heal (n : Nat)
  /-- You lose life. -/
  | bleed (n : Nat)
  | draw (n : Nat)
  /-- The other player loses random cards of the hand. -/
  | drop (n : Nat)
  | destroy
  | destroyAll (whose : Whose)
  /-- The target returns to the hand of its owner. A vault card returns to the vault. -/
  | bounce
  /-- The target gains attack, health and traits. Without a target the source gains them. -/
  | grow (attack : Int) (health : Nat := 0) (traits : Traits := {})
  | growAll (attack : Int) (health : Nat := 0)
  /-- The target card goes to your field, your hand or your grave. -/
  | call | take | bury
  /-- This card itself goes to your field from the place where it is. -/
  | arrive
  /-- New units, or new cards for your hand. -/
  | make (card : Nat) (copies : Nat := 1)
  | give (card : Nat) (copies : Nat := 1)
  | mana (n : Nat)
  /-- More normal summons in this turn. -/
  | summons (n : Nat)
  /-- The target effect does nothing, and its source on the field goes to the grave. -/
  | deny
  deriving Repr, DecidableEq, Inhabited

/-- A cost. The rules take the card with the lowest `worth` first, then the oldest. -/
inductive Pay where
  | mana (n : Nat)
  | life (n : Nat)
  /-- Send cards from the field, the hand or the grave to the grave. Cards that are in the grave leave the game. The card itself does not count. -/
  | use (zone : Zone) (count : Nat) (filter : Filter := {})
  /-- This card goes to the grave. If it is there, it leaves the game. -/
  | self
  deriving Repr, DecidableEq, Inhabited

/-- A condition: the number of cards that fit lies between both ends. `least` is a number of cards, and `most` too. The card itself counts. -/
structure Need where
  whose : Whose := .own
  zone : Zone := .field
  filter : Filter := {}
  least : Nat := 0
  most : Nat := 100
  deriving Repr, DecidableEq, Inhabited

/-- `source` is the zone in which the ability works. With `once`, all copies of the card can use it only one time in each turn. -/
structure Ability where
  moment : Moment
  source : Zone := .field
  needs : List Need := []
  pays : List Pay := []
  aim : Aim := .none
  does : List Effect
  once : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- `pays` are additional costs to play the card from the hand. With `plain := false` only an ability brings the card into play. `copies` is the most in one deck, and a card with 0 is made
by effects only. `rank` is a rarity and `wave` the release. `worth` guides the choice of cards for a cost. -/
structure Card where
  name : String
  kind : Kind
  cost : Nat := 0
  attack : Nat := 0
  health : Nat := 1
  clan : Nat := 0
  traits : Traits := {}
  abilities : List Ability := []
  pays : List Pay := []
  plain : Bool := true
  copies : Nat := 3
  rank : Nat := 0
  wave : Nat := 0
  worth : Nat := 0
  vault : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- The rules around the cards. -/
structure Rules where
  cards : Array Card
  life : Nat := 30
  /-- Cards in the first hand of the player who begins, and of the other one. -/
  hand : Nat := 3
  second : Nat := 4
  /-- Cards that the second player gets in addition. -/
  gift : List Nat := []
  /-- The most mana. It grows by one each turn. Zero turns mana off, and then `cost` is only a level. -/
  mana : Nat := 10
  /-- Mana that the second player has more in the first turn. -/
  early : Nat := 0
  /-- Normal summons in each turn. Zero sets no limit. -/
  summons : Nat := 0
  slots : Nat := 7
  covers : Nat := 5
  /-- The most cards in a hand. More cards go to the grave. -/
  full : Nat := 10
  /-- Effects wait for answers and resolve in reverse order. Otherwise they resolve at once in their order. -/
  chain : Bool := false
  /-- Units compare their attack, and the difference hits the player. Otherwise both take damage and keep it. -/
  clash : Bool := false
  /-- A player cannot be attacked while a unit protects them. Otherwise only `guard` protects. -/
  wall : Bool := false
  /-- After the first attack of a turn nobody attacks again after a new card. -/
  phases : Bool := false
  firstDraw : Bool := false
  firstAttack : Bool := true
  /-- A player without cards loses at the next draw. Otherwise the player takes 1, 2, 3 and more damage. -/
  dry : Bool := false
  /-- A player can replace cards of the first hand once. -/
  mulligan : Bool := true
  /-- The duel ends without a winner after this many turns of both players together. -/
  turns : Nat := 60
  /-- The turn ends after this many moves, and the duel is marked as `endless`. -/
  moves : Nat := 80
  deriving Repr, DecidableEq, Inhabited

namespace Rules
variable (r : Rules)

/-- The number of the card with this name. An unknown name gives the number after the last card, and `Deck.issues` reports it. -/
def find (name : String) : Nat := (r.cards.findIdx? (·.name == name)).getD r.cards.size
def nameOf (card : Nat) : String := (r.cards[card]?).elim "?" (·.name)
/-- A list of cards from names with their numbers of copies. -/
def list (l : List (String × Nat)) : List Nat := l.flatMap fun (name,copies) => List.replicate copies (r.find name)
/-- The same rules with a change of the card with this name. An unknown name changes nothing. -/
def alter (name : String) (f : Card → Card) : Rules := {r with cards := r.cards.modify (r.find name) f}
end Rules

end CardDuel
end Gamelib
