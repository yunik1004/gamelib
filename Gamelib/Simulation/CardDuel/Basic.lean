import Gamelib.Simulation.CardDuel.Cards
import Gamelib.Verification.Balance.Lab

/-! The state of a duel between two or more players with own decks: hidden hands, units with a pose and a place, spells and traps on the table, the chain, and what waits for a decision. This file also finds
cards, units and places and counts what a filter names. `CardDuel.Zones` moves cards between the zones, and `CardDuel.Acts` does the effects and the costs.
Two families of rules use one engine. In a queue, effects resolve at once, first in, first out, and nobody answers. In a chain, each effect waits for an answer, and the
last answer resolves first. The engine asks one player at a time for a legal move, so computer players, recordings and proofs use the same rules.
In comments, "the other player" is the opponent whom a player faces, and "both players" are all players at the table. -/

namespace Gamelib

namespace CardDuel

/-- A player by the place at the table, in the order of turns. The place 0 begins. `false` and `true` stand for the first two places, so a duel of two reads `d.seat false` and `d.seat true`. -/
structure Side where
  place : Nat
  deriving DecidableEq, Hashable, Inhabited
instance : Repr Side := ⟨fun s n => reprPrec s.place n⟩
instance : OfNat Side n := ⟨⟨n⟩⟩
instance : LE Side := ⟨fun a b => a.place ≤ b.place⟩
instance : LT Side := ⟨fun a b => a.place < b.place⟩
instance : Coe Bool Side := ⟨fun s => if s then 1 else 0⟩

/-- What effects add to a unit for a time. -/
structure Lent where
  attack : Int := 0
  defense : Int := 0
  health : Nat := 0
  traits : Traits := {}
  facts : List (Nat × Int) := []
  /-- Facts in place of the own ones. The newest change counts. -/
  sets : List (Nat × Int) := []
  /-- Changes of the cost of a retreat and of the cards of any color for a strike. -/
  retreat : Int := 0
  fuel : Int := 0
  deriving Repr, DecidableEq, Inhabited

def Lent.join (a b : Lent) : Lent := ⟨a.attack+b.attack,a.defense+b.defense,a.health+b.health,a.traits.join b.traits,a.facts ++ b.facts,b.sets ++ a.sets,a.retreat+b.retreat,a.fuel+b.fuel⟩

/-- A unit on the field. `attack`, `defense`, `health` and `traits` are its own values. `force`, `wall` and `words` add what effects lend.
* `place`: its place among `Rules.spots`, or behind them among `Rules.shared`.
* `stolen`: the card belongs to the player so many places after the one who controls it. Zero means that it is an own card.
* `below`: cards under the unit, with their owners.
* `lent`: from lasting effects. `brief`: the sum of `loans`, which effects lend for a time.
* `guest`: how long its player controls it. Without an answer it stays.
* `met`: the units that it attacked in this turn.
* `guise`: for a time it has the abilities of this other card.
* `gained`: abilities of other cards that `Effect.bestow` gave it.
* `parts`: the cards of the recipe that brought it. `tie`: the card on the table that holds it by `Effect.bind`, and whether it then returns to its owner.
* `since`: the turn of its arrival. `struck`: attacks in this turn. `turned`: its pose cannot change in this turn. -/
structure Body where
  id : Nat
  card : Nat
  attack : Nat
  health : Nat
  most : Nat
  traits : Traits := {}
  ready : Bool := false
  defense : Nat := 0
  pose : Pose := .attack
  place : Nat := 0
  stolen : Nat := 0
  below : List (Side × Nat) := []
  marks : List (Nat × Nat) := []
  lent : Lent := {}
  brief : Lent := {}
  loans : List (Span × Lent) := []
  guest : Option Span := none
  met : List Nat := []
  guise : Option (Nat × Span) := none
  since : Nat := 0
  struck : Nat := 0
  turned : Bool := false
  parts : List Nat := []
  tie : Option (Nat × Bool) := none
  gained : List (Nat × Nat) := []
  /-- It rests and does nothing before the next turn of its player. -/
  rested : Bool := false
  /-- Health from `Effect.swell`, which goes when the turn ends. -/
  swollen : Int := 0
  ails : List Ail := []
  deriving Repr, DecidableEq, Inhabited

/-- Attack, defense and traits of this moment. -/
def Body.force (b : Body) : Nat := (b.attack + b.lent.attack + b.brief.attack).toNat
def Body.wall (b : Body) : Nat := (b.defense + b.lent.defense + b.brief.defense).toNat
@[inline] def Body.words (b : Body) : Traits := (b.traits.join b.lent.traits).join b.brief.traits
/-- The number with which the unit meets an attack. -/
def Body.guards (b : Body) : Nat := if b.pose == .attack then b.force else b.wall
/-- The card whose abilities the unit has now. -/
def Body.face (b : Body) : Nat := b.guise.elim b.card (·.1)
def Body.up (b : Body) : Bool := b.pose != .hidden
/-- The abilities and lasting effects of the unit work. -/
def Body.speaks (b : Body) : Bool := b.up && !(b.traits.mute || b.lent.traits.mute || b.brief.traits.mute)

/-- The unit loses these traits, but not those of lasting effects. -/
def Body.unlearn (b : Body) (t : Traits) : Body :=
  let cut (x : Lent) : Lent := {x with traits := x.traits.minus t}
  {b with traits := b.traits.minus t,brief := cut b.brief,loans := b.loans.map fun (s,x) => (s,cut x)}
/-- Lend something for a time. -/
def Body.lend (b : Body) (span : Span) (x : Lent) : Body := {b with brief := b.brief.join x,loans := (span,x) :: b.loans}
/-- What is left of a time after a fight, or after a turn. -/
def Span.after (turn : Bool) : Span → Option Span
  | .fight => none | .turn => if turn then none else some .turn | .next | .round => some (if turn then .turn else .next) | .stay => some .stay
  | .ends 0 => if turn then none else some (.ends 0) | .ends (n+1) => some (.ends (if turn then n else n+1))
/-- A fight or a turn is over, and some loans end. -/
def Body.expire (b : Body) (turn : Bool) : Body :=
  let b := if b.guise.isNone then b else {b with guise := b.guise.bind fun (c,t) => (t.after turn).map (c,·)}
  if b.loans.isEmpty then (if turn then {b with brief := {}} else b) else
  let loans := b.loans.filterMap fun (t,x) => (t.after turn).map (·,x)
  {b with loans,brief := loans.foldl (fun n x => n.join x.2) {}}

/-- The unit of a card at its arrival. `id` is its number on the field and `card` the number of the card. -/
def Card.body (c : Card) (id card : Nat) : Body :=
  {id,card,attack := c.attack,health := c.health,most := c.health,traits := c.traits,ready := c.traits.swift || c.traits.rush || c.traits.gear,defense := c.defense}

/-- A spell or a trap on the table, and the turn of its arrival. It lies face down until it is `up`. `host` is the unit that wears it. -/
structure Cover where
  id : Nat
  card : Nat
  turn : Nat
  up : Bool := false
  host : Nat := 0
  marks : List (Nat × Nat) := []
  /-- A unit that stands as a scale. -/
  scale : Bool := false
  /-- The card belongs to the player so many places after the one who controls it. -/
  stolen : Nat := 0
  /-- Its place in rules with `lanes`. -/
  place : Nat := 0
  /-- An effect destroys it, unless an ability with `Moment.instead` saves it. -/
  doomed : Bool := false
  /-- With `Rules.linger` the card goes to the grave when the chain ends. -/
  brief : Bool := false
  rested : Bool := false
  deriving Repr, DecidableEq, Inhabited

inductive Target where
  | none
  | body (id : Nat)
  | player (side : Side)
  /-- A card number in the zone that the aim names. The zone belongs to the player so many places after the one who aims, and 0 means the own zone. -/
  | card (number : Nat) (steps : Nat := 0)
  | cover (id : Nat)
  /-- The position on the chain, counted from its start. -/
  | link (position : Nat)
  /-- The unit that is about to arrive. -/
  | attempt
  /-- An ability that the player chose from `Aim.modes`. The targets that follow it belong to it. -/
  | mode (ability : Nat)
  /-- More than one target. -/
  | also (first rest : Target)
  deriving Repr, DecidableEq, Hashable, Inhabited

/-- The single targets. -/
def Target.all : Target → List Target
  | .also x y => x.all ++ y.all
  | .none => []
  | x => [x]

/-- One target from many. -/
def Target.of : List Target → Target
  | [] => .none
  | [x] => x
  | x :: l => .also x (.of l)

/-- One player. The deck has no order, and each draw takes one of its cards by chance. `top` and `bottom` name cards of the deck with a known place: a draw takes the first card of `top` first and the
cards of `bottom` last.
* `proper`: cards that came by their recipe. Only these can return from the grave.
* `shown`: cards of the vault that lie face up there, because they were a scale or a unit with a scale.
* `spent`: recipes that are used in this turn. `bans`: what the player cannot do in this turn. `soon`: in the next turn.
`always`: in this duel. `forever`: abilities that are used up for this duel.
* `seen`: cards of the hand that the other players know. `dark`: cards of `top` and `bottom` whose place only this player knows.
* `young`: cards that went to the grave in this turn. `gone`: cards that left the game face down. `vows`: abilities that work for a time without their card.
* `brought`: units that effects and recipes brought in this turn. `landed`: all arrivals of this turn. `extra`: more turns that follow. -/
structure Seat where
  life : Nat
  deck : List Nat := []
  hand : List Nat := []
  field : List Body := []
  covers : List Cover := []
  grave : List Nat := []
  vault : List Nat := []
  mana : Nat := 0
  most : Nat := 0
  summons : Nat := 0
  /-- Abilities with `once` that are used in this turn: card and position. -/
  used : List (Nat × Nat) := []
  cast : Nat := 0
  tired : Nat := 0
  exile : List Nat := []
  proper : List Nat := []
  shown : List Nat := []
  spent : List (Nat × Nat) := []
  bans : List Ban := []
  swung : Bool := false
  top : List Nat := []
  bottom : List Nat := []
  soon : List Ban := []
  always : List Ban := []
  forever : List (Nat × Nat) := []
  seen : List Nat := []
  dark : List (Side × Nat) := []
  young : List Nat := []
  gone : List Nat := []
  vows : List (Span × Nat × Nat) := []
  brought : List Nat := []
  landed : Nat := 0
  extra : Nat := 0
  /-- The mana that the player loses in the next turn. -/
  owed : Nat := 0
  /-- Cards of the hand with another cost, and changes for the next card that fits. -/
  costs : List (Nat × Int) := []
  thrift : List (Filter × Int) := []
  /-- The life before the damage that took the last life. -/
  brink : Nat := 0
  /-- The common life of the team after the last count, in rules with `bond`. -/
  pooled : Nat := 0
  /-- The own strike ended the part of this player in a common turn. -/
  spoke : Bool := false
  armor : Nat := 0
  /-- Marks of the player, from `Effect.gain`. -/
  marks : List (Nat × Nat) := []
  /-- Mana of single colors that nobody used yet. It goes at the end of the turn. -/
  pool : List Nat := []
  /-- Cards with `Card.ground` that the player played in this turn. -/
  sown : Nat := 0
  /-- More such cards that the player can play in this turn. -/
  sows : Nat := 0
  /-- The number of the front unit, in rules with `lead`, and whether it changed places by a retreat in this turn. -/
  front : Nat := 0
  retreated : Bool := false
  /-- Cards that lie face down until units of the other player fall. Nobody knows them. -/
  prizes : List Nat := []
  /-- The opponent whom the player faces, if the table has more than one. `CardDuel.foe` reads it. `faced` says that the player chose one since the last other move. -/
  facing : Option Side := none
  faced : Bool := false
  /-- Players with the same number win and lose together. Zero stands for no team. -/
  team : Nat := 0
  /-- The player is out of a duel that goes on. -/
  out : Bool := false
  /-- Bans that hold while so many more turns end. -/
  long : List (Nat × Ban) := []
  deriving Repr, DecidableEq, Inhabited

/-- An effect that waits. `source` is the unit or the cover. `target` is empty until its owner chooses. `about` is the unit that started it. `agreed` says that the owner wants it, and `owes` that its
costs are not paid yet. `kept` are the targets of the ability that started this one, and `cards` says which cards they were, with their owners. `first` says that its owner already chose its place in the
order. `step` is the next step of a text that waits for a decision. `force` is the attack that the targets in `kept` had together, and `mine` the attack of
the own targets. -/
structure Link where
  owner : Side
  card : Nat
  ability : Nat
  source : Nat := 0
  target : Option Target := none
  denied : Bool := false
  about : Nat := 0
  agreed : Bool := false
  owes : Bool := false
  kept : List Target := []
  cards : List (Nat × Side × Nat) := []
  first : Bool := false
  step : Nat := 0
  force : Nat := 0
  mine : Nat := 0
  /-- The column in which the card lay when its ability started. -/
  column : Option Int := none
  /-- The cards that went for `Pay.many`. -/
  paid : Nat := 0
  /-- The units of the opponents, each with its player and its card, before a step that waits for a choice to save a card. Those that are gone afterwards count as `Event.ousted`. -/
  stood : List (Side × Nat × Nat) := []
  /-- The number for `Count.event`. -/
  size : Nat := 0
  deriving Repr, DecidableEq, Inhabited

structure Strike where
  attacker : Nat
  target : Option Nat
  /-- The player who is attacked. `none` stands for the opponent whom the active player faces. -/
  side : Option Side := none
  /-- The other player had the chance to answer. -/
  asked : Bool := false
  /-- The units of the other player at the start of the attack. -/
  foes : List Nat := []
  /-- These units changed, and the player must choose again. -/
  again : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- A fight in rules with `beats`. `doomed` are the units that lost, each with the winner. `spent` says that the last moment before the count had its chain. -/
structure Fight where
  attacker : Nat
  target : Option Nat
  side : Option Side := none
  beat : Beat := .opening
  /-- The target lay face down. -/
  flipped : Bool := false
  doomed : List (Nat × Nat) := []
  spent : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- The parts of an attack in rules with `ranks`: the active player names the units, the other player blocks, the active player orders the blockers of each unit, and two times units strike. -/
inductive Clash where | gather | block | order | keen | rest
  deriving Repr, DecidableEq, Inhabited

/-- An attack of several units.
* `attackers`: each unit with its target. `none` is the other player.
* `blocks`: each blocker with its attacker, in the order in which the attacker strikes them.
* `blocked`: attackers that somebody blocked, even if the blocker has gone.
* `sorted`: attackers whose blockers have their order. `placed`: blockers of the next attacker that are already in order.
* `ask`: a player must decide now. -/
structure War where
  attackers : List (Nat × Option Nat)
  blocks : List (Nat × Nat) := []
  blocked : List Nat := []
  stage : Clash := .gather
  sorted : List Nat := []
  placed : List Nat := []
  ask : Bool := false
  /-- Attackers with the opponent whom each one attacks. An attacker without an entry goes against the opponent whom the active player faces. -/
  against : List (Nat × Side) := []
  /-- Opponents who already named their blocks. -/
  done : List Side := []
  deriving Repr, DecidableEq, Inhabited

/-- Something that happened to a card. `side` is the player who controls it, or its owner in a grave. `tick` is
the time of the event. -/
structure Heard where
  what : Happening
  side : Side
  card : Nat
  id : Nat := 0
  tick : Nat := 0
  /-- The damage or the healing. -/
  size : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- A unit that is about to arrive, with the text for its play. -/
structure Attempt where
  side : Side
  body : Body
  built : Bool := false
  text : Option Link := none
  asked : Bool := false
  denied : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- The player `side` still chooses a place and one of these poses for a unit, or a place for a spell or a trap. `vault` marks a unit that comes from there. `past` is the place that a unit must leave. -/
structure Placing where
  side : Side
  id : Nat
  vault : Bool := false
  poses : List Pose := [.attack,.defense]
  past : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- An effect lets a player build. -/
structure Forge where
  side : Side
  key : Nat
  zones : List Zone
  whose : Whose := .own
  deriving Repr, DecidableEq, Inhabited

/-- One turn in the record. `answers` counts the answers of the other players and `chances` the moments with a legal answer. `lead` compares life, units and cards of the player who began with those of
the best opponent: a positive number favors the player who began. `rest` holds the life of the third player and of all later ones. -/
structure Turn where
  side : Side
  moves : Nat
  answers : Nat := 0
  chances : Nat := 0
  life : Nat × Nat
  lead : Int := 0
  rest : List Nat := []
  deriving Repr, DecidableEq, Inhabited

inductive Result where
  /-- With teams, `side` is the first player of the team who is still at the table. -/
  | won (side : Side)
  | tie
  deriving Repr, DecidableEq, Inhabited

inductive Move where
  /-- Play a card from the hand. -/
  | play (card : Nat) (target : Target := .none) (paid : List (List Nat) := [])
  /-- Put a card face down. -/
  | cover (card : Nat) (paid : List (List Nat) := [])
  /-- Use an ability. `source` is the unit, the cover or the card number, as `zone` asks. `paid` names the cards for each cost: units and covers by their number on the table, other cards by the number
  of the card. An empty list leaves the choice to the rules. -/
  | use (zone : Zone) (source card ability : Nat) (target : Target := .none) (paid : List (List Nat) := [])
  | attack (attacker : Nat) (target : Option Nat)
  /-- Choose the target of a waiting effect. -/
  | aim (target : Target)
  /-- Play a spell that lies face down. -/
  | reveal (cover : Nat) (target : Target := .none) (paid : List (List Nat) := [])
  /-- Turn a unit: from attack to defense and back, or face up. -/
  | turn (body : Nat)
  /-- Bring a card into play with these parts. A part of the field has its number on the field. -/
  | build (card recipe : Nat) (parts : List (Zone × Nat))
  /-- Choose the place and the pose of a unit that just arrived. -/
  | put (place : Nat) (pose : Pose)
  /-- Put a unit with a scale beside the units. -/
  | hang (card : Nat)
  /-- Between two scales, units from the hand and face-up units from the vault arrive together. -/
  | swing (cards : List (Zone × Nat))
  /-- Of the abilities that start at the same time, this one comes next. The position counts from zero. -/
  | first (position : Nat)
  /-- This unit blocks that attacker. -/
  | block (blocker attacker : Nat)
  /-- Face this opponent, at a table of more than two. It takes no time and is not a move of `Rules.moves`. The next choice can only follow another move. -/
  | face (side : Side)
  /-- Give the word to a partner in a common turn, with `Rules.joint`. `Move.pass` ends the turn of the whole team. The next choice can only follow another move. -/
  | yield (side : Side)
  /-- The front unit pays and changes places with this unit. -/
  | retreat (body : Nat)
  /-- Start the battle of the turn. -/
  | battle
  /-- Discard this card at the end of the turn. -/
  | shed (card : Nat)
  /-- End the turn or the battle, or give no answer. -/
  | pass
  deriving Repr, DecidableEq, Hashable, Inhabited

end CardDuel

open CardDuel in
/-- The state of a duel. The side 0 begins, and turns go around the table in the order `a`, `b`, `more`. -/
structure CardDuel where
  a : Seat
  b : Seat
  /-- The third player and all later ones. -/
  more : List Seat := []
  /-- The player whose turn it is. In a common turn it is the partner who has the word. -/
  active : Side := 0
  /-- Partners share their turns. `startTable` reads it from `Rules.joint`. -/
  joint : Bool := false
  turn : Nat := 0
  dice : Lab.Dice := ⟨0⟩
  fresh : Nat := 1
  /-- Effects that did not reach the chain yet, in their order. -/
  waiting : List Link := []
  /-- The chain. The last link stands first. -/
  chain : List Link := []
  /-- The chain resolves now, and nobody can answer. -/
  resolving : Bool := false
  /-- Units that arrived since the last chance to answer. -/
  came : List (Side × Nat) := []
  strike : Option Strike := none
  /-- The first waiting effect needs a target from its owner. -/
  choosing : Bool := false
  /-- The player who does not own the waiting effect must choose for it. -/
  swapped : Bool := false
  /-- The active player discards cards at the end of the turn. -/
  shedding : Bool := false
  /-- This player can answer now. -/
  window : Option Side := none
  /-- The active player ended the turn, and its last effects still happen. -/
  ending : Bool := false
  /-- An attack happened in this turn. -/
  fought : Bool := false
  /-- After an attack, a player played a card. Then no unit attacks again in this turn, if the rules have phases. -/
  late : Bool := false
  result : Option Result := none
  moves : Nat := 0
  answers : Nat := 0
  chances : Nat := 0
  /-- A turn or a chain of effects did not end by itself. -/
  endless : Bool := false
  /-- What happened since cards listened for the last time, the newest first. -/
  heard : List Heard := []
  placing : List Placing := []
  forges : List Forge := []
  attempt : Option Attempt := none
  /-- The players who passed in a row, for rules with `both`. -/
  passes : Nat := 0
  /-- Both players can answer now, at the start or at the end of a turn. -/
  pause : Bool := false
  /-- The part of the turn, for rules with `stages`. -/
  stage : Stage := .main
  /-- The step after which the last unit fell. -/
  felled : Option Nat := none
  /-- Players can answer the draw, and the effects of the start come after it. -/
  waking : Bool := false
  fight : Option Fight := none
  /-- Counts steps of texts, links and fights, to find out what happened last. -/
  tick : Nat := 0
  /-- Abilities that wait for the end of a turn, with the number of turn ends before it. -/
  delayed : List (Nat × Link) := []
  /-- Counts events that a player cannot foresee: draws, random losses and answers. -/
  news : Nat := 0
  /-- This player thinks ahead. Draws give an unknown card, and the other player does not answer. -/
  dream : Option Side := none
  /-- Cards on the table that nobody saves from their end. -/
  refused : List Nat := []
  /-- This player decides whether an ability saves a card. -/
  saving : Option Side := none
  /-- This player chooses a unit that goes because of `Ban.differ` or `Ban.agree`. -/
  culling : Option Side := none
  /-- The attack of this turn, in rules with `ranks`. -/
  war : Option War := none
  /-- This player chooses a new front unit. -/
  leading : Option Side := none
  /-- These players still lay their first units. -/
  opening : List Side := []
  /-- A strike happened, and the turn ends after it. -/
  final : Bool := false
  log : List Turn := []
  deriving Repr, DecidableEq, Inhabited

namespace CardDuel

/-- What changed the state, for `Custom.tells`: one step of an effect, a fight with the units that fall in it, or a play. A play is a move of a player with its costs, a cost that is paid later and an arrival. -/
inductive Cause where | effect | fight | play
  deriving Repr, DecidableEq, Inhabited

/-- A part of a card that no kind of effect, condition, cost or number covers, as functions of the design. `Rules.customs` holds them, and the texts of cards name them by their position: `Effect.rule`,
`Need.rule`, `Pay.rule`, `Count.rule` and `Aura.rule`. The functions can use all functions of the engine. Give them the rules without `customs`, because rules cannot hold themselves.
* `words`: what stands on the card. The library cannot check that the function does what it says.
* `act`: the step of a text. The link names the player, the source and the targets.
* `met`: the condition, for this player and the source, which is 0 for a card outside the table. `read`: the number, for this player and the source.
* `pay`: pay the cost with this unit or cover, or answer `none`.
* `scale`: a lasting change of all damage and healing by effects of cards that fit the aura, after `Aura.power`. It gets the player and the card on the table.
* `fits`: a recipe accepts these parts, for this player. A part is a zone with the number of a unit on the field, or with the number of a card.
* `bars`: the player cannot make this move because of `Ban.rule`. It reaches all moves that a player is free to make, but no choice that an effect asks for, and never `pass`.
* `tells`: the events `Happening.rule` between two states, the one before and the one after a change. Each event is a player, a card and the number of a unit or a cover, or 0. Two equal states must
give no event. The start and the end of a turn do not ask it.
* `touches`: what the step does, for answers and bans. `aims`: the step needs a target.
A function must not read a hidden card for a computer player: in a plan such a card has the number after the last one. -/
structure Custom where
  words : String
  act : Link → CardDuel → CardDuel := fun _ d => d
  met : CardDuel → Side → Nat → Bool := fun _ _ _ => true
  read : CardDuel → Side → Nat → Nat := fun _ _ _ => 0
  pay : CardDuel → Side → Nat → Option CardDuel := fun d _ _ => some d
  scale : CardDuel → Side → Nat → Nat → Nat := fun _ _ _ n => n
  fits : CardDuel → Side → List (Zone × Nat) → Bool := fun _ _ _ => true
  bars : CardDuel → Side → Move → Bool := fun _ _ _ => false
  tells : Cause → CardDuel → CardDuel → List (Side × Nat × Nat) := fun _ _ _ => []
  touches : List Touch := []
  aims : Bool := false
  deriving Inhabited
/-- Functions cannot be printed or compared, so the words, `touches` and `aims` stand for the part. Change the words if you change the function, and then `Brief.version` changes too. -/
instance : Repr Custom := ⟨fun c n => reprPrec (c.words,c.touches,c.aims) n⟩
instance : BEq Custom := ⟨fun a b => a.words == b.words && a.touches == b.touches && a.aims == b.aims⟩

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
  /-- The duel ends without a winner after this many turns of all players together. Raise it for a table of more than two. -/
  turns : Nat := 60
  /-- The turn ends after this many moves, and the duel is marked as `endless`. -/
  moves : Nat := 80
  /-- Units attack or defend, and a player can turn each unit once in a turn. A unit or a spell can lie face down. -/
  poses : Bool := false
  /-- A player chooses the cards for each cost. Otherwise the cards with the lowest `worth` go. -/
  choose : Bool := false
  /-- `Moment.when` and lasting effects work. -/
  watch : Bool := false
  /-- Lasting effects work from the grave, the hand and the exile too. -/
  remote : Bool := false
  /-- Both players can answer in turns until both pass, also to an own card, at the start and at the end of a turn too. Otherwise only the other player answers. The rules need `chain`. -/
  both : Bool := false
  /-- The places of a player on a grid around the point (0,0). The other player sees the grid turned by half. Without them a unit has no place. There are `slots` places. -/
  spots : Array (Int × Int) := #[]
  /-- Places for units of the vault that both players share, and how many of them one player can hold. -/
  shared : Array (Int × Int) := #[]
  held : Nat := 1
  /-- A player chooses the order of own abilities that start by themselves at the same time. First come those of the active player that nobody can refuse, then those of the other player, then
  the others in the same way, and last those that a player can refuse and that start from the hand. Otherwise the order of the zones decides. -/
  order : Bool := false
  /-- A fight has the parts of `Beat`, and players can answer in each of them. The rules need `chain` and `clash`. -/
  beats : Bool := false
  /-- If the units of the other player change after an attack began, its player chooses again: another target, or no attack. -/
  replay : Bool := false
  /-- A turn has the parts of `Stage`. The active player starts the battle with a move of its own and can play cards after it. `phases` is not used. -/
  stages : Bool := false
  /-- A spell or a trap that does not stay lies face up on the table until the chain ends, and then it goes to the grave. It needs a free place. An answer of a spell or a trap from the hand puts the card
  on the table in the same way. Without this rule the card leaves the table before its effect works. The rules need `chain`. -/
  linger : Bool := false
  /-- At the end of its turn a player chooses cards to discard until this number is left. -/
  keep : Option Nat := none
  /-- A player can put only one ability on a chain that starts by itself in the hand and brings its own card into play. -/
  solo : Bool := false
  /-- Spells and traps have places too, and a player chooses them. The place `k` lies in the column of the unit place `k`. The rules need `spots` for each of the `covers`. -/
  lanes : Bool := false
  /-- The fact that a scale compares. -/
  scaled : Nat := 0
  /-- Effects, conditions, costs and numbers that the design writes itself. -/
  customs : Array Custom := #[]
  /-- Mana comes from cards with `Card.yields` on the table, which rest when they give it. The rules choose the cards that pay: first those with few colors, and colors that the hand does not need.
  Set `mana` to zero. -/
  sources : Bool := false
  /-- Cards with `Card.ground` that a player can play in each turn. -/
  sown : Nat := 1
  /-- A player attacks once in a turn with as many units as they like, and the other player blocks. Wounds count, so `clash` must be off. -/
  ranks : Bool := false
  /-- Units get all lost health back when a turn ends. -/
  mends : Bool := false
  /-- One unit of each player stands in front, and `slots` counts it too. Units do not attack. The front unit uses a strike. A player without units loses. Each player begins with units from the hand without a
  cost, and draws the first hand again as long as it has no such unit. The other player then draws one card more. -/
  lead : Bool := false
  /-- Cards that each player lays aside at the start. A player takes one when a unit of the other player falls, and the player who takes the last one wins. The rules need `lead`. -/
  prizes : Nat := 0
  /-- Damage of `Ail.poison` and `Ail.burn` after each turn, and of a unit that hurts itself with `Ail.daze`. -/
  ails : Nat × Nat × Nat := (1,2,3)
  /-- The fact that `Card.weak` reads. -/
  typed : Nat := 0
  /-- Marks that both players have at the start, and marks that only the second player has. -/
  purse : List (Nat × Nat) := []
  secondPurse : List (Nat × Nat) := []
  /-- Both players share one place for a card that stays as `Stay.ground`. -/
  common : Bool := false
  /-- The players at the table. `startTable` sets up a duel of more than two. Each further player gets what the second one gets. -/
  players : Nat := 2
  /-- A number for each player in the order of turns. Players with an equal number win and lose together, and 0 or a missing entry stands for no team. -/
  teams : List Nat := []
  /-- Partners share one life. What one of them loses or gets counts for the team, and the team leaves together. The rules need `teams`. -/
  bond : Bool := false
  /-- Partners take their turns together: all of them draw and wake up, and `Move.yield` gives the word to a partner. They attack and block together. The team of the first player begins, and the
  others follow in the order of their first players. With `lead`, a strike ends the part of one partner. The rules need `teams`. -/
  joint : Bool := false
  /-- Quarter turns to the left of the grid of each player, on one table that all of them share. `[0,1,2,3]` puts four players around the point (0,0), so arrows reach other fields and `shared` lies between
  all players. Without this list, two players sit opposite each other, and at a larger table each grid lies alone. -/
  around : List Nat := []
  deriving Repr, BEq, Inhabited

namespace Rules
variable (r : Rules)

/-- Cards cost mana. -/
def paid : Bool := 0 < r.mana || r.sources

/-- The number of the card with this name. An unknown name gives the number after the last card, and `Deck.issues` reports it. -/
def find (name : String) : Nat := (r.cards.findIdx? (·.name == name)).getD r.cards.size
def nameOf (card : Nat) : String := (r.cards[card]?).elim "?" (·.name)
/-- A list of cards from names with their numbers of copies. -/
def list (l : List (String × Nat)) : List Nat := l.flatMap fun (name,copies) => List.replicate copies (r.find name)
/-- The same rules with a change of the card with this name. An unknown name changes nothing. -/
def alter (name : String) (f : Card → Card) : Rules := {r with cards := r.cards.modify (r.find name) f}
/-- The names of the units of a player. -/
def units (p : Seat) : List String := p.field.map fun b => r.nameOf b.card
end Rules

/-- Units that can attack, with numbers from `first` on. Use them to set up a scene. Each one stands on the next place. -/
def Rules.line (r : Rules) (first : Nat) (cards : List Nat) : List Body :=
  cards.zipIdx.map fun (n,i) => {(r.cards.getD n default).body (first+i) n with ready := true,place := if r.spots.isEmpty then 0 else i}

def seat (d : CardDuel) (s : Side) : Seat := match s.place with | 0 => d.a | 1 => d.b | k+2 => d.more.getD k default
@[inline] def edit (d : CardDuel) (s : Side) (f : Seat → Seat) : CardDuel := match s.place with | 0 => {d with a := f d.a} | 1 => {d with b := f d.b} | k+2 => {d with more := d.more.modify k f}
def over (d : CardDuel) : Bool := d.result.isSome

/-! ## The table -/

/-- All places of the table, also those of players who are out. -/
def width (d : CardDuel) : Nat := 2+d.more.length
/-- All players at the table, from the one who began. A player who is out has no place here. -/
def sides (d : CardDuel) : List Side := if d.more.isEmpty then [0,1] else ((List.range d.width).map Side.mk).filter fun s => !(d.seat s).out
/-- A test for some player, or for all of them. -/
@[inline] def anySeat (d : CardDuel) (f : Seat → Bool) : Bool := f d.a || f d.b || d.more.any f
@[inline] def allSeats (d : CardDuel) (f : Seat → Bool) : Bool := f d.a && f d.b && d.more.all f
/-- Change all players. -/
@[inline] def mapSeats (d : CardDuel) (f : Seat → Seat) : CardDuel := {d with a := f d.a,b := f d.b,more := if d.more.isEmpty then d.more else d.more.map f}

/-! ### Ties. The order of a list never decides. -/

/-- The lot of a thing: a number from the dice of the duel and from the thing itself. Nobody rolls for it, so the dice stay as they are. The larger lot wins a tie. The place of a thing in a list has no
part in it, and another seed gives other lots. -/
def lot [Hashable α] (d : CardDuel) (x : α) : UInt64 := Lab.scramble (d.dice.state + Lab.scramble (hash x + 0x5851F42D4C957F2D))
/-- The thing with the largest lot. -/
def pickOne? [Hashable α] (d : CardDuel) (l : List α) : Option α :=
  (l.foldl (fun (best : Option (UInt64 × α)) x => let n := d.lot x; if best.any (fun y => n ≤ y.1) then best else some (n,x)) none).map (·.2)
/-- Sort by a number, the lowest first. Lots order things with the same number. -/
def sortBy [Hashable α] (d : CardDuel) (w : α → Nat) (l : List α) : List α := l.mergeSort fun x y => w x < w y || (w x == w y && d.lot x ≤ d.lot y)
/-- One of these different things, as a dream expects it of an effect by chance. It reads no dice, so a plan learns nothing about the next roll. The turn and the number of the event change it. -/
def expect? [Hashable α] (d : CardDuel) (l : List α) : Option α :=
  let key := Lab.scramble (.ofNat (1000*d.turn+d.news))
  (l.foldl (fun (best : Option (UInt64 × α)) x => let n := Lab.scramble (key + hash x); if best.any (fun y => n ≤ y.1) then best else some (n,x)) none).map (·.2)
/-- `expect?` for cards. A card with more copies comes more often. -/
def expectCard (d : CardDuel) (l : List Nat) : Nat := ((d.expect? l.mergeSort.zipIdx).map (·.1)).getD 0

def fields (d : CardDuel) : List Body := d.a.field ++ (d.b.field ++ if d.more.isEmpty then [] else d.more.flatMap (·.field))
def allCovers (d : CardDuel) : List Cover := d.a.covers ++ (d.b.covers ++ if d.more.isEmpty then [] else d.more.flatMap (·.covers))
/-- The player so many places after this one, and the places from one player to another. -/
def past (d : CardDuel) (s : Side) (steps : Nat) : Side := if steps = 0 then s else ⟨(s.place+steps) % d.width⟩
def hops (d : CardDuel) (s t : Side) : Nat := if s = t then 0 else (t.place+d.width-s.place) % d.width
/-- The other players at the table, in the order of turns after this one. -/
def after (d : CardDuel) (s : Side) : List Side := if d.more.isEmpty then [⟨1-s.place⟩] else ((List.range (d.width-1)).map fun k => d.past s (k+1)).filter fun t => !(d.seat t).out
/-- All players, beginning with this one. -/
def around (d : CardDuel) (s : Side) : List Side := if d.more.isEmpty || !(d.seat s).out then s :: d.after s else d.after s
/-- Two players of one team, or a player and themselves. -/
def allied (d : CardDuel) (s t : Side) : Bool := s = t || ((d.seat s).team != 0 && (d.seat s).team = (d.seat t).team)
/-- It is the turn of this player, alone or together with the active partner. -/
@[inline] def acts (d : CardDuel) (s : Side) : Bool := s = d.active || (d.joint && d.allied s d.active)
/-- The players who share the turn of the active player, from the first one at the table, and the active player alone without `Rules.joint`. -/
def crew (d : CardDuel) : List Side := if d.joint then d.sides.filter (d.allied d.active ·) else [d.active]
/-- The first player of each team at the table, or each player without a team. Common turns follow this order. -/
def captains (d : CardDuel) : List Side := (d.sides.foldl (fun l s => if l.any (d.allied s ·) then l else s :: l) []).reverse
/-- The captains whose common turns follow the one that goes on, in their order, and last the active team again. -/
def queueUp (d : CardDuel) : List Side :=
  let l := d.captains
  let k := (l.findIdx (d.allied d.active ·))+1
  l.drop k ++ l.take k
/-- The players whose units can block for this player. -/
def shields (d : CardDuel) (t : Side) : List Side := if d.joint then t :: (d.sides.filter fun s => s != t && d.allied s t) else [t]
/-- The opponents of a player, in the order of turns after this player. -/
def foes (d : CardDuel) (s : Side) : List Side := if d.more.isEmpty then [⟨1-s.place⟩] else (d.after s).filter (!d.allied s ·)
/-- The opponent whom a player faces. At a table of two it is the other player. Otherwise it is the one of `Move.face`, or without a choice the active player, or in the own turn the next opponent. -/
def foe (d : CardDuel) (s : Side) : Side :=
  if d.more.isEmpty then ⟨1-s.place⟩ else
  let l := d.foes s
  match (d.seat s).facing with
  | some t => if l.contains t then t else l.headD s
  | none => if l.contains d.active then d.active else l.headD s
/-- The player now faces this opponent. -/
def face (d : CardDuel) (s t : Side) : CardDuel := d.edit s ({· with facing := some t,faced := true})
/-- The player who is attacked. -/
def _root_.Gamelib.CardDuel.Strike.foe (x : Strike) (d : CardDuel) : Side := x.side.getD (d.foe d.active)
def _root_.Gamelib.CardDuel.Fight.foe (x : Fight) (d : CardDuel) : Side := x.side.getD (d.foe d.active)
/-- The turn of the table in which a player is, counted from 1. Turns of players who are out count too. -/
def lap (d : CardDuel) : Nat := (d.turn+d.width-1)/d.width

/-- The player to whom the card of a unit belongs. -/
def owner (d : CardDuel) (s : Side) (b : Body) : Side := d.past s b.stolen

/-! ## Facts, filters and counts -/

def Card.fact? (c : Card) (key : Nat) : Option Int := c.facts.lookup key

/-- A fact of a unit, with what effects lend. -/
def Body.fact? (b : Body) (r : Rules) (key : Nat) : Option Int :=
  ((b.brief.sets.lookup key).or ((r.cards[b.card]?).bind (·.fact? key))).map fun n =>
    if b.lent.facts.isEmpty && b.brief.facts.isEmpty then n else max 1 (n + ((b.lent.facts ++ b.brief.facts).map fun (k,x) => if k = key then x else 0).sum)

def Range.fits (g : Range) (n : Option Int) : Bool := n.any fun n => g.least ≤ n && n ≤ g.most

/-- The parts of a filter that a unit reads from its card. -/
private def Filter.print (f : Filter) (r : Rules) (n : Nat) : Bool :=
  match r.cards[n]? with
  | none => f == {}
  | some c => f.kind.all (· == c.kind) && (f.clan = 0 || f.clan = c.clan) && f.only.all (fun k => k = n || c.also.contains k) &&
      f.most.all (c.cost ≤ ·) && f.weak.all (c.attack ≤ ·) && f.lacks.all (fun g => !(g.least ≤ (c.facts.lookup g.key).getD (g.least-1) && (c.facts.lookup g.key).getD (g.least-1) ≤ g.most)) && (f.either.isEmpty || f.either.contains n || c.also.any f.either.contains) && f.built.all (· != c.recipes.isEmpty)

def Filter.card (f : Filter) (r : Rules) (n : Nat) : Bool :=
  f.wounded != some true && f.words.all (fun t => (r.cards[n]?).any fun c => c.traits.join t == c.traits) &&
  let f := if f.wounded.isNone && f.words.isNone then f else {f with wounded := none,words := none}
  if f.strong.isNone && f.facts.isEmpty then ({f with pose := none,up := false} : Filter).print r n else
  ({f with pose := none,up := false,strong := none,facts := []} : Filter).print r n && (r.cards[n]?).any fun c => f.strong.all (· ≤ c.attack) && f.facts.all fun g => g.fits (c.fact? g.key)

/-- A unit counts with its attack and its facts of this moment. A unit that lies face down shows nothing but its pose. A
trap that became a unit counts as a unit. -/
def Filter.body (f : Filter) (r : Rules) (b : Body) : Bool :=
  f.pose.all (· == b.pose) && f.gear == b.traits.gear && !(f.up && b.pose == .hidden) && f.wounded.all (· == decide (b.health < b.most)) &&
  f.words.all (fun t => b.pose != .hidden && let w := b.words; w.join t == w) &&
  let f := if f.wounded.isNone && f.words.isNone then f else {f with wounded := none,words := none}
  if b.pose == .hidden then ({f with kind := none,pose := none,gear := false} : Filter) == {} else
  ({f with weak := none,strong := none,facts := [],lacks := [],pose := none,up := false,kind := if f.kind == some .unit then none else f.kind} : Filter).print r b.card && f.lacks.all (fun g => !g.fits (b.fact? r g.key)) && f.weak.all (b.force ≤ ·) && f.strong.all (· ≤ b.force) && f.facts.all fun g => g.fits (b.fact? r g.key)

/-- The number of cards in a zone that fit. -/
def Filter.count (f : Filter) (r : Rules) (p : Seat) : Zone → Nat
  | .deck => p.deck.countP (f.card r)
  | .hand => p.hand.countP (f.card r)
  | .field => p.field.countP (f.body r)
  | .set => p.covers.countP fun c => !c.up && f.card r c.card
  | .stand => p.covers.countP fun c => c.up && f.card r c.card
  | .grave => p.grave.countP (f.card r)
  | .vault => p.vault.countP (f.card r)
  | .exile => p.exile.countP (f.card r)

/-- The cards of a zone that have no number on the table. -/
def Seat.pile (p : Seat) : Zone → List Nat
  | .deck => p.deck | .hand => p.hand | .grave => p.grave | .vault => p.vault | .exile => p.exile | .field | .set | .stand => []

/-- The first player of a list for whom the search finds something. -/
private def seek (f : Seat → Option α) : List Seat → Nat → Option (Side × α)
  | [],_ => none
  | p :: l,k => match f p with | some x => some (⟨k⟩,x) | none => seek f l (k+1)
@[inline] def seek? (d : CardDuel) (f : Seat → Option α) : Option (Side × α) :=
  match f d.a with
  | some x => some (0,x)
  | none => match f d.b with
    | some x => some (1,x)
    | none => if d.more.isEmpty then none else seek f d.more 2

def body? (d : CardDuel) (id : Nat) : Option (Side × Body) := d.seek? fun p => p.field.find? (·.id = id)

/-- The players whom `whose` names, seen from the player `s`. -/
def _root_.Gamelib.CardDuel.Whose.sides (w : Whose) (d : CardDuel) (s : Side) : List Side := match w with | .own => [s] | .foe => d.foes s | .rival => [d.foe s] | .both => d.sides

def Need.met (n : Need) (r : Rules) (d : CardDuel) (s : Side) (source : Nat := 0) : Bool :=
  let k := if n.under then (d.body? source).elim 0 fun (_,b) => b.below.countP fun x => n.filter.card r x.2 else match n.whose with
    | .own => n.filter.count r (d.seat s) n.zone
    | w => ((w.sides d s).map fun t => n.filter.count r (d.seat t) n.zone).sum
  let sides := n.whose.sides d s
  n.least ≤ k && k ≤ n.most && n.mine.all (· == d.acts s) && n.stage.all (· == d.stage) && n.chain ≤ d.chain.length &&
    (!n.fewer || sides.all fun t => (d.foes t).any fun u => n.filter.count r (d.seat t) n.zone < n.filter.count r (d.seat u) n.zone) && (!n.behind || sides.all fun t => (d.foes t).any fun u => (d.seat t).life < (d.seat u).life) &&
    n.brought.all (fun f => sides.all fun t => (d.seat t).brought.all (f.card r)) && n.cast ≤ (d.seat s).cast && (!n.fell || d.felled == some d.tick) &&
    n.rule.all (fun k => (r.customs[k]?).any (·.met d s source)) && n.direct.all (fun x => (d.strike.map (·.target)).or (d.fight.map (·.target)) |>.any (·.isNone == x)) && (!n.single || sides.all fun t => let l := (d.seat t).pile n.zone |>.filter (n.filter.card r); l.eraseDups.length = l.length) && (!n.early || (d.moves = 0 && d.stage == .main && d.chain.isEmpty)) && (n.arrivals = 0 || n.arrivals ≤ (sides.map fun t => (d.seat t).landed).sum) && (n.turns ≤ d.lap) && n.front.all (· == (source != 0 && d.anySeat (·.front = source))) &&
    n.life.all fun most => sides.all fun t => (d.seat t).life ≤ most

def ability? (r : Rules) (card k : Nat) : Option Ability := (r.cards[card]?).bind (·.abilities[k]?)

def cover? (d : CardDuel) (id : Nat) : Option (Side × Cover) := d.seek? fun p => p.covers.find? (·.id = id)

/-- Change one unit. If it has gone, nothing happens. -/
def touch (d : CardDuel) (id : Nat) (f : Body → Body) : CardDuel :=
  match d.body? id with
  | none => d
  | some (s,_) => d.edit s fun p => {p with field := p.field.map fun b => if b.id = id then f b else b}

/-- Change one spell or trap on the table. -/
def touchCover (d : CardDuel) (id : Nat) (f : Cover → Cover) : CardDuel :=
  d.mapSeats fun p => {p with covers := p.covers.map fun c => if c.id = id then f c else c}

def marksOf (d : CardDuel) (id key : Nat) : Nat :=
  let marks : List (Nat × Nat) := match d.body? id with | some (_,b) => b.marks | none => (d.cover? id).elim [] fun (_,c) => c.marks
  (marks.lookup key).getD 0

/-- Set the number of marks of a unit or a cover. -/
def setMarks (d : CardDuel) (id key n : Nat) : CardDuel :=
  let f (l : List (Nat × Nat)) := (if n = 0 then [] else [(key,n)]) ++ l.filter (·.1 != key)
  (d.touch id fun b => {b with marks := f b.marks}).touchCover id fun c => {c with marks := f c.marks}

def Count.read (c : Count) (r : Rules) (d : CardDuel) (s : Side) (source : Nat := 0) : Nat := match c with
  | .cast => (d.seat s).cast
  | .units f => f.count r (d.seat s) .field
  | .grave f => f.count r (d.seat s) .grave
  | .zone w z f => ((w.sides d s).map fun p => f.count r (d.seat p) z).sum
  | .marks key => d.marksOf source key
  | .force => (d.body? source).elim 0 (·.2.force)
  | .wall => (d.body? source).elim 0 (·.2.wall)
  | .fact key => ((d.body? source).bind (·.2.fact? r key)).elim 0 (·.toNat)
  | .life w => ((w.sides d s).map fun p => (d.seat p).life).sum
  | .below => (d.body? source).elim 0 (·.2.below.length)
  | .kept | .keptForce | .paid | .bundles _ => 0
  | .fuel => (d.body? source).elim 0 fun (_,b) => (b.below.map fun x => (r.cards[x.2]?).elim 0 fun c => if c.yields.isEmpty then 0 else c.gush).sum
  | .prizes w => ((w.sides d s).map fun p => (d.seat p).prizes.length).sum
  | .taken w => ((w.sides d s).map fun p => r.prizes-(d.seat p).prizes.length).sum
  | .just n => n
  | .short z => let size (p : Seat) : Nat := if z matches .field | .set | .stand then ({} : Filter).count r p z else (p.pile z).length; ((d.foes s).map fun t => size (d.seat t)).foldl max 0 - size (d.seat s)
  | .parts f => (d.body? source).elim 0 fun x => x.2.parts.countP (f.card r)
  | .chain => d.chain.length
  | .health => (d.body? source).elim 0 (·.2.health)
  | .missing w => ((w.sides d s).map fun p => r.life-(d.seat p).life).sum
  | .armor w => ((w.sides d s).map fun p => (d.seat p).armor).sum
  | .event => 0
  | .purse w k => ((w.sides d s).map fun p => ((d.seat p).marks.lookup k).getD 0).sum
  | .rule k => (r.customs[k]?).elim 0 (·.read d s source)

/-! ## Places -/

/-- Turn a point of the grid as the player `s` sees it. The second player sees the grid turned by half, unless `Rules.around` says something else. -/
def _root_.Gamelib.CardDuel.Rules.turned (r : Rules) (s : Side) (x y : Int) : Int × Int :=
  match (if r.around.isEmpty then if s = 1 then 2 else 0 else r.around.getD s.place 0) % 4 with
  | 0 => (x,y) | 1 => (-y,x) | 2 => (-x,-y) | _ => (y,-x)

/-- The point of a place on the grid. The shared places are the same for all players. Without `Rules.around`, each player after the second one has a grid far from all others, so arrows and columns reach
only own cards there. -/
def _root_.Gamelib.CardDuel.Rules.spot (r : Rules) (s : Side) (place : Nat) : Int × Int :=
  match r.spots[place]? with
  | some (x,y) => let (x,y) := r.turned s x y; if r.around.isEmpty && decide (1 < s.place) then (x+1000000*s.place,y) else (x,y)
  | none => r.shared.getD (place-r.spots.size) (0,0)

/-- The points to which the arrows of a unit point. -/
def aimed (r : Rules) (s : Side) (b : Body) : List (Int × Int) :=
  if !b.up then [] else
  let (x,y) := r.spot s b.place
  ((r.cards[b.card]?).elim [] (·.arrows)).map fun (u,v) => let (u,v) := r.turned s u v; (x+u,y+v)

/-- All points to which units of all players point. -/
def arrows (r : Rules) (d : CardDuel) : List (Int × Int) := d.sides.flatMap fun s => (d.seat s).field.flatMap (aimed r s)

/-- The units beside a unit. -/
def beside (r : Rules) (d : CardDuel) (id : Nat) : List Nat := (d.body? id).elim [] fun (s,b) =>
  let l := (d.seat s).field.filter (!·.traits.gear)
  if r.spots.isEmpty then (match l.findIdx? (·.id = id) with
    | some k => ((if k = 0 then [] else (l[k-1]?).toList) ++ (l[k+1]?).toList).map fun (c : Body) => c.id
    | none => []) else
  let (x,y) := r.spot s b.place
  (l.filter fun c => let (u,v) := r.spot s c.place; v = y && (u = x+1 || u+1 = x)).map (·.id)

/-- The column of a spell or a trap on the table. -/
def column? (r : Rules) (d : CardDuel) (id : Nat) : Option Int := if r.lanes then (d.cover? id).map fun (t,c) => (r.spot t c.place).1 else none
/-- `Effect.dull` holds for this column. -/
def dulled (d : CardDuel) (x : Int) : Bool := d.anySeat fun p => p.bans.contains (.column x) || p.always.contains (.column x)

end CardDuel
end Gamelib
