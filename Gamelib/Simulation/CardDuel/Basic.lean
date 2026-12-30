import Gamelib.Simulation.CardDuel.Cards
import Gamelib.Verification.Balance.Lab

/-! The state of a duel between two or more players with own decks: hidden hands, units with a pose and a place, spells and traps on the table, the chain, and what waits for a decision. This file also counts
the cards of a zone, finds free places, works out lasting effects and moves cards between the zones. `CardDuel.Acts` does the effects and the costs.
Two families of rules use one engine. In a queue, effects resolve at once, first in, first out, and nobody answers. In a chain, each effect waits for an answer, and the
last answer resolves first. The engine asks one player at a time for a legal move, so computer players, recordings and proofs use the same rules.
In comments, "the other player" is the opponent whom a player faces, and "both players" are all players at the table. -/

namespace Gamelib

namespace CardDuel

/-- A player by the place at the table, in the order of turns. The place 0 begins. `false` and `true` stand for the first two places, so a duel of two reads `d.seat false` and `d.seat true`. -/
structure Side where
  place : Nat
  deriving DecidableEq, Inhabited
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
  deriving Repr, DecidableEq, Inhabited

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
  deriving Repr, DecidableEq, Inhabited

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

/-! ## Lasting effects -/

/-- A card on the table has a lasting effect that fits, whether it works now or not. With `Rules.remote`, cards of the other zones count too. It is a quick test before `auras`. -/
@[inline] def bears (r : Rules) (d : CardDuel) (ok : Aura → Bool) : Bool :=
  let has (n : Nat) : Bool := match r.cards[n]? with | some c => c.auras.any ok | none => false
  let of_ (p : Seat) : Bool := p.field.any (fun b => has b.face) || p.covers.any (fun c => has c.card) || (r.remote && (p.grave.any has || p.hand.any has || p.exile.any has))
  d.anySeat of_

/-- The lasting effects that work now: the player, the number of the card on the table, the unit that wears it, and the effect. `ok` leaves out effects before their conditions are read. -/
def auras (r : Rules) (d : CardDuel) (ok : Aura → Bool := fun _ => true) : List (Side × Nat × Nat × Aura) :=
  let of_ (s : Side) : List (Side × Nat × Nat × Aura) :=
    let p := d.seat s
    let read (card id host : Nat) (z : Zone) := ((r.cards[card]?).elim [] (·.auras)).filterMap fun x => if x.source == z && ok x && x.needs.all (·.met r d s id) then some (s,id,host,x) else none
    let pile (z : Zone) := (p.pile z).flatMap fun n => read n 0 0 z
    (p.field.flatMap fun b => if b.speaks then read b.face b.id b.id .field else []) ++ (p.covers.flatMap fun c => if c.up && (d.column? r c.id).all (!d.dulled ·) then read c.card c.id c.host .stand else []) ++ if r.remote then pile .grave ++ pile .hand ++ pile .exile else []
  let all := d.sides.flatMap of_
  -- Effects of a named card, or of a kind of card, can be empty.
  let quiet (s : Side) (n : Nat) : Bool := let b := (d.seat s).bans ++ (d.seat s).always; !b.isEmpty && (b.contains (.card n) || b.contains (.hollowCard n) || (r.cards[n]?).any fun c => b.contains (.hollow c.kind))
  let card (s : Side) (id : Nat) : Option Nat := ((d.seat s).field.find? (·.id = id)).elim (((d.seat s).covers.find? (·.id = id)).map (·.card)) (some ·.face)
  let all := if d.allSeats (fun p => p.bans.isEmpty && p.always.isEmpty) then all else all.filter fun (s,id,_,_) => (card s id).all (!quiet s ·)
  if !d.bears r (fun x => x.bans.any (· matches .hollow _)) then all else
  let hush := (d.sides.flatMap fun s => let p := d.seat s
    (p.field.flatMap fun b => if b.speaks then hollows b.face b.id .field s else []) ++ p.covers.flatMap fun c => if c.up then hollows c.card c.id .stand s else [])
  if hush.isEmpty then all else all.filter fun (s,id,_,_) => match (d.seat s).covers.find? (·.id = id) with
    | none => true
    | some c => !hush.any fun (t,by_,w,k) => by_ != id && (w.sides d t).contains s && (r.cards[c.card]?).any (·.kind == k)
where
  /-- The kinds of cards whose effects this card empties: the player, the number on the table, the players and the kind. -/
  hollows (card id : Nat) (z : Zone) (s : Side) : List (Side × Nat × Whose × Kind) := ((r.cards[card]?).elim [] (·.auras)).flatMap fun x =>
    if x.source != z || x.bans.isEmpty || !x.needs.all (·.met r d s id) then [] else x.bans.filterMap fun | .hollow k => some (s,id,x.whose,k) | _ => none

/-- What one lasting effect lends to a unit of the player `t`. -/
private def Aura.gives (x : Aura) (r : Rules) (d : CardDuel) (s : Side) (id host : Nat) (t : Side) (b : Body) : Option Lent :=
  let hit := match x.reach with
    | .self => b.id = id
    | .wearer => b.id = host
    | .others => b.id != id && (x.whose.sides d s).contains t
    | .all => (x.whose.sides d s).contains t
    | .pointed => (d.body? id).any fun (_,c) => (aimed r s c).contains (r.spot t b.place)
    | .beside => (d.beside r id).contains b.id
  if !hit || !x.filter.body r b || (s != t && (b.traits.immune || b.brief.traits.immune)) then none else
  let k : Nat := x.by_.elim 1 fun c => c.read r d s id
  some {attack := x.attack*k,defense := x.defense*k,health := x.health*k,traits := x.traits,facts := x.facts,retreat := x.retreat*k,fuel := x.fuel*k}

/-- Work out the lasting effects again. First come those that silence units, and silent units do not count for the rest. The filters read units without lasting effects, so the order of the cards
does not matter. -/
def refresh (r : Rules) (d : CardDuel) : CardDuel :=
  if !r.watch then d else
  let old := d.anySeat (·.field.any (·.lent != {}))
  let bare := if old then [] else d.auras r
  if bare.isEmpty && !old then d else
  let over_ (d : CardDuel) (f : Side → Body → Body) : CardDuel := {d with a := {d.a with field := d.a.field.map (f 0)},b := {d.b with field := d.b.field.map (f 1)},more := d.more.zipIdx.map fun (p,k) => {p with field := p.field.map (f ⟨k+2⟩)}}
  let clear : CardDuel := if old then over_ d fun _ b => {b with lent := {}} else d
  let sum (e : CardDuel) (l : List (Side × Nat × Nat × Aura)) (t : Side) (b : Body) : Lent := l.foldl (fun n (s,id,host,x) => (x.gives r e s id host t b).elim n n.join) {}
  let first := if old then clear.auras r else bare
  let mute := first.filter fun x => x.2.2.2.traits.mute
  let calm : CardDuel := if mute.isEmpty then clear else over_ clear fun t b => if (sum clear mute t b).traits.mute then {b with lent := {traits := {mute := true}}} else b
  let last := if mute.isEmpty then first else calm.auras r
  let wards := last.filter (·.2.2.2.keeps.any (·.all))
  over_ d fun t b =>
    let base := {b with lent := {}}
    let lent := sum calm (if wards.isEmpty then last else last.filter fun (s,id,_,_) => id = b.id || !(wards.any fun (w,source,host,x) =>
      (x.gives r calm w source host t base).isSome && x.keeps.any fun k => k.all && !k.fight && (k.whose.sides d w).contains s && (((d.body? id).map (·.2.face)).or ((d.cover? id).map (·.2.card))).any (k.filter.card r))) t base
    let lent := if !mute.isEmpty && (calm.body? b.id).any (·.2.lent.traits.mute) then lent.join {traits := {mute := true}} else lent
    let was := b.lent.health
    if lent == b.lent then b else
    {b with lent,most := b.most+lent.health-was,health := if b.health = 0 then 0 else if was ≤ lent.health then b.health+lent.health-was else min b.health (b.most+lent.health-was)}

/-- The player cannot do this now. -/
def barred (r : Rules) (d : CardDuel) (s : Side) (x : Ban) : Bool :=
  (d.seat s).bans.contains x || (d.seat s).always.contains x || (r.watch && d.bears r (·.bans.contains x) && (d.auras r (·.bans.contains x)).any fun (t,_,_,y) => (y.whose.sides d t).contains s)

/-- All bans of this sort that hold for the player now. -/
def bansOf (r : Rules) (d : CardDuel) (s : Side) (ok : Ban → Bool) : List Ban :=
  let p := d.seat s
  (if p.bans.isEmpty && p.always.isEmpty then [] else (p.bans ++ p.always).filter ok) ++
    if r.watch && d.bears r (·.bans.any ok) then (d.auras r (·.bans.any ok)).flatMap fun (t,_,_,x) => if (x.whose.sides d t).contains s then x.bans.filter ok else [] else []

/-- Places that `Ban.fewer` takes from the player. -/
def lessRoom (r : Rules) (d : CardDuel) (s : Side) (units : Bool) : Nat := ((d.bansOf r s fun | .fewer u _ => u == units | _ => false).map fun | .fewer _ n => n | _ => 0).sum

/-- Free places for a unit of a player. `vault` marks a unit that comes from the vault: it can take a shared place, and with `gated` it needs one or an arrow. Without `spots` the answer is `[0]` as
long as there is room. -/
def free (r : Rules) (d : CardDuel) (s : Side) (vault gated : Bool := false) : List Nat :=
  let l := (d.seat s).field.filter (!·.traits.gear)
  let less := d.lessRoom r s true
  if r.spots.isEmpty then (if l.length+less < r.slots then [0] else []) else
  let own := (List.range r.spots.size).filter fun k => !l.any (·.place = k)
  let own := if own.length ≤ less then [] else own
  let own := if vault && gated then let to_ := arrows r d; own.filter fun k => to_.contains (r.spot s k) else own
  if !vault || r.held ≤ l.countP (r.spots.size ≤ ·.place) then own else
  own ++ ((List.range r.shared.size).map (r.spots.size + ·)).filter fun k => !l.any (·.place = k) && !(d.after s).any fun t => (d.seat t).field.any (·.place = k)

/-- A lasting effect with `Aura.keeps` saves this unit: from a fight, or from an effect of the player `by_`. `fits` tests the other unit or the card of the effect. With `all` only
`Keep.all` counts. -/
def kept (r : Rules) (d : CardDuel) (id : Nat) (fight : Bool) (by_ : Side) (fits : Filter → Bool) (all : Bool := false) : Bool :=
  r.watch && d.bears r (!·.keeps.isEmpty) && (d.body? id).any fun (t,b) => (d.auras r (!·.keeps.isEmpty)).any fun (s,source,host,x) =>
    (x.gives r d s source host t b).isSome && x.keeps.any fun k => k.fight == fight && (k.all || !all) && (k.whose.sides d s).contains by_ && fits k.filter

/-- This ban, `differ` or `agree`, leaves no room for the card beside the units of the player. -/
private def Ban.fills (r : Rules) (d : CardDuel) (s : Side) (card : Nat) (x : Ban) : Bool :=
  let other (key : Nat) (ok : Int → Int → Bool) : Bool := ((r.cards[card]?).bind (·.fact? key)).any fun n => (d.seat s).field.any fun b => b.up && (b.fact? r key).any (!ok n ·)
  match x with | .differ key => other key (· != ·) | .agree key => other key (· == ·) | _ => false

/-- The bans `differ` and `agree` leave no room for this unit beside the units of the player. -/
def crowded (r : Rules) (d : CardDuel) (s : Side) (card : Nat) : Bool := (d.bansOf r s (· matches .differ _ | .agree _)).any (·.fills r d s card)

/-- The units among which the bans `differ` and `agree` make the player choose. The list is empty if the limits hold. -/
def surplus (r : Rules) (d : CardDuel) (s : Side) : List Nat :=
  if (d.seat s).field.length < 2 then [] else
  (d.bansOf r s (· matches .differ _ | .agree _)).flatMap fun x =>
    let facts (key : Nat) : List (Nat × Int) := (d.seat s).field.filterMap fun b => if b.up then (b.fact? r key).map (b.id,·) else none
    match x with
    | .differ key => let l := facts key; (l.filter fun x => 1 < l.countP (·.2 = x.2)).map (·.1)
    | .agree key => match facts key with | (id,n) :: l => if l.all (·.2 = n) then [] else id :: l.map (·.1) | [] => []
    | _ => []

/-- Effects and recipes of the player cannot bring this card now. A recipe looks at the units that stay, so `crowd := false` leaves out `crowded`. -/
def shut (r : Rules) (d : CardDuel) (s : Side) (card : Nat) (crowd : Bool := true) : Bool :=
  (d.bansOf r s (· matches .arrive | .bring _ | .more _ | .differ _ | .agree _)).any fun
    | .arrive => true | .bring f => !f.card r card | .more k => k ≤ (d.seat s).brought.length | x => crowd && x.fills r d s card

/-- An effect set the ban `Ban.card` for this card and this player. -/
def outlawed (d : CardDuel) (s : Side) (card : Nat) : Bool := (d.seat s).bans.contains (.card card) || (d.seat s).always.contains (.card card)

/-- An effect of this player and this card does nothing, because a ban empties its name, its kind or something that its text does. `what` is what the text does. -/
def empty (r : Rules) (d : CardDuel) (s : Side) (card : Nat) (what : Unit → List Touch) : Bool :=
  let l := d.bansOf r s (· matches .card _ | .hollowCard _ | .hollow _ | .touch _)
  !l.isEmpty && l.any fun | .card n | .hollowCard n => n = card | .hollow k => (r.cards[card]?).any (·.kind == k) | .touch t => (what ()).contains t | _ => false

/-- The change of the cost that the next copy of this card in the hand has. -/
def costOf (d : CardDuel) (s : Side) (card : Nat) : Option Int :=
  let p := d.seat s
  if p.costs.isEmpty then none else
  let l := (p.costs.filter (·.1 = card)).map (·.2)
  let l := if l.length < p.hand.count card then 0 :: l else l
  l.min?

/-- What a card costs now, with lasting effects that change costs. -/
def price (r : Rules) (d : CardDuel) (s : Side) (card : Nat) : Nat :=
  (r.cards[card]?).elim 0 fun c => if !r.watch || !r.paid then c.cost else
    let p := d.seat s
    let own := (d.costOf s card).getD 0 + ((p.thrift.filter (·.1.card r card)).map (·.2)).sum
    ((d.auras r (·.cost != 0)).foldl (fun (n : Int) (t,id,_,x) => if (x.whose.sides d t).contains s && x.filter.card r card then
      max (n + x.cost*(x.by_.elim 1 fun k => k.read r d t id : Nat)) (min n x.floor) else n) (c.cost+own)).toNat

/-- Remember that an ability with `once` is used. -/
def spend (d : CardDuel) (s : Side) (a : Ability) (key : Nat × Nat) : CardDuel :=
  let d := a.batch.elim d fun k => d.edit s fun p => {p with used := (2000000+k,0) :: p.used}
  if !a.once then d else d.edit s fun p => if a.forever then {p with forever := key :: p.forever} else {p with used := key :: p.used}

/-! ## Moves between the zones -/

/-- Shuffle: no card of the deck has a known place any more. -/
def Seat.stir (p : Seat) : Seat := if p.top.isEmpty && p.bottom.isEmpty then p else {p with top := [],bottom := [],dark := []}

/-- A card leaves its known place in the deck. -/
def Seat.light (p : Seat) (card : Nat) : Seat := if p.dark.isEmpty then p else {p with dark := match p.dark.find? (·.2 = card) with | some x => p.dark.erase x | none => p.dark}

/-- Take a card from the hand, wherever it goes. -/
def Seat.release (p : Seat) (card : Nat) : Seat := {p with hand := p.hand.erase card,seen := p.seen.erase card}

/-- Remember what happened, for cards that listen. -/
@[inline] def note (r : Rules) (d : CardDuel) (what : Happening) (side : Side) (card : Nat) (id : Nat := 0) (size : Nat := 0) : CardDuel :=
  if r.watch then {d with heard := ⟨what,side,card,id,d.tick,size⟩ :: d.heard} else d

/-- Cards of a player go to the grave. A card that effects make vanishes, a unit with a scale from the table goes face up to the vault, and a ban on the grave sends all cards out of the game. -/
def inter (r : Rules) (d : CardDuel) (s : Side) (cards : List Nat) (table : Bool := false) : CardDuel :=
  if cards.isEmpty then d else
  -- A card that effects make leaves the game.
  let cards := if table then cards.filter fun n => (r.cards[n]?).any fun c => 0 < c.copies || c.vault else cards
  let (up,cards) := if table then cards.partition fun n => (r.cards[n]?).any (·.scale.isSome) else ([],cards)
  let d := if up.isEmpty then d else up.foldl (·.note r .stored s ·) (d.edit s fun p => {p with vault := up ++ p.vault,shown := up ++ p.shown})
  let away := if r.watch then d.bansOf r s (· matches .grave | .losing _) else []
  let (lost,cards) := if away.isEmpty then ([],cards) else cards.partition fun n => away.any fun | .losing f => f.card r n | _ => true
  let d := if lost.isEmpty then d else lost.foldl (fun d n => d.note r .exiled s n) (d.edit s fun p => {p with exile := lost ++ p.exile})
  if cards.isEmpty then d else
    let d := d.edit s fun p => {p with grave := cards ++ p.grave,young := cards ++ p.young}
    if r.watch then cards.foldl (fun d n => d.note r .buried s n) d else d

/-- Cards of all players from below a unit go to the grave. -/
def interBelow (r : Rules) (d : CardDuel) (l : List (Side × Nat)) : CardDuel :=
  if l.isEmpty then d else d.sides.foldl (fun d t => d.inter r t ((l.filter (·.1 = t)).map (·.2)) true) d

/-- Cards of a player leave the game. -/
def expel (r : Rules) (d : CardDuel) (s : Side) (cards : List Nat) : CardDuel :=
  let cards := cards.filter fun n => (r.cards[n]?).any fun c => 0 < c.copies || c.vault
  cards.foldl (fun d n => d.note r .exiled s n) (d.edit s fun p => {p with exile := cards ++ p.exile})

/-- Cards of a player go to the hand. A vault card returns to the vault, a card that effects make vanishes, and a full hand sends the card to the grave. With `known` the other player saw the card. -/
def home (r : Rules) (d : CardDuel) (s : Side) (card : Nat) (known : Bool := false) : CardDuel :=
  match r.cards[card]? with
  -- In a dream a card can be unknown, and it still counts as a card.
  | none => if d.dream.isSome then d.edit s fun p => {p with hand := card :: p.hand} else d
  | some c => if c.vault then (d.edit s fun p => {p with vault := card :: p.vault}).note r .stored s card else if c.copies = 0 then d
    else if r.full ≤ (d.seat s).hand.length then d.inter r s [card] else d.edit s fun p => {p with hand := card :: p.hand,seen := if known then card :: p.seen else p.seen}

/-- Put a waiting effect behind the others. -/
def later (d : CardDuel) (l : Link) : CardDuel := {d with waiting := d.waiting ++ [l]}

/-- Let these abilities of a card wait in their order. `source` is the unit. -/
def queue (d : CardDuel) (owner : Side) (card source : Nat) (abilities : List Nat) : CardDuel :=
  abilities.foldl (fun d ability => d.later {owner,card,ability,source}) d

/-- Effects of one card at a moment. -/
def Card.at (c : Card) (m : Moment) : List Nat := (c.abilities.zipIdx.filter fun x => x.1.moment == m && !x.1.dormant).map (·.2)

/-- How often the texts of this unit work at this moment: two times with `Aura.twice`. -/
def echo (r : Rules) (d : CardDuel) (s : Side) (card : Nat) (m : Moment) : Nat :=
  if r.watch && d.bears r (·.twice == some m) && (d.auras r (·.twice == some m)).any fun (t,_,_,x) => (x.whose.sides d t).contains s && x.filter.card r card then 2 else 1

/-- The units of a player, and the spells and traps that stay, hear a moment. An ability from `Effect.bestow` comes after those of all cards on the field. -/
def listen (r : Rules) (d : CardDuel) (s : Side) (m : Moment) (except : Nat := 0) : CardDuel :=
  let d := (d.seat s).field.foldl (init := d) fun d b =>
    if b.id = except || !b.speaks then d else
    match r.cards[b.face]? with
    | none => d
    | some c => if c.abilities.isEmpty then d else d.queue s b.face b.id (c.at m)
  let d := if (d.seat s).field.all (·.gained.isEmpty) then d else (d.seat s).field.foldl (init := d) fun d b =>
    if b.id = except || !b.speaks then d else b.gained.foldl (fun d (c,k) => if (ability? r c k).any (·.moment == m) then d.queue s c b.id [k] else d) d
  (d.seat s).covers.foldl (init := d) fun d c => if !c.up then d else match r.cards[c.card]? with | none => d | some x => d.queue s c.card c.id (x.at m)

/-- Put this unit on the field. Its own text for the arrival waits before the texts of the other units. -/
def enterBody (r : Rules) (d : CardDuel) (s : Side) (c : Card) (body : Body) : CardDuel :=
  let id := body.id
  let d := {d with came := (s,id) :: d.came}.edit s fun p => {p with field := p.field ++ [{body with since := d.turn}],landed := p.landed+1}
  let d := d.note r .arrives s body.card id
  let d := if body.up then (if (c.at .enter).isEmpty then d else (d.echo r s body.card .enter).repeat (fun d => d.queue s body.card id (c.at .enter)) d) else d
  if body.traits.gear then d else d.listen r s .ally id

/-- Put a unit with the number `id` on the field. -/
def enter (r : Rules) (d : CardDuel) (s : Side) (c : Card) (id card : Nat) : CardDuel :=
  let body := c.body id card
  d.enterBody r s c (if r.spots.isEmpty then body else {body with place := ((d.free r s).head?).getD 0})

/-- Units have more than one pose or place, so their player chooses after an arrival. -/
def Rules.lays (r : Rules) : Bool := r.poses || !r.spots.isEmpty

/-- Put a unit on the field. Without a free place it goes to the grave, and a card that is made vanishes. `from_` is the zone that it leaves. A `stolen` unit belongs to the player so many places after `s`.
`poses` limits its poses, and `chooser` picks its place and its pose. -/
def land (r : Rules) (d : CardDuel) (s : Side) (card : Nat) (made : Bool := false) (from_ : Zone := .deck) (stolen : Nat := 0) (poses : List Pose := []) (chooser : Side := s) : CardDuel :=
  match r.cards[card]? with
  | none => d
  | some c =>
    let vault := from_ == .vault
    match d.free r s vault c.gated with
    | place :: _ =>
      if c.kind != .unit then (if made then d else d.inter r (d.past s stolen) [card]) else
      let id := d.fresh
      let d := {d with fresh := id+1,placing := if r.lays then d.placing ++ [({side := chooser,id,vault,poses := if poses.isEmpty then [.attack,.defense] else poses} : Placing)] else d.placing}
      let d := d.edit s fun p => {p with brought := card :: p.brought}
      (d.enterBody r s c {c.body id card with place,stolen,pose := if r.poses then poses.headD .attack else .attack}).note r .brought s card id
    | [] => if made then d else d.inter r (d.past s stolen) [card]

/-- Take a unit from the field without a fall. The cards below it go to the grave. -/
def lift? (r : Rules) (d : CardDuel) (id : Nat) : Option (Side × Body × CardDuel) :=
  (d.body? id).map fun (s,b) =>
    let d := d.edit s fun p => {p with field := p.field.filter (·.id != id)}
    (s,b,(d.note r .leaves s b.card id).interBelow r b.below)

/-- Take a spell or a trap from the table. The answer holds the owner of the card. -/
def unset? (d : CardDuel) (id : Nat) : Option (Side × Cover × CardDuel) :=
  (d.cover? id).map fun (s,c) => (d.past s c.stolen,c,d.edit s fun p => {p with covers := p.covers.filter (·.id != id)})

/-- Move units to the grave together. Their own effects wait first, then those of units that stay. The active player comes first. -/
def remove (r : Rules) (d : CardDuel) (ids : List Nat) : CardDuel :=
  if ids.isEmpty then d else
  (d.around d.active).foldl (init := d) fun d s =>
    let gone := (d.seat s).field.filter fun b => ids.contains b.id
    if gone.isEmpty then d else
    let d := d.edit s fun p => {p with field := p.field.filter fun b => !ids.contains b.id}
    let d := {d with felled := some d.tick}
    let (out,rest) := gone.partition (·.words.lost)
    let d := out.foldl (fun d b => d.expel r (d.owner s b) [b.card]) d
    let d := ((rest.map (·.stolen)).eraseDups.mergeSort).foldl (fun d k => d.inter r (d.past s k) ((rest.filter (·.stolen = k)).map (·.card)) true) d
    let d := gone.foldl (init := d) fun d b => (d.note r .leaves s b.card b.id).interBelow r b.below
    let d := gone.foldl (init := d) fun d b => if b.words.mute then d else let l := (r.cards[b.face]?).elim [] (·.at .leave); if l.isEmpty then d else (d.echo r s b.face .leave).repeat (fun d => d.queue s b.face b.id l) d
    let d := gone.foldl (init := d) fun d b => if b.gained.isEmpty || b.words.mute then d else b.gained.foldl (init := d) fun d (c,k) =>
      if (ability? r c k).any (·.moment == .leave) then d.later {owner := s,card := c,ability := k,source := b.id,kept := [.body b.id],cards := [(b.id,d.owner s b,b.card)]} else d
    gone.foldl (fun d b => if b.traits.gear then d else d.listen r s .fall) d

/-- A unit changes to the field of another player and keeps its owner. -/
def shiftTo (d : CardDuel) (id : Nat) (to_ : Side) (f : Body → Body) : CardDuel := match d.body? id with
  | none => d
  | some (t,b) => (d.edit t fun p => {p with field := p.field.filter (·.id != id)}).edit to_ fun p => {p with field := p.field ++ [f {b with stolen := d.hops to_ (d.owner t b)}]}

/-- A unit goes to the field of its owner. Without a free place it goes to the grave of its owner. A unit of an own card goes to the opponent whom its player faces. -/
def giveBack (r : Rules) (d : CardDuel) (id : Nat) : CardDuel := match d.body? id with
  | none => d
  | some (t,b) =>
    let to_ := if b.stolen = 0 then d.foe t else d.owner t b
    match d.free r to_ with
    | [] => d.remove r [id]
    | place :: _ => d.shiftTo id to_ ({· with place,tie := none})

/-- This player has a card in its zone of `Card.triumph`, and its conditions hold. -/
def triumphs (r : Rules) (d : CardDuel) (s : Side) : Bool :=
  r.cards.any (·.triumph.isSome) && r.cards.zipIdx.any fun (c,n) => c.triumph.any fun (z,needs) => 0 < ({only := some n} : Filter).count r (d.seat s) z && needs.all (·.met r d s)

/-- A player leaves a table that goes on. The own cards leave the game, also those on other fields, and units of other players return to them. Effects of the player on the chain do nothing. -/
def leave (r : Rules) (d : CardDuel) (s : Side) : CardDuel :=
  let guests := (d.seat s).field.filter (·.stolen != 0)
  let d := d.edit s fun p => {p with field := p.field.filter (·.stolen != 0),out := true}
  let d := guests.foldl (fun d b => let o := d.owner s b; if (d.seat o).out then d else d.giveBack r b.id) d
  let lent := (d.seat s).covers.filter (·.stolen != 0)
  let d := lent.foldl (fun d c => let o := d.past s c.stolen; if (d.seat o).out then d else d.edit o fun p => {p with grave := c.card :: p.grave}) d
  let d := d.edit s fun p => {life := 0,out := true,team := p.team,marks := p.marks}
  -- Own cards that lie elsewhere.
  let d := (d.sides).foldl (init := d) fun d t => d.edit t fun p =>
    {p with field := (p.field.filter fun b => d.owner t b != s).map fun b => if b.below.any (·.1 = s) then {b with below := b.below.filter (·.1 != s)} else b
            covers := p.covers.filter fun c => d.past t c.stolen != s,facing := if p.facing = some s then none else p.facing}
  let gone (id : Nat) : Bool := (d.body? id).isNone
  -- In a common turn a partner goes on.
  let heir := if d.joint then d.sides.find? (d.allied s ·) else none
  {d with waiting := d.waiting.filter (·.owner != s),chain := d.chain.map fun l => if l.owner = s then {l with denied := true} else l,came := d.came.filter (!gone ·.2)
          heard := d.heard.filter (·.side != s),placing := d.placing.filter fun x => x.side != s && (!gone x.id || (d.cover? x.id).isSome),forges := d.forges.filter (·.side != s)
          attempt := d.attempt.filter (·.side != s),delayed := d.delayed.filter (·.2.owner != s),opening := d.opening.filter (· != s)
          strike := d.strike.filter fun x => d.active != s && !gone x.attacker && x.target.all (!gone ·) && x.side != some s
          fight := d.fight.filter fun x => d.active != s && !gone x.attacker && x.target.all (!gone ·) && x.side != some s
          war := if d.active = s && !d.joint then none else d.war.map fun w => {w with attackers := w.attackers.filter fun x => !gone x.1 && w.against.lookup x.1 != some s,blocks := w.blocks.filter fun x => !gone x.1,done := w.done.filter (· != s)}
          active := if d.active = s then heir.getD s else d.active,passes := 0,final := d.final || (d.active = s && heir.isNone)}

/-- The players who stay when these ones have no life. One team, or one player, wins. If nobody is left, nobody wins. -/
def fallen (r : Rules) (d : CardDuel) (lost : List Side) : CardDuel :=
  if lost.isEmpty || d.over then d else
  let lost := if r.bond then d.sides.filter fun s => lost.any (d.allied s ·) else lost
  match d.sides.filter (!lost.contains ·) with
  | [] => {d with result := some .tie}
  | s :: l => if l.all (d.allied s ·) then {d with result := some (.won s)} else lost.foldl (·.leave r ·) d

/-- Rules with `bond`: each change of the life of one partner since the last count changes the life of the team. -/
def pool (r : Rules) (d : CardDuel) : CardDuel :=
  if !r.bond || d.allSeats (fun p => p.life = p.pooled) then d else
  d.sides.foldl (init := d) fun e s =>
    let l := d.sides.filter (d.allied s ·)
    let was := (d.seat s).pooled
    let now := (l.foldl (fun (n : Int) t => n + (((d.seat t).life : Int)-was)) was).toNat
    -- Healing of both partners stops at the limit that one of them has.
    let now := if r.clash || r.ranks then now else min now (max r.life was)
    e.edit s fun p => {p with life := now,pooled := now,brink := if now = 0 && 0 < was then was else p.brink}
/-- One player of each team in rules with `bond`, for an effect that sets the life of a player. -/
def heads (r : Rules) (d : CardDuel) (l : List Side) : List Side :=
  if r.bond then (l.foldl (fun out s => if out.any (d.allied s ·) then out else s :: out) []).reverse else l

/-- State-based check: units without health leave together, then cards that no unit wears any more, and a player without life loses. If all have none, nobody wins. Then lasting effects count again. -/
def tidy (r : Rules) (d : CardDuel) : CardDuel :=
  let d := d.pool r
  let dead := d.fields.filterMap fun b => if b.health = 0 then some b.id else none
  let d := d.remove r dead
  let doomed := if d.anySeat (·.covers.any (·.doomed)) then d.allCovers.filterMap fun c => if c.doomed then some c.id else none else []
  let d := doomed.foldl (fun d id => (d.unset? id).elim d fun (s,c,d) => d.inter r s [c.card] true) d
  let d := if d.refused.isEmpty then d else {d with refused := []}
  -- A changed cost belongs to a card of the hand.
  let trim (p : Seat) : Seat := if p.costs.isEmpty then p else
    {p with costs := ((p.costs.mergeSort fun x y => x.2 ≤ y.2).foldl (fun (l : List (Nat × Int)) x => if l.countP (·.1 = x.1) < p.hand.count x.1 then x :: l else l) []).reverse}
  let d := if d.allSeats (·.costs.isEmpty) then d else d.mapSeats trim
  -- A unit whose card on the table has gone falls, or returns to its owner.
  let loose := if d.allSeats (·.field.all (·.tie.isNone)) then [] else d.fields.filterMap fun b => b.tie.bind fun (id,back) => if (d.cover? id).isNone then some (b,back) else none
  let d := if loose.isEmpty then d else
    let (home,fall) := loose.partition (·.2)
    let d := loose.foldl (fun d x => d.touch x.1.id ({· with tie := none})) d
    let d := d.remove r ((fall.filter (!·.1.words.safe)).map (·.1.id))
    home.foldl (fun d x => if x.1.stolen != 0 then d.giveBack r x.1.id else d) d
  -- A new weapon takes the place of the old one.
  let old (p : Seat) : List Nat := let l := (p.field.filter (·.traits.gear)).map (·.id); l.take (l.length-1)
  let d := if d.anySeat (·.field.any (·.traits.gear)) then d.remove r (d.sides.flatMap fun s => old (d.seat s)) else d
  -- With `Rules.ranks`, a card with `Stay.stands` stays without its unit, and another unit can wear it.
  let free : CardDuel → Seat → Seat := fun d p => {p with covers := p.covers.map fun c => if c.host != 0 && (d.body? c.host).isNone && (r.cards[c.card]?).any (fun x => x.stay == .stands && x.kind != .unit) then {c with host := 0} else c}
  let d := if r.ranks && d.anySeat (·.covers.any (·.host != 0)) then d.mapSeats (free d) else d
  let bare := d.allCovers.filterMap fun c => if c.host != 0 && (d.body? c.host).all fun (_,b) => !b.up then some c.id else none
  let d := bare.foldl (fun d id => (d.unset? id).elim d fun (s,c,d) => d.inter r s [c.card] true) d
  if d.result.isSome then d else
  let d := d.fallen r (if d.allSeats (fun p => p.life != 0) then [] else d.sides.filter fun s => (d.seat s).life = 0)
  if d.result.isSome then d
  else if let some s := (d.around d.active).find? (d.triumphs r) then {d with result := some (.won s)}
  else d.refresh r

/-- The player who must send a unit away now, with the units to choose from. The active player comes first. -/
def cull? (r : Rules) (d : CardDuel) : Option (Side × List Nat) :=
  let limits : Ban → Bool := fun | .differ _ | .agree _ => true | _ => false
  let bans (p : Seat) : Bool := (!p.bans.isEmpty && p.bans.any limits) || (!p.always.isEmpty && p.always.any limits)
  if !(d.anySeat bans || (r.watch && d.bears r (·.bans.any limits))) then none else
  (d.around d.active).findSome? fun s => match (d.surplus r s).eraseDups with | [] => none | l => some (s,l)

/-- Damage to a unit. A shield breaks first. -/
def wound (r : Rules) (n : Nat) (venom : Bool) (b : Body) : Body :=
  if n = 0 then b else
  if b.traits.shield then {b with traits := {b.traits with shield := false}} else
  if venom then {b with health := 0} else
  if r.clash then (if b.guards ≤ n && !b.words.safe then {b with health := 0} else b) else {b with health := if b.words.stout then max (min 1 b.health) (b.health-n) else b.health - n}

/-- An effect destroys the unit. -/
def Body.fell (b : Body) : Body := if b.words.safe then b else {b with health := 0}

/-- Damage to a player after `Ban.half`. -/
def halved (r : Rules) (d : CardDuel) (s : Side) (n : Nat) : Nat := if n != 0 && d.barred r s .half then n/2 else n

/-- A player takes damage. The armor goes first. -/
def hit (d : CardDuel) (s : Side) (n : Nat) : CardDuel := d.edit s fun p =>
  let k := min p.armor n
  let n := n-k
  {p with armor := p.armor-k, life := p.life - n,brink := if p.life ≤ n && 0 < p.life then p.life else p.brink}

/-- Give life to a player who still has some. In a clash there is no upper limit, and otherwise the life at the start is the limit. -/
def heal (r : Rules) (d : CardDuel) (s : Side) (n : Nat) : CardDuel :=
  let was := (d.seat s).life
  let d := d.edit s fun p => {p with life := if p.life = 0 then 0 else if r.clash || r.ranks then p.life+n else min (max r.life p.life) (p.life+n)}
  if r.clash || (d.seat s).life ≤ was then d else d.note r .mended s r.cards.size 0 ((d.seat s).life-was)

/-- Take the next card of a deck: a known card on top, then a card by chance, and the known cards at the bottom last. In a dream a card without a known place is unknown: it has the number after the last
card. -/
def next? (r : Rules) (d : CardDuel) (s : Side) : Option (Nat × CardDuel) :=
  let p := d.seat s
  if p.deck.isEmpty then none else
  let d := {d with news := d.news+1}
  let without (c : Nat) : List Nat := if p.deck.contains c then p.deck.erase c else p.deck.eraseIdx 0
  match p.top with
  | c :: rest => some (c,d.edit s fun p => {p with deck := without c,top := rest}.light c)
  | [] =>
    let pool := if p.bottom.isEmpty then p.deck else p.bottom.foldl (·.erase ·) p.deck
    match pool,p.bottom with
    | [],c :: rest => some (c,d.edit s fun p => {p with deck := without c,bottom := rest}.light c)
    | _,_ =>
      let (k,dice) := if d.dream.isSome then (0,d.dice) else d.dice.roll pool.length
      let card := if d.dream.isSome then r.cards.size else pool.getD k 0
      some (card,{d with dice}.edit s fun p => {p with deck := if p.bottom.isEmpty then p.deck.eraseIdx k else p.deck.erase (pool.getD k 0)})

/-- Take cards from the deck. A full hand sends the card to the grave. -/
def draw (r : Rules) (d : CardDuel) (s : Side) : Nat → CardDuel
  | 0 => d
  | n+1 => match d.next? r s with
    | none =>
      let d := if r.dry then d.fallen r [s] else (d.hit s ((d.seat s).tired+1)).edit s fun p => {p with tired := p.tired+1}
      draw r d s n
    | some (card,d) => draw r (if r.full ≤ (d.seat s).hand.length then d.inter r s [card] else (d.edit s fun p => {p with hand := card :: p.hand}).note r .drawn s card) s n

/-- Both players see the first `n` cards of a deck, or only the player `viewer`. A card that both players know stays known. -/
def peek (r : Rules) (d : CardDuel) (s : Side) (n : Nat) (viewer : Option Side := none) : CardDuel :=
  let (l,e) := n.repeat (fun (l,e) => match e.next? r s with | some (c,e) => (c :: l,e) | none => (l,e)) (([] : List Nat),d)
  let old := (d.seat s).top
  let known := old.drop n
  let fresh := l.reverse.drop old.length
  let dark : List (Side × Nat) := match viewer with
    | some v => (d.seat s).dark ++ fresh.map (v,·)
    | none => (l.reverse.take old.length).foldl (fun l c => match l.find? (·.2 = c) with | some x => l.erase x | none => l) (d.seat s).dark
  e.edit s fun p => {p with deck := l ++ p.deck,top := l.reverse ++ known,dark}

/-- Cards go from the top of a deck to its bottom. -/
def sink (r : Rules) (d : CardDuel) (s : Side) (n : Nat) : CardDuel :=
  n.repeat (fun d => (d.next? r s).elim d fun (c,e) => e.edit s fun p => {p with deck := c :: p.deck,bottom := p.bottom ++ [c],dark := (d.seat s).dark}) d

def discard (r : Rules) (d : CardDuel) (s : Side) : Nat → CardDuel
  | 0 => d
  | n+1 =>
    let p := d.seat s
    if p.hand.isEmpty then d else
    let (k,dice) := d.dice.roll p.hand.length
    discard r (({d with dice,news := d.news+1}.edit s fun p => {p with hand := p.hand.eraseIdx k,seen := p.seen.erase (p.hand.getD k 0)}).inter r s [p.hand.getD k 0] |>.note r .discarded s (p.hand.getD k 0)) s n

/-- Cards from the top of the deck go to the grave. -/
def mill (r : Rules) (d : CardDuel) (s : Side) : Nat → CardDuel
  | 0 => d
  | n+1 => (d.next? r s).elim d fun (card,d) => mill r ((d.inter r s [card]).note r .milled s card) s n

/-- Take a card with this number out of a zone of a player. The answer is `none` if it has gone. -/
def pick? (d : CardDuel) (s : Side) (zone : Zone) (card : Nat) : Option CardDuel :=
  if !((d.seat s).pile zone).contains card then none else some <| d.edit s fun p => match zone with
    | .deck => {p with deck := p.deck.erase card,top := p.top.erase card,bottom := if p.top.contains card then p.bottom else p.bottom.erase card}.light card
    | .hand => p.release card
    | .grave => {p with grave := p.grave.erase card,young := if p.young.count card < p.grave.count card then p.young else p.young.erase card}
    | .vault => {p with vault := p.vault.erase card,shown := p.shown.erase card}
    | .exile => {p with exile := p.exile.erase card}
    | .field | .set | .stand => p

end CardDuel
end Gamelib
