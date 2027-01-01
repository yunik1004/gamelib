/-! The cards and the rules of a duel as data. A card has a cost, and each of its abilities has a zone, a moment, conditions, a target and effects. A design names its own facts of a card, such as
an element or a level, its own places on the table, its own ways to bring strong units into play and its lasting effects. `CardDuel.Basic` holds the state, `CardDuel.Acts` says what an effect does,
`CardDuel.Recipes` builds units from other cards, and `CardDuel.Play` holds the course of a duel. -/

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
  /-- Cards beside the deck. Both players know them. An ability or a recipe brings them into play. -/
  | vault
  /-- Face-up cards that support the units: spells and traps that stay. -/
  | stand
  /-- Cards out of the game. Some effects can still reach them. -/
  | exile
  deriving Repr, DecidableEq, Hashable, Inhabited

/-- How a unit lies on the table. Rules without `poses` use `attack` only. A `hidden` unit lies face down and defends. -/
inductive Pose where | attack | defense | hidden
  deriving Repr, DecidableEq, Hashable, Inhabited

/-- Where a spell or a trap goes after its play: to the grave, to a place of its own, onto a unit, or to the one place for the ground of its player. With `secret`
the player pays for it and lays it face down. It then works by itself through abilities with the source `set` and a moment `when` or `brink`, and goes to the grave. A player cannot have the same one twice. -/
inductive Stay where | gone | stands | worn | ground | secret
  deriving Repr, DecidableEq, Inhabited

/-- The card lies on the table as long as its effects work. -/
def Stay.rests : Stay → Bool | .gone | .secret => false | _ => true

/-- The parts of a turn, for rules with `stages`.
* `start`: the draw, and then the effects of the start. With `Rules.both`, players can answer after each of the two.
* `main`: units and cards. `battle`: attacks. `last`: units and cards again. `finish`: the effects of the end. -/
inductive Stage where | start | main | battle | last | finish
  deriving Repr, DecidableEq, Inhabited

/-- The parts of a fight, for rules with `beats`.
* `opening`: the fight begins. `before`: a hidden target has turned up, and nobody counted yet.
* `count`: the last moment before both numbers are compared. Players make only one chain here.
* `after`: the damage is done, and the losers still lie on the table. `closing`: the losers have gone to the grave. -/
inductive Beat where | opening | before | count | after | closing
  deriving Repr, DecidableEq, Inhabited

/-- How long a change holds: until the fight, this turn or the next turn ends, or as long as the unit stays. With `round` it holds until the next turn of the player of the text begins, however many
players sit at the table. With `ends` so many more turns end after this one, and `ends 1` is the same as `next`. -/
inductive Span where | fight | turn | next | stay | round | ends (more : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Lasting words on a unit.
* `guard`: the other player must attack this unit before others.
* `swift`: it can attack in the turn in which it arrives.
* `shield`: the first damage or the first lost clash does nothing.
* `drain`: its damage in an attack heals its owner.
* `venom`: its damage defeats each unit.
* `leap`: it can attack the player past all units.
* `pierce`: more attack than the defense of the target hits the player.
* `double`: it can attack twice in a turn.
* `firm`: a fight does not defeat it.
* `safe`: an effect does not destroy it.
* `veiled`: the other player cannot aim at it.
* `still`: it cannot attack.
* `mute`: its abilities and its lasting effects do not work.
* `whole`: it cannot be a part of a recipe.
* `immune`: effects of the other player do nothing to it.
* `calm`: its player takes no damage from its fights.
* `wide`: it can attack each unit of the other player once in a turn.
* `silent`: the other player cannot answer while it attacks and fights.
* `lost`: it leaves the game when it leaves the field.
* `eager`: its player cannot end the battle, or the turn in rules without `stages`, while it can attack.
* `shy`: nobody can attack it. It still protects its player if `Rules.wall` holds.
* `light`: the damage that it does to a player in a fight is half.
* `rush`: it can attack units, and not the player, in the turn in which it arrives.
* `gear`: a weapon of the player. It takes no place among the units, and nobody attacks it. It can attack at once. Its player takes the damage of the unit that it attacks, and each attack costs it one
health. A new weapon takes the place of the old one. Only a filter with `gear` finds it. The rules cannot have `clash`.
* `lurk`: the other player can neither aim at it nor attack it, until it attacks for the first time.
* `elusive`: no player can aim at it. `stout`: damage leaves it at least one health.
* `mirror`: damage that its player takes from its fights hits the other player too.
* `loyal`: its player keeps control of it. `precious`: it cannot go to pay a cost.
* `rooted`: no effect sends it to another zone. An effect can still destroy it.
The next words need `Rules.ranks`, in which a player attacks with several units at once and the other player blocks. There `leap` is a unit that nobody blocks, `double` strikes with the first units and
again with the others, `pierce` sends the damage that the blockers do not need to the target, and `guard` has no meaning.
* `keen`: it strikes before the others.
* `high`: only units with `high` or `tall` can block it.
* `dread`: one unit alone cannot block it.
* `watchful`: it does not rest when it attacks.
* `meek`: it cannot block.
* `post`: units can attack it in place of its player. It neither attacks nor blocks, and it keeps its wounds. -/
structure Traits where
  guard : Bool := false
  swift : Bool := false
  shield : Bool := false
  drain : Bool := false
  venom : Bool := false
  leap : Bool := false
  pierce : Bool := false
  double : Bool := false
  firm : Bool := false
  safe : Bool := false
  veiled : Bool := false
  still : Bool := false
  mute : Bool := false
  whole : Bool := false
  immune : Bool := false
  calm : Bool := false
  wide : Bool := false
  silent : Bool := false
  lost : Bool := false
  eager : Bool := false
  shy : Bool := false
  light : Bool := false
  rush : Bool := false
  gear : Bool := false
  lurk : Bool := false
  elusive : Bool := false
  stout : Bool := false
  mirror : Bool := false
  loyal : Bool := false
  precious : Bool := false
  rooted : Bool := false
  keen : Bool := false
  high : Bool := false
  tall : Bool := false
  dread : Bool := false
  watchful : Bool := false
  meek : Bool := false
  post : Bool := false
  deriving Repr, DecidableEq, Inhabited

@[inline] def Traits.join (a b : Traits) : Traits :=
  ⟨a.guard || b.guard,a.swift || b.swift,a.shield || b.shield,a.drain || b.drain,a.venom || b.venom,a.leap || b.leap,a.pierce || b.pierce,a.double || b.double,a.firm || b.firm,a.safe || b.safe,
    a.veiled || b.veiled,a.still || b.still,a.mute || b.mute,a.whole || b.whole,a.immune || b.immune,a.calm || b.calm,a.wide || b.wide,a.silent || b.silent,
    a.lost || b.lost,a.eager || b.eager,a.shy || b.shy,a.light || b.light,a.rush || b.rush,a.gear || b.gear,a.lurk || b.lurk,a.elusive || b.elusive,a.stout || b.stout,a.mirror || b.mirror,a.loyal || b.loyal,a.precious || b.precious,a.rooted || b.rooted,
    a.keen || b.keen,a.high || b.high,a.tall || b.tall,a.dread || b.dread,a.watchful || b.watchful,a.meek || b.meek,a.post || b.post⟩
/-- These traits without those of `b`. -/
def Traits.minus (a b : Traits) : Traits :=
  ⟨a.guard && !b.guard,a.swift && !b.swift,a.shield && !b.shield,a.drain && !b.drain,a.venom && !b.venom,a.leap && !b.leap,a.pierce && !b.pierce,a.double && !b.double,a.firm && !b.firm,
    a.safe && !b.safe,a.veiled && !b.veiled,a.still && !b.still,a.mute && !b.mute,a.whole && !b.whole,a.immune && !b.immune,a.calm && !b.calm,a.wide && !b.wide,a.silent && !b.silent,
    a.lost && !b.lost,a.eager && !b.eager,a.shy && !b.shy,a.light && !b.light,a.rush && !b.rush,a.gear && !b.gear,a.lurk && !b.lurk,a.elusive && !b.elusive,a.stout && !b.stout,a.mirror && !b.mirror,a.loyal && !b.loyal,a.precious && !b.precious,a.rooted && !b.rooted,
    a.keen && !b.keen,a.high && !b.high,a.tall && !b.tall,a.dread && !b.dread,a.watchful && !b.watchful,a.meek && !b.meek,a.post && !b.post⟩

/-- A fact with this key that lies between both ends. The design gives the keys and the numbers: a level, an element, a tribe. A card without the fact does not fit. -/
structure Range where
  key : Nat
  least : Int := 0
  most : Int := 1000000
  deriving Repr, DecidableEq, Inhabited

/-- Exactly this number. -/
def Range.is (key : Nat) (n : Int) : Range := ⟨key,n,n⟩

/-- Cards that a cost, a condition or a target accepts. `clan` 0 accepts each clan. `only` names one card, and `either` accepts each card of its list. `most` limits the printed cost, `weak` the
attack from above and `strong` from below. `built` asks for a card with a recipe, or for one without. `facts` must all fit, and none of `lacks` can fit. A card outside the field fits each `pose`. `gear`
asks for a weapon on the field, and without it no weapon fits there. `up` leaves out units that lie face down. `wounded` asks for a unit that has lost health, or for one that has not, and no card outside
the field has. `words` asks for all of these traits, and outside the field for printed ones. -/
structure Filter where
  kind : Option Kind := none
  clan : Nat := 0
  only : Option Nat := none
  most : Option Nat := none
  weak : Option Nat := none
  either : List Nat := []
  strong : Option Nat := none
  built : Option Bool := none
  facts : List Range := []
  pose : Option Pose := none
  lacks : List Range := []
  gear : Bool := false
  up : Bool := false
  wounded : Option Bool := none
  words : Option Traits := none
  deriving Repr, DecidableEq, Inhabited

/-- The players that a text names, seen from the player of the card. `foe` stands for all opponents together, and `both` for all players at the table. `rival` is the one opponent whom the player
faces now. At a table of two, `foe` and `rival` are the same. `CardDuel.foe` says whom a player faces, and `Move.face` changes it. -/
inductive Whose where | own | foe | both | rival
  deriving Repr, DecidableEq, Inhabited

/-- What the text of an effect does, for answers that wait for it. Abilities that follow in the same text count too.
* `deck`: a card leaves a deck, also by a draw. `bring`: a unit comes to the field. `grave`: a card leaves a grave.
* `destroy`, `exile`: a card on the table is destroyed, or a card leaves the game. `deny`: an effect, a spell or an arrival does nothing, or it does something else. -/
inductive Touch where | deck | bring | grave | destroy | exile | deny
  deriving Repr, DecidableEq, Inhabited

/-- What a player can answer. -/
inductive Event where
  /-- A unit arrived. -/
  | arrival
  /-- A unit attacks. -/
  | strike
  /-- An effect waits on the chain. -/
  | link
  /-- An effect of this kind of card waits on the chain. -/
  | linkOf (kind : Kind)
  /-- An effect that waits on the chain aims at a unit of yours that fits. -/
  | linkAt (filter : Filter := {})
  /-- An effect whose text does one of these things waits on the chain. -/
  | linkDoes (what : List Touch)
  /-- An effect that was used in this zone waits on the chain. -/
  | linkFrom (zone : Zone)
  /-- A unit is about to arrive by a play or a recipe. Without an arrival it goes to the grave, and its text for the arrival does not start. -/
  | attempt
  /-- The same, but only for a recipe. -/
  | building
  /-- A fight is at one of the parts in `Ability.beats`. -/
  | fight
  /-- Any moment at which a player can answer, with an own link on the chain too. The active player can also use the ability in the main phase. -/
  | any
  deriving Repr, DecidableEq, Inhabited

/-- What ails the front unit in rules with `lead`. `Rules.ails` holds the numbers. A unit that leaves the front or grows into another card gets well.
* `poison`: damage after each turn. `burn`: damage after each turn, and then a coin can end it.
* `sleep`: it neither uses a strike nor retreats. After each turn a coin can end it.
* `numb`: as `sleep`, until the end of the next turn of its player.
* `daze`: a coin decides before its strike. If it fails, the unit hurts itself.
A unit has only one of the last three at a time, and the newest one counts. -/
inductive Ail where | poison | burn | sleep | numb | daze
  deriving Repr, DecidableEq, Inhabited

/-- Things that a card can wait for with `Moment.when`. -/
inductive Happening where
  /-- A unit arrives in any way, or by a recipe. -/
  | arrives | built
  /-- A unit arrives by an effect or by a recipe, and not by a play from the hand. -/
  | brought
  /-- A unit leaves the field. A card goes to the grave, out of the game or from the deck to the hand by an effect. -/
  | leaves | buried | exiled | found
  /-- A unit turns its face up. -/
  | flips
  /-- A unit attacks, defeats another one in a fight, falls in a fight, or hits the player. -/
  | attacks | slays | slain | scores
  /-- A player uses a spell or a trap, or an ability of a unit. -/
  | casts | acts
  /-- The turn of a player starts or ends. -/
  | dawn | dusk
  /-- The battle of a turn starts or ends, for rules with `stages`. -/
  | battle | truce
  /-- A unit was in a fight that counted. -/
  | fought
  /-- An effect destroys a card on the table. -/
  | broken
  /-- A card goes from the hand, or from the top of the deck, to the grave. -/
  | discarded | milled
  /-- An effect damages this player. -/
  | burned
  /-- A player draws a card. -/
  | drawn
  /-- A unit pays a cost, or it is a part of a recipe. -/
  | offered | melted
  /-- An effect sends a card to the grave without destroying it. -/
  | sent
  /-- A unit leaves the field during an effect of the other player. The rules need `clash`. -/
  | ousted
  /-- A unit loses health by damage of any kind, or a unit or a player gets health back. A filter with a kind leaves the players out. The rules cannot have `clash`. -/
  | hurt | mended
  /-- A card goes to a vault: from the field, a hand, a grave or the exile. -/
  | stored
  /-- The pose of a unit changes, also from face down. A card is put face down on the table, by a play or an effect. -/
  | turns | laid
  /-- A card goes from the table to a hand or a deck. A unit goes to another place by `Effect.shift`. -/
  | returned | moved
  /-- A card with `Card.ground` comes to the table, or in rules with `lead` below a unit. A unit blocks in rules with `ranks`. -/
  | sown | blocks
  /-- An event of the design. `Custom.tells` at this position of `Rules.customs` finds it, or a step of the design tells it with `CardDuel.note`. -/
  | rule (number : Nat)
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
  /-- Only `Effect.next` of another ability of this card starts it. -/
  | follow
  /-- It starts by itself in its zone after something happened to a card of `whose` that fits. With `self` it waits for this card only, also if the card has just left the table. The rules need `watch`. -/
  | when (what : Happening) (self : Bool := true) (whose : Whose := .both) (filter : Filter := {})
  /-- A card of yours on the table would be destroyed: this card, or with `self := false` a unit that fits. Pay the costs of the ability, and the card stays. The effects then work at once and have no
  target. Its player can always refuse. -/
  | instead (self : Bool := true) (filter : Filter := {})
  /-- Damage would take the last life of its player. The ability works by itself, and the player has the life from before this damage. The effects then work at once and have no target. -/
  | brink
  deriving Repr, DecidableEq, Inhabited

inductive Aim where
  | none
  | unit (whose : Whose) (filter : Filter := {})
  /-- A unit or a player. -/
  | any (whose : Whose := .foe)
  /-- A card of a deck, a hand, a grave, a vault or the cards out of the game. -/
  | card (zone : Zone) (filter : Filter := {}) (whose : Whose := .own)
  /-- A face-down card of the other player. With face-up cards on the table it is each spell or trap there. -/
  | cover
  /-- A unit, a spell or a trap on the table. -/
  | thing (whose : Whose := .foe)
  /-- The thing that you answer: the unit that arrived, the attacker or the effect. -/
  | event
  /-- A unit in the attack or the fight of this moment. -/
  | fighter (whose : Whose)
  /-- One of the cards that lie on top of the deck and that both players know, for example after `Effect.peek`. -/
  | top (count : Nat) (filter : Filter := {}) (whose : Whose := .own)
  /-- All targets of the ability that started this one with `next` or `wait` and that are in this zone now. -/
  | kept (zone : Zone)
  /-- All cards of a zone that fit, together, at the moment at which the effect works. Nobody aims, so veiled units are hit too. With `others` the source stays out. -/
  | every (zone : Zone) (filter : Filter := {}) (whose : Whose := .foe) (others : Bool := false)
  /-- As `every`, but without the targets of the ability that started this one. -/
  | rest (zone : Zone) (filter : Filter := {}) (whose : Whose := .foe)
  /-- One target for each of the two. `Effect.on` gives an effect to one of them. -/
  | pair (first second : Aim)
  /-- A player names a card of the game. -/
  | named (filter : Filter := {})
  /-- A card in the same column of the table as this card, for rules with `lanes`. -/
  | lane (whose : Whose := .foe)
  /-- A spell or a trap on the table that fits. The pose `hidden` asks for a face-down card and another pose for a face-up one. A face-down card of the other player fits only a filter without other parts. -/
  | support (whose : Whose := .foe) (filter : Filter := {})
  /-- The card on the table whose effect you answer. `event` is the effect itself. -/
  | origin
  /-- This card on the table. -/
  | this
  /-- Your unit that arrived last, for example by the step before `Effect.next`. -/
  | newest
  /-- All cards among the first ones of your deck whose place both players know, for example the rest after `Effect.peek`. -/
  | tops (count : Nat)
  /-- One of the cards that `Effect.discover` shows. -/
  | offered
  /-- The player chooses among these abilities of the card, together with the target of the chosen one. An ability counts only if its conditions hold and if it has a target. `Effect.chosen` runs it, and
  `Ability.picks` lets the player choose more than one. -/
  | modes (abilities : List Nat)
  /-- The front unit, or one of the units behind it, in rules with `lead`. -/
  | front (whose : Whose := .foe)
  | bench (whose : Whose := .foe) (filter : Filter := {})
  deriving Repr, DecidableEq, Inhabited

/-- A number that the effect reads when it resolves. -/
inductive Count where
  /-- The cards that you played in this turn, with this one. -/
  | cast
  /-- Your units on the field that fit. -/
  | units (filter : Filter := {})
  | grave (filter : Filter := {})
  | zone (whose : Whose) (zone : Zone) (filter : Filter := {})
  /-- The marks with this key on the source. -/
  | marks (key : Nat)
  /-- The attack, the defense or a fact of the targets together. Without a target it is the source. -/
  | force | wall | fact (key : Nat)
  | life (whose : Whose := .own)
  /-- The cards below the source. -/
  | below
  /-- The targets of the ability that started this one, and the attack that they had together when that ability worked. -/
  | kept | keptForce
  /-- The effects on the chain, with this one. -/
  | chain
  /-- A fixed number. -/
  | just (n : Nat)
  /-- The cards that the player paid with `Pay.many`. -/
  | paid
  /-- Each group of this many cards that the player paid, without the rest. -/
  | bundles (of_ : Nat)
  /-- How many more cards the other player has in this zone. -/
  | short (zone : Zone)
  /-- The health of the targets together, or of the source. -/
  | health
  /-- The marks with this key that a player has. -/
  | purse (whose : Whose) (key : Nat)
  /-- The number of the design at this position of `Rules.customs`. -/
  | rule (number : Nat)
  /-- The life that a player has lost since the start, and the armor of a player. -/
  | missing (whose : Whose := .own) | armor (whose : Whose := .own)
  /-- The damage or the healing that started this ability, for the happenings `hurt`, `mended`, `burned` and `scores`. -/
  | event
  /-- The mana that the cards below the targets give together, or those below the source. -/
  | fuel
  /-- The prizes that a player still has to take, and those that a player took. -/
  | prizes (whose : Whose := .own) | taken (whose : Whose := .own)
  /-- The parts of the recipe that brought the source, if they fit. -/
  | parts (filter : Filter := {})
  deriving Repr, DecidableEq, Inhabited

/-- What a player cannot do: bring units by effects and recipes, use abilities from a zone, play a kind of card, attack, or draw by an effect. With `grave`, cards leave the game in place of a way
to the grave. -/
inductive Ban where | arrive | act (zone : Zone) | play (kind : Kind) | strike | draw | grave
  /-- Effects and recipes bring only units that fit. -/
  | bring (only : Filter)
  /-- No answers. -/
  | answer
  /-- No card goes from the deck to the hand by an effect, except by a draw. -/
  | search
  /-- No draw at the start of the turn. -/
  | turnDraw
  /-- Not this card: nobody plays it, and its abilities do nothing. Only `Effect.lock` and `Effect.outlaw` can set this ban. -/
  | card (number : Nat)
  /-- No damage from fights, or from effects. -/
  | fights | burns
  /-- At most this many units in a turn by effects and recipes. -/
  | more (most : Nat)
  /-- Spells and traps in this column of the table do nothing. Only `Effect.dull` can set this ban. -/
  | column (x : Int)
  /-- Texts that do this are not used and do nothing. With `grave` or `exile`, no cost takes a card from the grave or out of the game. -/
  | touch (what : Touch)
  /-- Effects of this kind of card do nothing. Lasting effects of such cards on the table stop too, but not that of the card that sets the ban. -/
  | hollow (kind : Kind)
  /-- The effects of this card do nothing, and a player can still play it. Only `Effect.hollow` can set this ban. -/
  | hollowCard (number : Nat)
  /-- The face-up units of a player all differ in this fact, or all have the same one. The player chooses units that go
  to the grave, one after the other, until the limit holds. A unit without the fact does not count. -/
  | differ (key : Nat) | agree (key : Nat)
  /-- The player takes half of all damage from fights and effects. -/
  | half
  /-- A spell works only from the table, and not in the turn in which it was set. -/
  | slow
  /-- Cards that fit leave the game in place of a way to the grave. -/
  | losing (filter : Filter)
  /-- No card of this kind goes face down. -/
  | set (kind : Kind)
  /-- The player has this many places less for units, or for spells and traps. A card that lies there already stays. -/
  | fewer (units : Bool) (count : Nat)
  /-- The front unit does not change places by a retreat. -/
  | retreat
  /-- `Custom.bars` at this position of `Rules.customs` names moves that the player cannot make. -/
  | rule (number : Nat)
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
  /-- The target card goes to the field of its owner. -/
  | restore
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
  /-- The target leaves the game, or returns to the deck of its owner. A vault card returns to the vault. -/
  | banish | shuffle
  /-- You control the target unit. It goes back to the zones of its owner when it leaves the field, and to the field of its owner after `span`. -/
  | seize (span : Span := .stay)
  | turn (pose : Pose)
  /-- The target card or unit goes below the source. A cost can take it from there. -/
  | tuck
  /-- The source gets marks. The design says what a key means. -/
  | mark (key count : Nat)
  /-- Attack, defense, traits and facts for a time, for the target, or for all units that fit. Without a target the source gets them. -/
  | lend (attack : Int) (defense : Int := 0) (traits : Traits := {}) (facts : List (Nat × Int) := []) (span : Span := .turn)
  | lendAll (whose : Whose) (filter : Filter) (attack : Int) (defense : Int := 0) (traits : Traits := {}) (span : Span := .turn)
  /-- `lend` with these numbers for each counted thing. The count holds for the moment at which the effect works. -/
  | lendBy (count : Count) (attack : Int) (defense : Int := 0) (span : Span := .turn)
  /-- Attack and defense become this part of their numbers of this moment, for a time. `times 0` makes them zero. -/
  | times (num : Nat) (den : Nat := 1) (span : Span := .turn)
  /-- This card goes onto the target unit. It leaves the table with the unit. With `Rules.ranks`, a card with `Stay.stands` stays, and another unit can wear it. -/
  | wear
  /-- You choose a card with a recipe of this key and its parts, and it arrives. Parts without zones of their own come from `zones`. With `whose := .both`, units of the other
  player can be parts too. -/
  | build (key : Nat) (zones : List Zone) (whose : Whose := .own)
  /-- Cards from the top of a deck go to the grave. -/
  | mill (whose : Whose) (n : Nat)
  /-- Players cannot do this until the end of the turn, or of the next one. `stay` holds for the whole duel. -/
  | lock (whose : Whose) (ban : Ban) (span : Span := .turn)
  /-- You play the target unit from your hand at once, also in the turn of the other player. You pay its costs in cards, and the cards with the lowest `worth` go. It takes no normal summon and no mana,
  and `Happening.brought` does not hear it. A text with `Moment.play` does not work. -/
  | enlist
  /-- Then the ability at this position of the same card works, with its own conditions and its own choice at this moment. -/
  | next (ability : Nat)
  /-- All spells and traps on the table go to the grave. -/
  | sweep (whose : Whose)
  /-- As `next`, but at the end of this turn, or of a later one after `turns` more turns of any player. -/
  | wait (ability : Nat) (turns : Nat := 0)
  /-- One of these abilities follows by an equal chance. Two entries are a coin and six a die. -/
  | roll (abilities : List Nat)
  /-- The target effect does nothing. Its source stays. -/
  | quiet
  /-- The target effect does what the ability at this position of this card says, in place of its own text. Its player stays the same. The ability has the moment `follow` and no target. -/
  | twist (ability : Nat)
  /-- The attack ends without a fight. -/
  | halt
  /-- All attacks of this turn end. -/
  | cease
  /-- The attack goes on against the target unit. -/
  | divert
  /-- The target goes to the top or to the bottom of the deck of its owner. Both players know the place. -/
  | stack (top : Bool := true)
  /-- Both players see this many cards on top of a deck. With `secret` only you see them. `Aim.top` can choose one. -/
  | peek (n : Nat) (secret : Bool := false) (whose : Whose := .own)
  /-- This many cards go from the top of your deck to its bottom. -/
  | sink (n : Nat)
  /-- This spell or trap on the table becomes a unit with the numbers of its card. -/
  | rise
  /-- The source unit wears the target card. A lasting effect of the worn card with `Zone.stand` works. -/
  | mount
  /-- The effect works this many times. Numbers that grow, such as damage, cards or life, become so many times as large. -/
  | per (count : Count) (effect : Effect)
  /-- The effect works on the target at this position only. The first one has the position 0. -/
  | on (position : Nat) (effect : Effect)
  /-- This card goes to the field of the other player from the place where it is. You choose its place and its pose. -/
  | visit
  /-- The target unit goes to another free place of its player, and you choose it. The rules need `spots`. Without a target it is the source. -/
  | shift
  /-- The other player gets control of your target unit. -/
  | cede
  /-- The target card goes to your field in one of these poses. -/
  | lay (poses : List Pose)
  /-- The target card goes face up to your spells and traps. A unit can lie there too. -/
  | place
  /-- The target card goes face down to your spells and traps. With `now` it can answer in this turn. -/
  | plant (now : Bool := false)
  /-- The ban `Ban.card` holds for the named cards. -/
  | outlaw (whose : Whose := .both) (span : Span := .turn)
  /-- The ability at this position works for a time, wherever this card is. It has a moment `when` with `self := false`, and the source `deck` keeps it from working by itself. -/
  | vow (ability : Nat) (span : Span := .turn)
  /-- The target has these facts for a time in place of its own ones. Without a target it is the source. -/
  | become (facts : List (Nat × Int)) (span : Span := .turn)
  /-- The source has the abilities and lasting effects of the target for a time. -/
  | copy (span : Span := .turn)
  /-- The target unit becomes this card, and its old card vanishes. -/
  | morph (card : Nat)
  /-- The target gets marks. -/
  | markOn (key count : Nat)
  /-- The target unit can attack again in this turn. Without a target it is the source. -/
  | ready
  /-- Spells and traps in the column of this spell or trap do nothing, for both players. Rules with `lanes` have columns, and a spell that leaves at once has none. -/
  | dull (span : Span := .turn)
  /-- You have one more turn after this one. -/
  | again
  /-- Both players know the target cards of a hand. -/
  | show
  /-- Players lose half of their life. -/
  | halve (whose : Whose)
  /-- A new unit whose attack and defense are this number. -/
  | model (card : Nat) (count : Count)
  /-- The other player does this step as the player of the text: the units arrive there, and that player draws, chooses or discards. -/
  | theirs (effect : Effect)
  /-- The effect works once against each opponent, one after the other in the order of turns. Each time the player faces this opponent, so `burn`, `drop` or `theirs` reach all of them. -/
  | each (effect : Effect)
  /-- The abilities that `Aim.modes` chose work now. -/
  | chosen
  /-- The target card leaves the game face down. Nothing reaches it again. -/
  | vanish
  /-- The target card of a hand is discarded. `bury` sends it to the grave without a discard. -/
  | shed
  /-- This spell or trap on the table and the target unit belong together. If the unit goes, this card goes too. If this card goes, the unit falls, or with `back` it returns to its owner. -/
  | bind (back : Bool := false)
  /-- The attack of the target becomes this number for a time. With `health` its health becomes this number for good. Without a target it is the source. -/
  | equal (count : Count) (health : Bool := false) (span : Span := .turn)
  /-- This many different cards that fit come by chance from all cards of the game, or with `own` from this zone of the player. Then the ability at
  this position works, and its aim is `Aim.offered`. -/
  | discover (count : Nat) (filter : Filter) (ability : Nat) (own : Option Zone := none)
  /-- The target cards of a hand cost this much more, or less, as long as they are in the hand. Of equal cards the cheapest one is played first. -/
  | price (n : Int)
  /-- The next card of this turn that fits and that the player plays from the hand costs this much more, or less. -/
  | thrift (filter : Filter) (n : Int)
  /-- Players have this life now. -/
  | fix (whose : Whose) (life : Nat)
  /-- So many times 1 damage, each to one unit or player by chance. A unit without health is hit no more. `Aura.power` adds to the number. -/
  | split (n : Nat) (whose : Whose := .foe)
  /-- The spell of the other player that waits does nothing. It is for a moment `when` with `Happening.casts` in rules without a chain. -/
  | counter
  /-- The target unit or player gets health back, up to its limit. -/
  | mend (n : Nat)
  /-- You get armor. It takes damage before your life, and it has no limit. -/
  | armor (n : Nat)
  /-- Damage to all units and players of `whose` that are not targets. -/
  | splash (whose : Whose) (n : Nat)
  /-- The effect works on the units beside the target, or beside the source without a target. Units are neighbors if their places touch in a row, and without `Rules.spots` in the order in which they stand. -/
  | flank (effect : Effect)
  /-- The target loses its abilities, its lasting effects, its traits and all changes. What it gets later works. Without a target it is the source. -/
  | blank
  /-- The target loses these traits, printed or not. A lasting effect gives them back. Without a target it is the source. -/
  | unlearn (traits : Traits)
  /-- The target gets the ability at this position of this card, for as long as it stays. Its source is `field`. In an ability with the moment `leave`, `Aim.kept` finds the unit that fell. -/
  | bestow (ability : Nat)
  /-- The most mana grows or falls by this number, and new mana comes in the next turn. -/
  | crystals (n : Int)
  /-- Attack and health of the target change their places, and in rules with `clash` attack and defense. Without a target it is the source. -/
  | invert
  /-- The source becomes a copy of the target unit with all its changes. It keeps its place. -/
  | mimic
  /-- You get marks of your own, such as energy or souls. The design says what a key means. `Pay.spend` takes them. -/
  | gain (key count : Nat)
  /-- The spell of the other player that waits and that aims at one unit aims at the target unit now. It is for a moment `when` with `Happening.casts` in rules without a chain. -/
  | lure
  /-- The step of the design at this position of `Rules.customs`. -/
  | rule (number : Nat)
  /-- A new copy of the target card for your hand, your field or your deck. -/
  | clone (to : Zone := .hand)
  /-- You have less mana in your next turn. -/
  | owe (n : Nat)
  /-- The ban `Ban.hollowCard` holds for the named cards. -/
  | hollow (whose : Whose := .both) (span : Span := .turn)
  /-- In rules with `sources`, you get one mana of each of these colors until the turn ends. -/
  | brew (colors : List Nat)
  /-- More or less attack and health until the turn ends. A unit whose health falls to zero dies at once. -/
  | swell (attack : Int) (health : Int)
  /-- The target rests: it neither attacks nor blocks nor gives mana before the next turn of its player. -/
  | tire
  /-- Damage of the source in rules with `lead`, to the target or without one to the front unit of the other player. The attack of the source adds to it. Then `Card.weak` of the target changes it, and the
  defense of the target takes away from it. -/
  | smite (n : Nat)
  /-- The target gets this ail, or it loses all of them. -/
  | ail (what : Ail)
  | cure
  /-- The target becomes the front unit of its player. -/
  | lead
  /-- Cards with `Card.yields` below the target, or below the source without a target, go to the grave. -/
  | unload (n : Nat)
  /-- For a pair of targets: the first one, a card, goes below the unit that is the second one. -/
  | feed
  /-- For a pair of units: so many cards with `Card.yields` go from below the first one to the second one. -/
  | flow (n : Nat)
  /-- For a pair of targets: the first one, a card of your hand, grows onto the second one, also if a card between both in the line of `Card.base` is missing. The other rules of a growth hold. -/
  | raise
  /-- You take so many of your prizes. -/
  | claim (n : Nat)
  /-- Two units damage each other with their attack: a pair of targets, or the source and one target. -/
  | brawl
  /-- You can play so many cards with `Card.ground` more in this turn. -/
  | sow (n : Nat)
  /-- Throw this many coins, or with 0 coins until the first one fails. The ability goes on, and `Count.paid` reads the number of heads. -/
  | toss (coins : Nat) (ability : Nat)
  | win
  deriving Repr, DecidableEq, Inhabited

/-- A cost. The rules take the card with the lowest `worth` first, then the oldest. -/
inductive Pay where
  | mana (n : Nat)
  | life (n : Nat)
  /-- Send cards from the field, the hand or the grave to the grave. Cards that are in the grave leave the game. The card itself does not count. -/
  | use (zone : Zone) (count : Nat) (filter : Filter := {})
  /-- This card goes to the grave. If it is there, it leaves the game. -/
  | self
  /-- These cards leave the game. -/
  | banish (zone : Zone) (count : Nat) (filter : Filter := {})
  /-- Cards below this unit go to the grave. -/
  | detach (count : Nat)
  /-- Marks of this card. -/
  | unmark (key count : Nat)
  /-- Half of the life. -/
  | half
  /-- This many cards from the top of the deck go to the grave. With `lost` they leave the game face down, and nothing reaches them again. -/
  | top (count : Nat) (lost : Bool := false)
  /-- The other player sees these cards of your hand. -/
  | show (count : Nat) (filter : Filter := {})
  /-- These cards return to the deck, or to the vault. -/
  | deck (zone : Zone) (count : Nat) (filter : Filter := {})
  /-- Units of the other player go to the grave. -/
  | prey (count : Nat) (filter : Filter := {})
  /-- As `use`, but the player chooses how many cards. `Count.paid` reads the number. An ability that starts by itself takes the least number. -/
  | many (zone : Zone) (least most : Nat) (filter : Filter := {})
  /-- These cards leave the game face down. -/
  | vanish (zone : Zone) (count : Nat) (filter : Filter := {})
  /-- Cards leave the game face down from a zone without a place on the table. The player chooses the number from `least` to `most` in steps of `step`, and `Count.paid` reads it. Chance chooses the
  cards. With `chance := false` the player chooses them. -/
  | lot (zone : Zone) (least most step : Nat) (chance : Bool := true)
  /-- This unit loses this much attack for good. It must have that much. -/
  | force (n : Nat)
  /-- As `use`, but the cards must have facts with this key that add up to a number from `least` to `most`. A card without the fact counts 1, so a card can also stand for two tributes. No card of the set is
  superfluous. At most 200 sets are offered. `Count.paid` reads the number of cards. -/
  | total (zone : Zone) (key least most : Nat) (filter : Filter := {})
  /-- One normal summon of this turn. -/
  | summon
  /-- Marks of the player. -/
  | spend (key count : Nat)
  /-- This card rests. A unit cannot do it in the turn of its arrival, except with `swift`. -/
  | tap
  /-- Mana in rules with `sources`: `n` in all, and of these so many of each color. -/
  | tint (n : Nat) (colors : List (Nat × Nat))
  /-- As much mana as the player likes. `Count.paid` reads the number. -/
  | surge (least most : Nat)
  /-- Cards with `Card.yields` below this unit go to the grave, until they stand for `n` and for so many of each color. -/
  | unload (n : Nat) (colors : List (Nat × Nat) := [])
  /-- This unit loses health. It must have that much. -/
  | wound (n : Nat)
  /-- The cost of the design at this position of `Rules.customs`. -/
  | rule (number : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A condition: the number of cards that fit lies between both ends. `least` is a number of cards, and `most` too. The card itself counts. -/
structure Need where
  whose : Whose := .own
  zone : Zone := .field
  filter : Filter := {}
  least : Nat := 0
  most : Nat := 100
  /-- The player has at most this life. -/
  life : Option Nat := none
  /-- It is the turn of the owner of the ability, or it is not. -/
  mine : Option Bool := none
  /-- The part of the turn, for rules with `stages`. -/
  stage : Option Stage := none
  /-- At least this many effects wait on the chain. -/
  chain : Nat := 0
  /-- The player has fewer fitting cards in the zone than the other one, or less life. -/
  fewer : Bool := false
  behind : Bool := false
  /-- All units that effects and recipes brought to this player in this turn fit. -/
  brought : Option Filter := none
  /-- At least this many units arrived for this player in this turn in any way. -/
  arrivals : Nat := 0
  /-- The player of the ability played at least this many cards in this turn before the use. -/
  cast : Nat := 0
  /-- It is the main phase, and the active player has not made a move in this turn. -/
  early : Bool := false
  /-- No two of the fitting cards in the zone are the same card. -/
  single : Bool := false
  /-- An attack goes on against the player, or against a unit. -/
  direct : Option Bool := none
  /-- Count the cards below the source of the ability, and not those of the zone. -/
  under : Bool := false
  /-- The condition of the design at this position of `Rules.customs` holds. -/
  rule : Option Nat := none
  /-- The player is at least in this own turn, counted from 1. -/
  turns : Nat := 0
  /-- The source is the front unit, or it is not. -/
  front : Option Bool := none
  /-- A unit fell after the last step of an effect, for example the step before `Effect.next`. -/
  fell : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- `source` is the zone in which the ability works. With `once`, all copies of the card can use it only one time in each turn.
* `picks`: the least and the most targets.
* `even`: with `picks`, the number of targets is the sum of the first counts minus the sum of the second ones. If it is zero, the ability has no target. If fewer cards fit, all of them are targets.
* `late`: the player chooses the target when the effect works. The other player answers without knowing it.
* `may`: a player can refuse an ability that starts by itself.
* `each`: the limit of `once` counts for each unit alone.
* `share`: abilities of a card with the same number share the limit of `once`. With `each` too, they share it on each unit alone.
* `speed`: an answer must have at least the speed of the last link. An answer has 2, and other abilities have 1.
* `beats`: the parts of a fight in which an answer works. In rules with `beats`, an answer without this list does not work inside a fight.
* `forever`: with `once`, the limit counts for the whole duel.
* `lone`: it cannot be two times on one chain.
* `hush`: the other player cannot answer it.
* `other`: the other player chooses the target, and with `may` also refuses.
* `prompt`: an ability that starts by itself is lost if something else happened after its event, such as the next step of the same text or an earlier link of the chain.
* `hasty`: a set card can use it in the turn in which it was set.
* `aged`: in the grave, it does not work in the turn in which the card went there.
* `sure`: nothing can cancel it or give it another text. A ban can still empty it.
* `proven`: its conditions must hold again when the effect works. Otherwise it does nothing.
* `dormant`: it works only on a unit to which `Effect.bestow` gave it, for example after a second summon.
* `blind`: chance chooses the targets when the effect works. It takes the most targets of `picks`, or all if there are fewer.
* `batch`: a player can use only one ability with this number in a turn, whatever card it is on.
* `strike`: only the front unit uses it, at a time at which units can attack, and it ends the turn. The rules need `lead`.
* `fuel`: the cards with `Card.yields` below the unit give at least so many of each color. The color 0 stands for any. They stay below it. -/
structure Ability where
  moment : Moment
  source : Zone := .field
  needs : List Need := []
  pays : List Pay := []
  aim : Aim := .none
  does : List Effect
  once : Bool := false
  picks : Nat × Nat := (1,1)
  even : Option (List Count × List Count) := none
  late : Bool := false
  may : Bool := false
  each : Bool := false
  share : Option Nat := none
  speed : Option Nat := none
  beats : List Beat := []
  forever : Bool := false
  lone : Bool := false
  hush : Bool := false
  other : Bool := false
  prompt : Bool := false
  hasty : Bool := false
  aged : Bool := false
  blind : Bool := false
  sure : Bool := false
  proven : Bool := false
  dormant : Bool := false
  batch : Option Nat := none
  strike : Bool := false
  fuel : List (Nat × Nat) := []
  deriving Repr, DecidableEq, Inhabited

/-- What a card does when a player plays it from the hand. -/
def Ability.onPlay (does : List Effect) (aim : Aim := .none) : Ability := {moment := .play,source := .hand,aim,does}

/-- What cannot destroy a unit. With `fight` it is a fight against a unit that fits, and otherwise an effect of a card that fits. The unit in the fight, or the card of the effect, belongs to a player of
`whose`, seen from the card with the lasting effect. Damage counts only in rules with a clash, because it defeats units there. With `all`, such an effect does nothing at all to the unit, and neither does a
lasting effect of such a card on the table. -/
structure Keep where
  fight : Bool := false
  whose : Whose := .both
  filter : Filter := {}
  all : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Whom a lasting effect reaches: all units that fit, the others, the source, the unit that wears it, the units to which its arrows point, or the units
beside it, as in `Effect.flank`. -/
inductive Reach where | all | others | self | wearer | pointed | beside
  deriving Repr, DecidableEq, Inhabited

/-- A lasting effect. It works as long as the card is face up in its zone and the conditions hold. With `Rules.remote` the zone can also be the grave, the hand or the exile. With `by_` the numbers count once for each
thing. `bans` hold for the players of `whose`. `cost` changes the mana cost of cards that fit in the hands of these players. `power` adds to
each damage by an effect of a card that fits, for these players. `cost` does not lower a cost below `floor`. `retreat` and `fuel` change what the units that it reaches
pay for a retreat, and how many cards of any color their strikes need. With `twice`, texts of units that fit work two times at this moment, which is `play`, `enter` or
`leave`. The rules need `watch`. -/
structure Aura where
  source : Zone := .field
  needs : List Need := []
  reach : Reach := .self
  whose : Whose := .own
  filter : Filter := {}
  attack : Int := 0
  defense : Int := 0
  /-- More health. Rules with a clash do not use it. -/
  health : Nat := 0
  by_ : Option Count := none
  traits : Traits := {}
  facts : List (Nat × Int) := []
  bans : List Ban := []
  /-- The units that this effect reaches cannot be destroyed in these ways. -/
  keeps : List Keep := []
  cost : Int := 0
  power : Int := 0
  floor : Nat := 0
  retreat : Int := 0
  fuel : Int := 0
  twice : Option Moment := none
  /-- Spells and traps that fit can answer from the hands of these players, as if they lay face down since an earlier turn. -/
  opens : Bool := false
  /-- `Custom.scale` at this position of `Rules.customs` changes damage and healing. -/
  rule : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- Cards that a recipe needs. Without zones they come from the field, or from the zones of the effect that builds. -/
structure Part where
  filter : Filter := {}
  least : Nat := 1
  most : Nat := 1
  zones : List Zone := []
  /-- Whose units on the field can be this part. Cards of other zones are always your own. -/
  whose : Whose := .own
  deriving Repr, DecidableEq, Inhabited

/-- What the parts of a recipe add up to: their number, a fact of each, or for each part 1 or its fact as the player likes. -/
inductive Tally where | count | sum (key : Nat) | either (key : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Where the parts go. -/
inductive Fate where | grave | below | exile | deck
  deriving Repr, DecidableEq, Inhabited

/-- One way to bring this card into play from `source` with other cards.
* `key` 0: the player builds in the main phase. Another key waits for `Effect.build`.
* `tally` of all parts lies between `least` and `most`.
* `same`: all parts have an equal fact with this key.
* `apart`: no two parts are the same card.
* `rule`: `Custom.fits` at this position of `Rules.customs` accepts the parts.
* `heap`: with the fate `below`, the cards below a part go along with it. Otherwise they go to the grave. -/
structure Recipe where
  parts : List Part
  source : Zone := .vault
  key : Nat := 0
  tally : Tally := .count
  least : Int := 0
  most : Int := 1000000
  same : Option Nat := none
  fate : Fate := .grave
  needs : List Need := []
  once : Bool := false
  heap : Bool := false
  apart : Bool := false
  rule : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- `pays` are additional costs to play the card from the hand. With `plain := false` only an ability brings the card into play. `copies` is the most in one deck, and a card with 0 is made
by effects only. `rank` is a rarity and `wave` the release. `worth` guides the choice of cards for a cost.
* `facts`: numbers with a key that the design names.
* `arrows`: steps to the places to which the unit points, seen from its player. `(0,1)` is the place in front.
* `gated`: the unit from the vault needs a shared place or a place to which an arrow points.
* `scale`: a unit that can also stand as a spell. Two of them let units arrive together if their fact `Rules.scaled` lies between both scales.
* `also`: the card counts as these cards too, wherever a filter names one.
* `sure`: nothing can stop its arrival by a play or a recipe. `hushed`: the other player cannot answer its arrival with `Event.arrival`.
* `joins`: the card can be a part only of a recipe for a card that fits.
* `hues`: so much of the cost must have these colors, in rules with `sources`. `yields`: the card gives one mana of one of these colors each turn, and then it rests. `gush`: so many in place of one.
* `ground`: a card with `yields` that costs nothing and that nobody can answer. `Rules.sown` limits these cards in each turn. With `Rules.lead` it goes below a unit of the player and gives its colors there
to `Ability.fuel`.
* `base`: the unit comes only onto a unit of this card, which must stand there since an earlier turn. The old card goes below it. Lost health, marks and cards below the unit stay.
* `weak`: damage by `Effect.smite` from a unit whose fact `Rules.typed` has the first number counts so many times, and then the last number is added.
* `retreat`: what the front unit pays with the cards below it to change places. `prize`: so many prizes go to the other player when the unit falls.
* `triumph`: its player wins at once if the card lies in this zone and the conditions hold. -/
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
  defense : Nat := 0
  facts : List (Nat × Int) := []
  stay : Stay := .gone
  auras : List Aura := []
  recipes : List Recipe := []
  arrows : List (Int × Int) := []
  gated : Bool := false
  scale : Option Nat := none
  also : List Nat := []
  triumph : Option (Zone × List Need) := none
  joins : Option Filter := none
  sure : Bool := false
  hushed : Bool := false
  hues : List (Nat × Nat) := []
  yields : List Nat := []
  gush : Nat := 1
  ground : Bool := false
  base : Option Nat := none
  weak : List (Int × Nat × Int) := []
  retreat : Nat := 0
  prize : Nat := 1
  deriving Repr, DecidableEq, Inhabited

end CardDuel
end Gamelib
