import Gamelib.Verification.Balance.Lab

/-! Play duels of two players with own decks, hidden hands, units, spells and answers. Cards are data: a cost, a zone, a moment, conditions, a target and effects.
Two families of rules use one engine. In a queue, effects resolve at once, first in, first out, and nobody answers. In a chain, each effect waits for an answer, and the
last answer resolves first. The engine asks one player at a time for a legal move, so computer players, recordings and proofs use the same rules. -/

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

/-- Cards that a cost, a condition or a target accepts. `clan` 0 accepts each clan. `only` names one card, and `either` accepts each card of its list. `most` limits the printed cost and `weak` the attack. -/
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

structure Body where
  id : Nat
  card : Nat
  attack : Nat
  health : Nat
  most : Nat
  traits : Traits := {}
  ready : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- A face-down card and the turn in which it was set. -/
structure Cover where
  id : Nat
  card : Nat
  turn : Nat
  deriving Repr, DecidableEq, Inhabited

inductive Target where
  | none
  | body (id : Nat)
  | player (side : Bool)
  /-- A card number in the zone that the aim names. -/
  | card (number : Nat)
  | cover (id : Nat)
  /-- The position on the chain, counted from its start. -/
  | link (position : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- One player. The deck has no order, and each draw takes one of its cards by chance. -/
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
  deriving Repr, DecidableEq, Inhabited

/-- An effect that waits. `source` is the unit or the cover. `target` is empty until its owner chooses. -/
structure Link where
  owner : Bool
  card : Nat
  ability : Nat
  source : Nat := 0
  target : Option Target := none
  denied : Bool := false
  deriving Repr, DecidableEq, Inhabited

structure Strike where
  attacker : Nat
  target : Option Nat
  /-- The other player had the chance to answer. -/
  asked : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- One turn in the record. `answers` counts the answers of the other player and `chances` the moments with a legal answer. `lead` compares life, units and cards of both players: a positive
number favors the player who began. -/
structure Turn where
  side : Bool
  moves : Nat
  answers : Nat := 0
  chances : Nat := 0
  life : Nat × Nat
  lead : Int := 0
  deriving Repr, DecidableEq, Inhabited

inductive Result where
  | won (side : Bool)
  | tie
  deriving Repr, DecidableEq, Inhabited

inductive Move where
  /-- Play a card from the hand. -/
  | play (card : Nat) (target : Target := .none)
  /-- Put a card face down. -/
  | cover (card : Nat)
  /-- Use an ability. `source` is the unit, the cover or the card number, as `zone` asks. -/
  | use (zone : Zone) (source card ability : Nat) (target : Target := .none)
  | attack (attacker : Nat) (target : Option Nat)
  /-- Choose the target of a waiting effect. -/
  | aim (target : Target)
  /-- End the turn, or give no answer. -/
  | pass
  deriving Repr, DecidableEq, Inhabited

end CardDuel

open CardDuel in
/-- The state of a duel. The side `false` begins. -/
structure CardDuel where
  a : Seat
  b : Seat
  active : Bool := false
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
  came : List (Bool × Nat) := []
  strike : Option Strike := none
  /-- The first waiting effect needs a target from its owner. -/
  choosing : Bool := false
  /-- This player can answer now. -/
  window : Option Bool := none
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
  /-- Counts events that a player cannot foresee: draws, random losses and answers. -/
  news : Nat := 0
  /-- This player thinks ahead. Draws give an unknown card, and the other player does not answer. -/
  dream : Option Bool := none
  log : List Turn := []
  deriving Repr, DecidableEq, Inhabited

namespace CardDuel

def seat (d : CardDuel) (s : Bool) : Seat := if s then d.b else d.a
@[inline] def edit (d : CardDuel) (s : Bool) (f : Seat → Seat) : CardDuel := if s then {d with b := f d.b} else {d with a := f d.a}
def over (d : CardDuel) : Bool := d.result.isSome

def Filter.card (f : Filter) (r : Rules) (n : Nat) : Bool :=
  match r.cards[n]? with
  | none => f == {}
  | some c => f.kind.all (· == c.kind) && (f.clan = 0 || f.clan = c.clan) && f.only.all (· = n) && f.most.all (c.cost ≤ ·) && f.weak.all (c.attack ≤ ·) && (f.either.isEmpty || f.either.contains n)

/-- A unit counts with its attack of this moment. -/
def Filter.body (f : Filter) (r : Rules) (b : Body) : Bool := ({f with weak := none} : Filter).card r b.card && f.weak.all (b.attack ≤ ·)

/-- The number of cards in a zone that fit. -/
def Filter.count (f : Filter) (r : Rules) (p : Seat) : Zone → Nat
  | .deck => p.deck.countP (f.card r)
  | .hand => p.hand.countP (f.card r)
  | .field => p.field.countP (f.body r)
  | .set => p.covers.countP fun c => f.card r c.card
  | .grave => p.grave.countP (f.card r)
  | .vault => p.vault.countP (f.card r)

def Need.met (n : Need) (r : Rules) (d : CardDuel) (s : Bool) : Bool :=
  let k := match n.whose with
    | .own => n.filter.count r (d.seat s) n.zone
    | .foe => n.filter.count r (d.seat !s) n.zone
    | .both => n.filter.count r d.a n.zone + n.filter.count r d.b n.zone
  n.least ≤ k && k ≤ n.most

def ability? (r : Rules) (card k : Nat) : Option Ability := (r.cards[card]?).bind (·.abilities[k]?)

/-- Put a waiting effect behind the others. -/
def later (d : CardDuel) (l : Link) : CardDuel := {d with waiting := d.waiting ++ [l]}

/-- Effects of one card at a moment. -/
def Card.at (c : Card) (m : Moment) : List Nat := (c.abilities.zipIdx.filter (·.1.moment == m)).map (·.2)

def listen (r : Rules) (d : CardDuel) (s : Bool) (m : Moment) (except : Nat := 0) : CardDuel :=
  (d.seat s).field.foldl (init := d) fun d b =>
    if b.id = except then d else
    match r.cards[b.card]? with
    | none => d
    | some c => if c.abilities.isEmpty then d else (c.at m).foldl (fun d k => d.later {owner := s,card := b.card,ability := k,source := b.id}) d

/-- Put a unit on the field. Without a free place it goes to the grave, and a card that is made vanishes. -/
def land (r : Rules) (d : CardDuel) (s : Bool) (card : Nat) (made : Bool := false) : CardDuel :=
  match r.cards[card]? with
  | none => d
  | some c =>
    if c.kind != .unit || r.slots ≤ (d.seat s).field.length then (if made then d else d.edit s fun p => {p with grave := card :: p.grave}) else
    let id := d.fresh
    let body : Body := {id,card,attack := c.attack,health := c.health,most := c.health,traits := c.traits,ready := c.traits.swift}
    let d := {d with fresh := id+1,came := (s,id) :: d.came}
    let d := d.edit s fun p => {p with field := p.field ++ [body]}
    let d := (c.at .enter).foldl (fun d k => d.later {owner := s,card,ability := k,source := id}) d
    d.listen r s .ally id

/-- Move units to the grave together. Their own effects wait first, then those of units that stay. The active player comes first. -/
def remove (r : Rules) (d : CardDuel) (ids : List Nat) : CardDuel :=
  if ids.isEmpty then d else
  [d.active,!d.active].foldl (init := d) fun d s =>
    let gone := (d.seat s).field.filter fun b => ids.contains b.id
    if gone.isEmpty then d else
    -- A card that effects make leaves the game.
    let cards := (gone.map (·.card)).filter fun n => (r.cards[n]?).any fun c => 0 < c.copies || c.vault
    let d := d.edit s fun p => {p with field := p.field.filter fun b => !ids.contains b.id,grave := cards ++ p.grave}
    let d := gone.foldl (init := d) fun d b => ((r.cards[b.card]?).elim [] (·.at .leave)).foldl (fun d k => d.later {owner := s,card := b.card,ability := k,source := b.id}) d
    gone.foldl (fun d _ => d.listen r s .fall) d

/-- State-based check: units without health leave together, and a player without life loses. If both have none, nobody wins. -/
def tidy (r : Rules) (d : CardDuel) : CardDuel :=
  let dead := (d.a.field ++ d.b.field).filterMap fun b => if b.health = 0 then some b.id else none
  let d := d.remove r dead
  if d.result.isSome then d else
  if d.a.life = 0 && d.b.life = 0 then {d with result := some .tie}
  else if d.a.life = 0 then {d with result := some (.won true)}
  else if d.b.life = 0 then {d with result := some (.won false)}
  else d

def body? (d : CardDuel) (id : Nat) : Option (Bool × Body) :=
  match d.a.field.find? (·.id = id) with
  | some b => some (false,b)
  | none => (d.b.field.find? (·.id = id)).map (true,·)

/-- Change one unit. If it has gone, nothing happens. -/
def touch (d : CardDuel) (id : Nat) (f : Body → Body) : CardDuel :=
  match d.body? id with
  | none => d
  | some (s,_) => d.edit s fun p => {p with field := p.field.map fun b => if b.id = id then f b else b}

/-- Damage to a unit. A shield breaks first. -/
def wound (r : Rules) (n : Nat) (venom : Bool) (b : Body) : Body :=
  if n = 0 then b else
  if b.traits.shield then {b with traits := {b.traits with shield := false}} else
  if venom then {b with health := 0} else
  if r.clash then (if b.attack ≤ n then {b with health := 0} else b) else {b with health := b.health - n}

def hit (d : CardDuel) (s : Bool) (n : Nat) : CardDuel := d.edit s fun p => {p with life := p.life - n}

/-- Take cards from the deck by chance. In a dream the new card is unknown: it has the number after the last card. -/
def draw (r : Rules) (d : CardDuel) (s : Bool) : Nat → CardDuel
  | 0 => d
  | n+1 =>
    let p := d.seat s
    if p.deck.isEmpty then
      let d := if r.dry then {d with result := d.result.or (some (.won !s))} else d.edit s fun p => {p with tired := p.tired+1,life := p.life-(p.tired+1)}
      draw r d s n
    else
      let (k,dice) := if d.dream.isSome then (0,d.dice) else d.dice.roll p.deck.length
      let card := if d.dream.isSome then r.cards.size else p.deck.getD k 0
      let d := {d with dice,news := d.news+1}
      let d := d.edit s fun p =>
        if r.full ≤ p.hand.length then {p with deck := p.deck.eraseIdx k,grave := card :: p.grave} else {p with deck := p.deck.eraseIdx k,hand := card :: p.hand}
      draw r d s n

def discard (d : CardDuel) (s : Bool) : Nat → CardDuel
  | 0 => d
  | n+1 =>
    let p := d.seat s
    if p.hand.isEmpty then d else
    let (k,dice) := d.dice.roll p.hand.length
    discard ({d with dice,news := d.news+1}.edit s fun p => {p with hand := p.hand.eraseIdx k,grave := p.hand.getD k 0 :: p.grave}) s n

/-- Take a card with this number out of a zone of a player. The answer is `none` if it has gone. -/
def pick? (d : CardDuel) (s : Bool) (zone : Zone) (card : Nat) : Option CardDuel :=
  let p := d.seat s
  match zone with
  | .deck => if p.deck.contains card then some (d.edit s fun p => {p with deck := p.deck.erase card}) else none
  | .hand => if p.hand.contains card then some (d.edit s fun p => {p with hand := p.hand.erase card}) else none
  | .grave => if p.grave.contains card then some (d.edit s fun p => {p with grave := p.grave.erase card}) else none
  | .vault => if p.vault.contains card then some (d.edit s fun p => {p with vault := p.vault.erase card}) else none
  | .field | .set => none

def Count.read (c : Count) (r : Rules) (d : CardDuel) (s : Bool) : Nat := match c with
  | .cast => (d.seat s).cast
  | .units f => f.count r (d.seat s) .field
  | .grave f => f.count r (d.seat s) .grave

private def sides (s : Bool) : Whose → List Bool | .own => [s] | .foe => [!s] | .both => [false,true]

/-- Do one step of a text. A target that has gone makes the step empty, and the other steps still happen. -/
def Effect.run (r : Rules) (l : Link) (zone from_ : Zone) (d : CardDuel) (e : Effect) : CardDuel :=
  let s := l.owner
  let t := l.target.getD .none
  match e with
  | .hurt n => match t with
    | .body id => d.touch id (wound r n false)
    | .player p => d.hit p n
    | _ => d
  | .hurtAll w n => (sides s w).foldl (fun d p => d.edit p fun q => {q with field := q.field.map (wound r n false)}) d
  | .burn n => d.hit (!s) n
  | .burnBy c n => d.hit (!s) (n*c.read r d s)
  | .heal n => d.edit s fun p => {p with life := if p.life = 0 then 0 else if r.clash then p.life+n else min (max r.life p.life) (p.life+n)}
  | .bleed n => d.hit s n
  | .draw n => d.draw r s n
  | .drop n => d.discard (!s) n
  | .destroy => match t with
    | .body id => d.touch id fun b => {b with health := 0}
    | .cover id => match (d.a.covers ++ d.b.covers).find? (·.id = id) with
      | none => d
      | some c => let f (p : Seat) : Seat := if p.covers.any (·.id = id) then {p with covers := p.covers.filter (·.id != id),grave := c.card :: p.grave} else p
                  {d with a := f d.a,b := f d.b}
    | _ => d
  | .destroyAll w => (sides s w).foldl (fun d p => d.edit p fun q => {q with field := q.field.map fun b => {b with health := 0}}) d
  | .bounce => match t with
    | .body id => match d.body? id with
      | none => d
      | some (p,b) => d.edit p fun q =>
        let q := {q with field := q.field.filter (·.id != id)}
        match r.cards[b.card]? with
        | none => q
        | some c => if c.vault then {q with vault := b.card :: q.vault} else if c.copies = 0 then q
          else if r.full ≤ q.hand.length then {q with grave := b.card :: q.grave} else {q with hand := b.card :: q.hand}
    | _ => d
  | .grow a h x =>
    let id := match t with | .body id => id | _ => l.source
    d.touch id fun b => {b with attack := (b.attack + a).toNat,health := b.health+h,most := b.most+h,traits := b.traits.join x,ready := b.ready || x.swift && !d.fought}
  | .growAll a h => d.edit s fun p => {p with field := p.field.map fun b => {b with attack := (b.attack + a).toNat,health := b.health+h,most := b.most+h}}
  | .call => match t with | .card n => (d.pick? s zone n).elim d (·.land r s n) | _ => d
  | .take => match t with
    | .card n => (d.pick? s zone n).elim d fun d => d.edit s fun p => if r.full ≤ p.hand.length then {p with grave := n :: p.grave} else {p with hand := n :: p.hand}
    | _ => d
  | .bury => match t with | .card n => (d.pick? s zone n).elim d (·.edit s fun p => {p with grave := n :: p.grave}) | _ => d
  | .arrive => (d.pick? s from_ l.card).elim d (·.land r s l.card)
  | .make c k => k.repeat (fun d => d.land r s c true) d
  | .give c k => d.edit s fun p => {p with hand := List.replicate (min k (r.full - p.hand.length)) c ++ p.hand}
  | .mana n => d.edit s fun p => {p with mana := p.mana+n}
  | .summons n => d.edit s fun p => {p with summons := p.summons+n}
  | .deny => match t with
    | .link k =>
      -- Positions count from the start of the chain, and the chain holds the last link first.
      let at_ := d.chain.length-1-k
      match d.chain[at_]? with
      | none => d
      | some x => ({d with chain := d.chain.modify at_ ({· with denied := true})}.touch x.source fun b => {b with health := 0})
    | _ => d

/-! ## Costs -/

/-- The matching cards that a cost takes, the lowest worth first. -/
def cheapest (r : Rules) (l : List Nat) (n : Nat) : List Nat :=
  let w (c : Nat) := (r.cards[c]?).elim 0 (·.worth)
  (l.mergeSort fun x y => w x ≤ w y).take n

/-- Pay one cost, or answer `none` if the player cannot. `self` is the card number and `id` the unit or the cover. -/
def Pay.run? (r : Rules) (s : Bool) (from_ : Zone) (self id : Nat) (d : CardDuel) (c : Pay) : Option CardDuel :=
  let p := d.seat s
  match c with
  | .mana n => if n ≤ p.mana then some (d.edit s fun p => {p with mana := p.mana-n}) else none
  | .life n => if n < p.life then some (d.edit s fun p => {p with life := p.life-n}) else none
  | .use .field n f =>
    let w (b : Body) := (r.cards[b.card]?).elim 0 (·.worth)
    let l := ((p.field.filter fun b => b.id != id && f.body r b).mergeSort fun x y => w x ≤ w y).take n
    if l.length < n then none else some (d.remove r (l.map (·.id)))
  | .use zone n f =>
    let all := match zone with | .hand => p.hand | .grave => p.grave | .deck => p.deck | _ => []
    let l := cheapest r ((if from_ = zone then all.erase self else all).filter (f.card r)) n
    if l.length < n then none else
    some (d.edit s fun p => match zone with
      | .hand => {p with hand := l.foldl (·.erase ·) p.hand,grave := l ++ p.grave}
      | .deck => {p with deck := l.foldl (·.erase ·) p.deck,grave := l ++ p.grave}
      | _ => {p with grave := l.foldl (·.erase ·) p.grave})
  | .self => match from_ with
    | .field => if p.field.any (·.id = id) then some (d.remove r [id]) else none
    | .hand => (d.pick? s .hand self).map (·.edit s fun p => {p with grave := self :: p.grave})
    | .grave => d.pick? s .grave self
    | _ => none

def payAll? (r : Rules) (s : Bool) (from_ : Zone) (self id : Nat) (d : CardDuel) (l : List Pay) : Option CardDuel :=
  l.foldlM (fun d p => p.run? r s from_ self id d) d

end CardDuel
end Gamelib
