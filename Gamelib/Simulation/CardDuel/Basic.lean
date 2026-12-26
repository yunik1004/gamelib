import Gamelib.Simulation.CardDuel.Cards
import Gamelib.Verification.Balance.Lab

/-! The state of a duel between two players with own decks, hidden hands, units, spells and answers, and what each effect and each cost does to it.
Two families of rules use one engine. In a queue, effects resolve at once, first in, first out, and nobody answers. In a chain, each effect waits for an answer, and the
last answer resolves first. The engine asks one player at a time for a legal move, so computer players, recordings and proofs use the same rules. -/

namespace Gamelib

namespace CardDuel

structure Body where
  id : Nat
  card : Nat
  attack : Nat
  health : Nat
  most : Nat
  traits : Traits := {}
  ready : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- The unit of a card at its arrival. `id` is its number on the field and `card` the number of the card. -/
def Card.body (c : Card) (id card : Nat) : Body :=
  {id,card,attack := c.attack,health := c.health,most := c.health,traits := c.traits,ready := c.traits.swift}

/-- Units that can attack, with numbers from `first` on. Use them to set up a scene. -/
def Rules.line (r : Rules) (first : Nat) (cards : List Nat) : List Body :=
  cards.zipIdx.map fun (n,i) => {(r.cards.getD n default).body (first+i) n with ready := true}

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
  | some c => f.kind.all (· == c.kind) && (f.clan = 0 || f.clan = c.clan) && f.only.all (· = n) &&
      f.most.all (c.cost ≤ ·) && f.weak.all (c.attack ≤ ·) && (f.either.isEmpty || f.either.contains n)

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

/-- Let these abilities of a card wait in their order. `source` is the unit. -/
def queue (d : CardDuel) (owner : Bool) (card source : Nat) (abilities : List Nat) : CardDuel :=
  abilities.foldl (fun d ability => d.later {owner,card,ability,source}) d

/-- Effects of one card at a moment. -/
def Card.at (c : Card) (m : Moment) : List Nat := (c.abilities.zipIdx.filter (·.1.moment == m)).map (·.2)

def listen (r : Rules) (d : CardDuel) (s : Bool) (m : Moment) (except : Nat := 0) : CardDuel :=
  (d.seat s).field.foldl (init := d) fun d b =>
    if b.id = except then d else
    match r.cards[b.card]? with
    | none => d
    | some c => if c.abilities.isEmpty then d else d.queue s b.card b.id (c.at m)

/-- Put a unit with the number `id` on a free place. Its own text for the arrival waits before the texts of the other units. -/
def enter (r : Rules) (d : CardDuel) (s : Bool) (c : Card) (id card : Nat) : CardDuel :=
  let body := c.body id card
  let d := {d with came := (s,id) :: d.came}.edit s fun p => {p with field := p.field ++ [body]}
  (d.queue s card id (c.at .enter)).listen r s .ally id

/-- Put a unit on the field. Without a free place it goes to the grave, and a card that is made vanishes. -/
def land (r : Rules) (d : CardDuel) (s : Bool) (card : Nat) (made : Bool := false) : CardDuel :=
  match r.cards[card]? with
  | none => d
  | some c =>
    if c.kind != .unit || r.slots ≤ (d.seat s).field.length then (if made then d else d.edit s fun p => {p with grave := card :: p.grave}) else
    {d with fresh := d.fresh+1}.enter r s c d.fresh card

/-- Move units to the grave together. Their own effects wait first, then those of units that stay. The active player comes first. -/
def remove (r : Rules) (d : CardDuel) (ids : List Nat) : CardDuel :=
  if ids.isEmpty then d else
  [d.active,!d.active].foldl (init := d) fun d s =>
    let gone := (d.seat s).field.filter fun b => ids.contains b.id
    if gone.isEmpty then d else
    -- A card that effects make leaves the game.
    let cards := (gone.map (·.card)).filter fun n => (r.cards[n]?).any fun c => 0 < c.copies || c.vault
    let d := d.edit s fun p => {p with field := p.field.filter fun b => !ids.contains b.id,grave := cards ++ p.grave}
    let d := gone.foldl (init := d) fun d b => d.queue s b.card b.id ((r.cards[b.card]?).elim [] (·.at .leave))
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

/-- Give life to a player who still has some. In a clash there is no upper limit, and otherwise the life at the start is the limit. -/
def heal (r : Rules) (d : CardDuel) (s : Bool) (n : Nat) : CardDuel :=
  d.edit s fun p => {p with life := if p.life = 0 then 0 else if r.clash then p.life+n else min (max r.life p.life) (p.life+n)}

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
  | .heal n => d.heal r s n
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
