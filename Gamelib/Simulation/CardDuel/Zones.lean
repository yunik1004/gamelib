import Gamelib.Simulation.CardDuel.Basic

/-! Lasting effects and the moves of cards between the zones: what a card on the table changes for the others, which places are free, what a card costs, and how cards arrive, leave, are drawn and are
damaged. -/

namespace Gamelib.CardDuel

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
      let (k,dice) := if d.dream.isSome then (pool.idxOf (d.expectCard pool),d.dice) else d.dice.roll pool.length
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

end Gamelib.CardDuel
