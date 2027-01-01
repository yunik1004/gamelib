import Gamelib.Simulation.CardDuel.Recipes

/-! The legal targets and moves of a duel. `legal` lists the moves of the player who must decide. `legal_pass` proves that a duel without a result always has a legal move. -/

namespace Gamelib.CardDuel

/-! ## Targets -/

/-- What one step of a text does. -/
def Effect.touches (r : Rules) (a : Ability) : Effect → List Touch
  | .per _ e | .on _ e | .theirs e | .each e | .flank e => e.touches r a
  | .rule k => (r.customs[k]?).elim [] (·.touches)
  | e =>
    let from_ : List Touch := match a.aim with | .card .deck .. | .every .deck .. | .rest .deck .. | .top .. | .tops _ => [.deck] | .card .grave .. | .every .grave .. | .rest .grave .. => [.grave] | _ => []
    match e with
    | .draw _ | .mill .. => [.deck]
    | .take | .bury | .tuck | .feed | .mount | .place | .plant _ | .shuffle | .stack _ => from_
    | .banish | .vanish => .exile :: from_
    | .clone .field => [.bring]
    | .call | .restore | .lay _ | .enlist => .bring :: from_
    | .arrive | .visit => if a.source == .grave then [.bring,.grave] else [.bring]
    | .make .. | .rise | .build .. | .model .. => [.bring]
    | .destroy | .destroyAll _ | .sweep _ => [.destroy]
    | .deny => [.destroy,.deny]
    | .quiet | .counter | .twist _ => [.deny]
    | _ => []

/-- What a text does, with the abilities that follow it. -/
def touches (r : Rules) (card k : Nat) (depth : Nat := 8) : List Touch := match depth with
  | 0 => []
  | n+1 => (ability? r card k).elim [] fun a => (a.does.flatMap fun e => e.touches r a ++ match e with
    | .next i | .wait i _ => touches r card i n | .roll l => l.flatMap (touches r card · n) | .discover _ _ i _ => touches r card i n
      | .chosen => (match a.aim with | .modes l => l | _ => []).flatMap (touches r card · n) | _ => []).eraseDups

/-- Possible targets of an aim for a player. An aim without a target gives `[.none]`. `came` are the arrivals that the player can answer, and `about` is the unit that started an ability. With `open_`
the player only chooses, so a veiled unit can be chosen too. `kept` and `cards` come from the link that goes on. -/
def targets (r : Rules) (d : CardDuel) (s : Side) (aim : Aim) (came : List (Side × Nat)) (events : List Event) (self : Nat := 0) (about : Nat := 0) (open_ : Bool := false)
    (kept : List Target := []) (cards : List (Nat × Side × Nat) := []) : List Target :=
  let near (w : Whose) : List Side := if w == .both then d.around s else w.sides d s
  let units (w : Whose) (f : Filter) : List Target :=
    let of_ (p : Side) := ((d.seat p).field.filter fun b => b.id != self && f.body r b && (open_ || !b.words.elusive && (p = s || !(b.words.veiled || b.words.lurk)))).map (Target.body ·.id)
    (near w).flatMap of_
  -- The effect is one that these events name.
  let linked (l : Link) : Bool := events.contains .link || events.any fun e => match e with
    | .linkOf k => (r.cards[l.card]?).any (·.kind == k)
    | .linkDoes what => (touches r l.card l.ability).any what.contains
    | .linkFrom z => (ability? r l.card l.ability).any (·.source == z)
    | .linkAt f => (l.target.getD .none).all.any fun | .body id => (d.body? id).any fun (t,b) => t == s && f.body r b | _ => false
    | _ => false
  let all (z : Zone) (f : Filter) (w : Whose) (others : Bool) : List Target := (w.sides d s).flatMap fun p => match z with
    | .field => ((d.seat p).field.filter fun b => !(others && b.id = self) && f.body r b).map (Target.body ·.id)
    | .set | .stand => ((d.seat p).covers.filter fun c => c.id != self && c.up == (z == .stand) && f.card r c.card).map (.cover ·.id)
    | z => (((d.seat p).pile z).filter (f.card r)).mergeSort.map (Target.card · (d.hops s p))
  match aim with
  | .none => [.none]
  | .unit w f => units w f
  | .any w => units w {} ++ (near w).map .player
  | .card z f w =>
    (near w).flatMap fun p => (((d.seat p).pile z).filter (f.card r)).eraseDups.mergeSort.map (Target.card · (d.hops s p))
  | .cover => (d.foes s).flatMap fun p => (d.seat p).covers.map (.cover ·.id)
  | .thing w => units w {} ++ (w.sides d s).flatMap fun p => ((d.seat p).covers.filter (·.id != self)).map (.cover ·.id)
  | .fighter w =>
    let ids := match d.fight,d.strike with | some f,_ => f.attacker :: f.target.toList | _,some x => x.attacker :: x.target.toList | _,_ => []
    (units w {}).filter fun | .body id => ids.contains id | _ => false
  | .top n f w => (w.sides d s).flatMap fun p => (((d.seat p).top.take n).filter fun c => f.card r c && !(d.seat p).dark.any fun x => x.1 != s && x.2 = c).eraseDups.map (.card · (d.hops s p))
  | .kept z =>
    let l := kept.filterMap fun
      | .body id => if z == .field then (if (d.body? id).isSome then some (.body id) else none) else
          (cards.lookup id).bind fun (o,n) => if ((d.seat o).pile z).contains n then some (Target.card n (d.hops s o)) else none
      | .card n foe =>
        -- A card that has come to the field is the newest unit with this number.
        if z == .field then ((d.fields.filter (·.card = n)).map (·.id)).max?.map Target.body
        else if ((d.seat (d.past s foe)).pile z).contains n then some (.card n foe) else none
      | .cover id => if (d.cover? id).isSome then some (.cover id) else none
      | _ => none
    if l.isEmpty then [] else [.of l]
  | .every z f w others =>
    let l := all z f w others
    if l.isEmpty then [] else [.of l]
  | .rest z f w =>
    let l := kept.foldl (·.erase ·) (all z f w false)
    if l.isEmpty then [] else [.of l]
  | .pair x y =>
    let first := targets r d s x came events self about open_ kept cards
    let second := targets r d s y came events self about open_ kept cards
    first.flatMap fun a => (second.filter fun b => !a.all.any b.all.contains).map fun b => .of (a.all ++ b.all)
  | .named f => ((List.range r.cards.size).filter (f.card r)).map (Target.card ·)
  | .lane w =>
    match (match d.body? self,d.cover? self with | some (t,b),_ => some (r.spot t b.place).1 | _,some (t,c) => some (r.spot t c.place).1 | _,_ => none) with
    | none => []
    | some x => (w.sides d s).flatMap fun p => ((d.seat p).field.filter fun b => b.id != self && (r.spot p b.place).1 = x).map (Target.body ·.id) ++
        ((d.seat p).covers.filter fun c => c.id != self && (r.spot p c.place).1 = x).map (.cover ·.id)
  | .support w f => (w.sides d s).flatMap fun p => ((d.seat p).covers.filter fun c => c.id != self && f.pose.all (fun x => c.up == (x != .hidden)) &&
      if c.up || p = s then ({f with pose := none} : Filter).card r c.card else ({f with pose := none} : Filter) == {}).map (.cover ·.id)
  | .this => if (d.body? self).isSome then [.body self] else if (d.cover? self).isSome then [.cover self] else []
  | .newest => ((d.seat s).field.map (·.id)).max?.toList.map .body
  | .tops n => let l := (d.seat s).top.take n; if l.isEmpty then [] else [.of (l.map (Target.card ·))]
  | .offered => kept.filter (· matches .card ..)
  | .modes _ => []
  | .front w => (w.sides d s).filterMap fun p => (d.front? p).map (Target.body ·.id)
  | .bench w f => (w.sides d s).flatMap fun p => ((d.seat p).field.filter fun b => b.id != (d.seat p).front && b.id != self && f.body r b).map (Target.body ·.id)
  | .origin => match d.chain with
    | l :: _ => if l.owner = s || !linked l then [] else if (d.body? l.source).isSome then [.body l.source] else if (d.cover? l.source).isSome then [.cover l.source] else []
    | [] => []
  | .event =>
    (if about != 0 && (d.body? about).isSome then [.body about] else []) ++
    (if events.contains .attempt || events.contains .building then (match d.attempt with | some x => if !x.asked && (x.built || events.contains .attempt) && x.side != s && d.chain.isEmpty then [.attempt] else [] | none => []) else []) ++
    (if events.contains .arrival then came.filterMap fun (p,id) => if p != s && (d.body? id).any (fun (_,b) => !(r.cards[b.card]?).any (·.hushed)) then some (.body id) else none else []) ++
    (if events.contains .strike then (match d.strike with | some x => if !x.asked && (d.body? x.attacker).any (·.1 != s) then [.body x.attacker] else [] | none => []) else []) ++
    match d.chain with
    | l :: rest => if l.owner != s && linked l then [.link rest.length] else []
    | [] => []

/-- The target is chosen when the effect works. -/
def Ability.defers (a : Ability) : Bool := a.late || a.other || a.blind || (a.aim matches .every .. | .rest ..)

/-- What the owner can choose for an ability without `Aim.modes`: one target, or as many as `picks` says. A card with a recipe returns only if its recipe brought it into play before. A vault card
never goes to a hand. -/
private def simple (r : Rules) (d : CardDuel) (s : Side) (a : Ability) (events : List Event := []) (self about : Nat := 0) (open_ : Bool := false)
    (kept : List Target := []) (cards : List (Nat × Side × Nat) := []) (paid : Nat := 0) : List Target :=
  let all := targets r d s a.aim d.came events self about open_ kept cards
  let all := if !a.does.contains .take then all else all.filter fun | .card n _ => (r.cards[n]?).all (!·.vault) | _ => true
  let all := if !a.does.contains .call then all else all.filter fun
    | .card n foe => !(r.cards[n]?).any (fun c => !c.recipes.isEmpty) || (d.seat (d.past s foe)).proper.contains n
    | _ => true
  let all := if !r.watch || !(a.does.head?.any fun | .call | .lay _ => true | _ => false) || !a.pays.isEmpty then all else all.filter fun | .card n _ => !d.shut r s n | _ => true
  let all := if !a.does.contains .raise then all else all.filter fun t => match t.all with | [.card n _,.body id] => d.raises r id n | _ => false
  if let some (x,y) := a.even then
    let sum (l : List Count) := (l.map fun c => if c == .paid then paid else c.read r d s self).sum
    let k := min all.length (sum x-sum y)
    if k = 0 then [] else (combos k all).map .of
  else if a.picks == (1,1) || a.aim == .none || (a.aim matches .kept _ | .every .. | .rest .. | .pair ..) then all else
  if a.blind then (if all.isEmpty then [] else (combos (min a.picks.2 all.length) all).map .of) else
  (List.range (min a.picks.2 all.length + 1 - a.picks.1)).flatMap fun k => (combos (a.picks.1+k) all).map .of

/-- What the owner can choose for an ability of this card. For `Aim.modes` each choice names an ability and its target. An ability that chooses later stands alone. -/
def choices (r : Rules) (d : CardDuel) (s : Side) (card : Nat) (a : Ability) (events : List Event := []) (self about : Nat := 0) (open_ : Bool := false)
    (kept : List Target := []) (cards : List (Nat × Side × Nat) := []) (paid : Nat := 0) : List Target :=
  match a.aim with
  | .modes l =>
    let one (k : Nat) : List Target := (ability? r card k).elim [] fun x => if !x.needs.all (·.met r d s self) then [] else
      let ts := simple r d s x events self about (open_ || x.defers) kept cards paid
      if ts.isEmpty then [] else if x.defers || x.other || x.may || x.aim == .none then [.mode k] else ts.map fun t => .of (.mode k :: t.all)
    let sets := (List.range (min a.picks.2 l.length + 1 - a.picks.1)).flatMap fun k => combos (a.picks.1+k) l
    sets.flatMap fun ks => (ks.foldl (fun (out : List (List Target)) k => out.flatMap fun x => (one k).map fun t => x ++ t.all) [[]]).map .of
  | _ => simple r d s a events self about open_ kept cards paid

/-! ## Abilities -/

/-- The entry that `once` leaves in the list of used abilities. -/
def Ability.key (a : Ability) (card k id : Nat) : Nat × Nat := let k := a.share.elim k (1000 + ·); if a.each && id != 0 then (1000000+id,k) else (card,k)

/-- It starts by itself in the hand and brings its own card into play. -/
def Ability.brings (a : Ability) : Bool := a.source == .hand && (a.moment matches .when ..) && a.does.contains .arrive

/-- An ability whose first step brings a unit has a place for it, and no ban stops the unit. Without a chain, only a text that does nothing else needs this. A cost that takes a unit from the field can
make room, so then the answer is true. With a chain, a draw or a search in the first step also needs that no ban stops it. -/
def roomy (r : Rules) (d : CardDuel) (s : Side) (zone : Zone) (card : Nat) (a : Ability) : Bool :=
  let brings : Effect → Bool := fun | .arrive | .call | .lay _ | .make .. | .rise | .model .. | .clone .field => true | _ => false
  let first := a.does.head?.any brings
  let stopped : Bool := r.chain && a.moment != .follow && match a.does.head?,a.aim with
    | some (.draw _),_ => d.barred r s .draw | some .take,.card .deck .. | some .take,.top .. => d.barred r s .search | _,_ => false
  if stopped then false else
  if !first || a.moment == .follow || !(r.chain || a.does.all brings) then true else
  let costs := a.pays.any fun | .total .field .. | .use .field .. | .banish .field .. | .many .field .. | .deck .field .. | .vanish .field .. => true | .self => zone == .field | _ => false
  let vault := match a.does.head?,a.aim with | some .arrive,_ => zone == .vault | _,.card .vault .. => true | _,_ => false
  costs || (!(d.free r s vault (vault && a.does.head? == some .arrive && (r.cards[card]?).any (·.gated))).isEmpty &&
    match a.does.head? with | some .arrive | some .rise => !d.shut r s card | some (.make c _) | some (.model c _) => !d.shut r s c | _ => !d.barred r s .arrive)

/-- The rules let units attack now. -/
def mayFight (r : Rules) (d : CardDuel) : Bool := (r.firstAttack || 1 < d.turn) && !(r.ranks && d.fought) && (if r.stages then d.stage == .battle else !(r.phases && d.late)) && !(r.watch && d.barred r d.active .strike)

/-- The front unit can use a strike, and the cards below the unit give the colors that the ability needs. -/
def burning (r : Rules) (d : CardDuel) (s : Side) (id : Nat) (a : Ability) : Bool :=
  if !a.strike && a.fuel.isEmpty then true else (d.body? id).any fun (_,b) =>
    (!a.strike || (r.lead && (d.seat s).front = id && !b.helpless && !b.words.still && mayFight r d)) && b.fueled r (b.asks a.fuel)

/-- The conditions, the limit for each turn and the costs of an ability allow its use now. -/
def ready? (r : Rules) (d : CardDuel) (s : Side) (zone : Zone) (id card k : Nat) (a : Ability) : Bool :=
  !(a.once && (if a.forever then (d.seat s).forever else (d.seat s).used).contains (a.key card k id)) &&
  !(a.lone && d.chain.any fun l => l.card = card && l.ability = k && (id = 0 || l.source = id)) && a.needs.all (·.met r d s id) && (a.pays.isEmpty || (d.payAll? r s zone card id a.pays).isSome) &&
  !(a.aged && zone == .grave && (d.seat s).grave.count card ≤ (d.seat s).young.count card) && !d.outlawed s card &&
  !(r.solo && a.brings && d.chain.any fun l => l.owner = s && (ability? r l.card l.ability).any Ability.brings) &&
  a.does.all (fun | .build key zones whose => !(builds r d s key zones whose).isEmpty | _ => true) && !(r.watch && d.barred r s (.act zone)) &&
  !d.empty r s card (fun _ => touches r card k) && d.roomy r s zone card a && !(a.batch.any fun k => (d.seat s).used.contains (2000000+k,0)) && burning r d s id a

/-- An answer of a spell or a trap from the hand puts the card on the table. Without `Rules.linger` this holds for cards that stay and that `Aura.opens` lets answer. -/
def Rules.enters (r : Rules) (c : Card) (zone : Zone) (a : Ability) : Bool := (r.linger || (a.source == .set && c.stay.rests)) && c.kind != .unit && zone == .hand && (a.moment matches .answer _) && !a.pays.contains .self

/-- The ways to pay. The empty list leaves the choice to the rules. -/
def payments (r : Rules) (d : CardDuel) (s : Side) (zone : Zone) (card id : Nat) (l : List Pay) : List (List (List Nat)) :=
  let some_ := l.any (· matches .many .. | .lot .. | .total .. | .surge ..)
  if !some_ && (!r.choose || !(l.any fun | .use .. | .banish .. | .deck .. | .prey .. | .show .. | .vanish .. => true | _ => false)) then [[]] else
  let worth (z : Zone) (k : Nat) : Nat := if z matches .field | .set | .stand then ((((d.body? k).map (·.2.card)).or ((d.cover? k).map (·.2.card))).bind (r.cards[·]?)).elim 0 (·.worth) else (r.cards[k]?).elim 0 (·.worth)
  let one : Pay → List (List Nat)
    | .surge least most => ((List.range (most+1)).filter (least ≤ ·)).map ([·])
    | .total z key least most f => let l := totals r d (d.seat s) zone z card id key least most f; if r.choose then l else l.take 1
    | .many z least most f =>
      let all := payers r (d.seat s) zone z card id f
      let all := if r.choose then all else d.sortBy (worth z) all
      (List.range (min most all.length + 1 - least)).flatMap fun k => if r.choose then combos (least+k) all.mergeSort else [all.take (least+k)]
    | .lot z least most step false =>
      let all := d.sortBy (worth .deck) ((d.seat s).pile z)
      ((List.range (min most all.length + 1)).filter fun n => least ≤ n && (n-least) % max 1 step = 0).flatMap fun n => if r.choose then combos n all.mergeSort else [all.take n]
    | .lot z least most step true => ((List.range (min most ((d.seat s).pile z).length + 1)).filter fun n => least ≤ n && (n-least) % max 1 step = 0).map ([·])
    | c => if !r.choose then [[]] else match c with
    | .use z n f | .banish z n f | .deck z n f | .vanish z n f => combos n (payers r (d.seat s) zone z card id f).mergeSort
    | .show n f => combos n (payers r (d.seat s) zone .hand card id f).mergeSort
    | .prey n f => combos n (payers r (d.seat (d.foe s)) zone .field card id f)
    | _ => [[]]
  (l.foldl (fun all p => all.flatMap fun x => (one p).map fun y => x ++ [y]) [[]]).filter fun x => (d.payAll? r s zone card id l x).isSome

/-- How many cards went for `Pay.many`. -/
def someOf (l : List Pay) (paid : List (List Nat)) : Nat :=
  ((l.zipIdx).map fun (p,i) => match p with | .surge least _ => (paid.getD i []).headD least | .many _ least .. => let x := paid.getD i []; if x.isEmpty then least else x.length | .lot _ least _ _ chance => let x := paid.getD i []; if chance then x.headD least else if x.isEmpty then least else x.length | .total .. => (paid.getD i []).length | _ => 0).sum

/-- After the costs, the effect still has what it needs: the parts of a recipe and, if the player chooses the cards for the costs, the targets. -/
def holds (r : Rules) (d : CardDuel) (s : Side) (zone : Zone) (card id : Nat) (a : Ability) (pays : List Pay) (paid : List (List Nat)) (t : Target) : Bool :=
  let takes := pays.any fun | .total .. | .use .. | .banish .. | .deck .. | .many .. | .vanish .. | .lot .. | .prey .. | .self => true | _ => false
  let made := a.does.any (· matches .build ..)
  if !takes || !(made || (r.choose && t != .none)) then true else
  let aim : Option Zone := match a.aim with | .card z .. => some z | _ => none
  match d.payAll? r s zone card id pays paid with
  | none => false
  | some e => a.does.all (fun | .build key zones whose => !(builds r e s key zones whose).isEmpty | _ => true) && (!r.choose || t.all.all fun
    | .body k => (e.body? k).isSome
    | .cover k => k = id || (e.cover? k).isSome
    | .card n foe => aim.all fun z => t.all.count (.card n foe) ≤ ((e.seat (d.past s foe)).pile z).count n
    | _ => true)

/-- An answer is as fast as the last link. -/
private def quick (d : CardDuel) (r : Rules) (a : Ability) : Bool :=
  match d.chain with
  | [] => true
  | l :: _ => ((ability? r l.card l.ability).bind (·.speed)).getD 1 ≤ a.speed.getD 2

/-- This player cannot answer now: a ban, an effect or an attack that allows no answer, or a second chain just before a fight counts. -/
def silenced (r : Rules) (d : CardDuel) (s : Side) : Bool :=
  d.barred r s .answer || (match d.chain with | l :: _ => l.owner != s && (ability? r l.card l.ability).any (·.hush) | [] => false) ||
  (match d.fight,d.strike with
    | some f,_ => (f.beat == .count && f.spent && d.chain.isEmpty) || (d.body? f.attacker).any fun (t,b) => t != s && b.words.silent
    | none,some x => (d.body? x.attacker).any fun (t,b) => t != s && b.words.silent
    | none,none => false)

/-- Uses of abilities in all zones, for the moments that `ok` accepts. An ability that needs a target and has none cannot be used. -/
def uses (r : Rules) (d : CardDuel) (s : Side) (ok : Moment → Bool) : List Move :=
  let p := d.seat s
  -- Most cards of a zone have no fitting ability. Leave them out before the search for equal cards.
  let live (zone : Zone) (card : Nat) : Bool := (r.cards[card]?).any fun c => c.abilities.any fun a => a.source == zone && ok a.moment
  let of_ (zone : Zone) (id card : Nat) (young : Bool := false) (only : Option Nat := none) (from_ : Zone := zone) : List Move :=
    (((r.cards[card]?).elim [] (·.abilities)).zipIdx.filter fun (a,k) => only.all (· = k) && (only.isSome || !a.dormant) && a.source == from_ && ok a.moment && (!young || a.hasty)).flatMap fun (a,k) =>
      if !ready? r d s zone id card k a then [] else
      let events := match a.moment with | .answer l => l | _ => []
      let card? := r.cards[card]?
      if zone != from_ && card?.any (fun c => d.barred r s (.play c.kind)) then [] else
      if card?.any (fun c => r.enters c zone a && ((d.slotsOf r s).isEmpty || d.barred r s (.play c.kind) || (c.kind == .spell && d.barred r s .slow))) then [] else
      if !events.isEmpty && d.fight.any (fun f => !a.beats.contains f.beat) then [] else
      -- An answer without an aim still needs its event.
      if !events.isEmpty && ((!events.contains .any && !(d.fight.isSome && events.contains .fight) && (targets r d s .event d.came events).isEmpty) || !quick d r a) then [] else
      let ts := choices r d s card a events id 0 a.defers
      let ts := if a.defers && !ts.isEmpty then [.none] else ts
      if ts.isEmpty then [] else
      (payments r d s zone card id a.pays).flatMap fun paid => (ts.filter (holds r d s zone card id a a.pays paid)).map fun t => .use zone (if id = 0 then card else id) card k t paid
  p.field.flatMap (fun b => if b.speaks && live .field b.face then of_ .field b.id b.face else []) ++
  p.field.flatMap (fun b => if b.gained.isEmpty || !b.speaks then [] else b.gained.eraseDups.flatMap fun (c,k) => of_ .field b.id c false (some k)) ++
  p.covers.flatMap (fun c => if c.up then (if live .stand c.card then of_ .stand c.id c.card else []) else if live .set c.card then of_ .set c.id c.card (d.turn ≤ c.turn) else []) ++
  (([Zone.hand,.grave,.vault,.exile]).flatMap fun z => let l := p.pile z; if l.isEmpty then [] else (l.filter (live z)).eraseDups.flatMap (of_ z 0))
  ++ if !r.watch || !d.bears r (·.opens) then [] else
    let l := (d.auras r (·.opens)).filter fun (t,_,_,x) => (x.whose.sides d t).contains s
    if l.isEmpty then [] else ((p.hand.filter fun n => live .set n && l.any fun (_,_,_,x) => x.filter.card r n).eraseDups).flatMap fun n => (of_ .hand 0 n false none .set).filter fun
      | .use _ _ _ k .. => (ability? r n k).any (·.moment matches .answer _) | _ => false

/-- The abilities with which a player can answer now. -/
def replies (r : Rules) (d : CardDuel) (s : Side) : List Move := if d.silenced r s then [] else uses r d s (· matches .answer _)

/-! ## Moves of the main phase -/

/-- Legal targets of an attack against the opponent whom the player faces. `none` is this opponent. After its first attack, a `wide` unit can attack only units that it did not attack in this turn. -/
def prey (r : Rules) (d : CardDuel) (s : Side) (b : Body) : List (Option Nat) :=
  let foes := (d.seat (d.foe s)).field.filter (!·.traits.gear)
  let shy := foes.any (·.words.shy)
  let seen := foes.filter (!·.words.lurk)
  let guards := seen.filter (·.words.guard)
  let leap := b.words.leap
  let units := if guards.isEmpty || leap then seen else guards
  let units := if shy then units.filter (!·.words.shy) else units
  if b.words.wide && 0 < b.struck && !(b.words.double && b.struck = 1) then (units.filter fun x => !b.met.contains x.id).map (some ·.id) else
  let rush := b.words.rush && !b.words.swift && b.since = d.turn
  units.map (some ·.id) ++ if rush then [] else if leap || (guards.isEmpty && !(r.wall && !foes.isEmpty)) then [none] else []

/-- The ways to use the text for the play of a card. The answer holds targets and payments. A unit without a target still comes. -/
private def texts (r : Rules) (d : CardDuel) (s : Side) (c : Card) (n : Nat) (hand : Bool := true) : List (Target × List (List Nat)) :=
  -- The card itself has left the hand when its text works.
  let e := if hand then d.edit s fun p => {p with hand := p.hand.erase n} else d
  match c.abilities.zipIdx.find? (·.1.moment == .play) with
  | none => if c.kind == .unit || c.stay != .gone then (payments r d s .hand n 0 c.pays).map (Target.none,·) else []
  | some (a,k) =>
    let ts := if ready? r d s .hand 0 n k a then choices r e s n a [] 0 0 a.defers else []
    let ts := if a.defers && !ts.isEmpty then [Target.none] else ts
    let ts := if ts.isEmpty && c.kind == .unit then [Target.none] else ts
    -- Each of the two costs alone is not enough: the player pays them one after the other.
    let whole (paid : List (List Nat)) : Bool := c.pays.isEmpty || a.pays.isEmpty || (d.payAll? r s .hand n 0 (c.pays ++ a.pays) paid).isSome
    if ts.isEmpty then [] else ((payments r d s .hand n 0 (c.pays ++ a.pays)).filter whole).flatMap fun paid => (ts.filter (holds r d s .hand n 0 a (c.pays ++ a.pays) paid)).map (·,paid)

/-- Cards from the hand that the active player can play or set. -/
def plays (r : Rules) (d : CardDuel) : List Move :=
  let s := d.active
  let p := d.seat s
  let room := !(d.slotsOf r s).isEmpty
  p.hand.eraseDups.flatMap fun n =>
    match r.cards[n]? with
    | none => []
    | some c =>
      let hang := if c.scale.isSome && (p.covers.countP (·.scale)) < 2 && room && c.kind == .unit then [Move.hang n] else []
      let set := if c.kind == .trap || (r.poses && c.kind == .spell) then (if (c.stay == .ground || room) && !(r.watch && d.barred r s (.set c.kind)) then [.cover n] else []) else []
      if c.kind == .trap then set else
      if c.ground then (if r.sown+p.sows ≤ p.sown || d.outlawed s n then [] else if r.lead then p.field.map fun b => .play n (.body b.id) else [.play n]) else
      if !c.plain || (c.kind == .unit && d.crowded r s n) || d.outlawed s n || !d.affords r s n || (c.kind == .unit && 0 < r.summons && p.summons = 0) || (r.watch && d.barred r s (.play c.kind)) then hang ++ set else
      if c.base.isSome then (d.grounds r s c).map fun id => .play n (.body id) else
      if c.kind == .spell && r.watch && d.barred r s .slow then set else
      if c.kind == .spell && c.stay != .gone && c.stay != .ground && !room then set else
      if c.stay == .secret && p.covers.any (·.card = n) then set else
      if c.kind == .spell && c.stay == .gone && r.linger && !room then set else
      -- The mana is paid before the other costs.
      let d := if r.sources then (d.payHues? r s (d.price r s n) c.hues).getD d else d
      let ways := texts r d s c n
      let fits (paid : List (List Nat)) : Bool := match (if c.pays.isEmpty then some d else d.payAll? r s .hand n 0 c.pays paid) with
        | none => false
        | some e => c.kind != .unit || !(e.free r s).isEmpty
      let ways := if c.kind == .unit || !c.pays.isEmpty then ways.filter fun x => fits x.2 else ways
      let hide := if r.poses && c.kind == .unit && !(r.watch && d.barred r s (.set .unit)) then ((ways.map (·.2)).eraseDups).map fun paid => Move.cover n paid else []
      ways.map (fun (t,paid) => Move.play n t paid) ++ hang ++ set ++ hide

/-- Spells that lie face down and can turn up now. -/
def reveals (r : Rules) (d : CardDuel) : List Move :=
  (d.seat d.active).covers.flatMap fun x => if x.up then [] else
    match r.cards[x.card]? with
    | none => []
    | some c => if c.kind != .spell || d.outlawed d.active x.card || (r.watch && d.barred r d.active (.play .spell)) || (x.turn = d.turn && r.watch && d.barred r d.active .slow) then [] else
      ((texts r d d.active c x.card false).filter fun w => c.pays.isEmpty || (d.payAll? r d.active .hand x.card 0 c.pays w.2).isSome).map fun (t,paid) => .reveal x.id t paid

/-- Units that can change their pose. A unit cannot do it in the turn of its arrival or after an attack, and a unit with arrows never defends. -/
def turns (r : Rules) (d : CardDuel) : List Move :=
  if !r.poses then [] else
  ((d.seat d.active).field.filter fun b => !b.turned && b.since < d.turn && (r.cards[b.card]?).all (·.arrows.isEmpty)).map (.turn ·.id)

/-- Bring these units of a swing into play, the first ones first. Each one counts for `Ban.more` and the other bans before the next one comes. -/
def swingBy (r : Rules) (d : CardDuel) (s : Side) (l : List (Zone × Nat)) : Option CardDuel :=
  l.foldlM (init := d) fun d (z,n) => if d.shut r s n || (d.free r s (z == .vault) true).isEmpty then none else (d.pick? s z n).map (·.land r s n false z)

/-- Units whose fact lies between the scales of a player arrive together, once in a turn. They come from the hand, or face up from the vault. -/
def swings (r : Rules) (d : CardDuel) : List Move :=
  let s := d.active
  let p := d.seat s
  match (p.covers.filter (·.scale)).filterMap fun c => (r.cards[c.card]?).bind (·.scale) with
  | [x,y] =>
    if p.swung || d.barred r s .arrive then [] else
    let fits (n : Nat) : Bool := !d.shut r s n && (r.cards[n]?).any fun c => c.kind == .unit && c.plain && (c.fact? r.scaled).any fun (k : Int) => ((min x y : Nat) : Int) < k && k < ((max x y : Nat) : Int)
    let all := (p.hand.filter fits).mergeSort.map (Zone.hand,·) ++ ((p.shown.filter fun n => p.vault.contains n && fits n).mergeSort.map (Zone.vault,·))
    ((List.range (min all.length r.slots)).flatMap fun k => (combos (k+1) all)).filterMap fun l => if (swingBy r d s l).isSome then some (.swing l) else none
  | _ => []

/-- Attacks of the active player. -/
def attacks (r : Rules) (d : CardDuel) : List Move :=
  if !mayFight r d || r.lead then [] else
  if r.ranks then d.joiners.map fun (id,t) => .attack id t else
  (d.seat d.active).field.flatMap fun b => if b.ready && 0 < b.force && b.pose == .attack && !b.words.still then (prey r d d.active b).map (.attack b.id) else []

/-- An ability that can save a card on the table from its end: the player, the unit or the cover that would go, and the abilities. -/
def rescue? (r : Rules) (d : CardDuel) : Option (Side × Nat × List (Zone × Nat × Nat × Nat)) :=
  let calm (p : Seat) : Bool := p.field.all (0 < ·.health) && p.covers.all (!·.doomed)
  if d.allSeats calm then none else
  ((d.around d.active).flatMap fun t => ((d.seat t).field.filterMap fun b => if b.health = 0 then some (t,b.id) else none) ++ (d.seat t).covers.filterMap fun c => if c.doomed then some (t,c.id) else none).findSome? fun (t,id) =>
    if d.refused.contains id then none else
    let l := d.savers r t id fun z source card k a => ready? r d t z source card k a && (z != .set || a.hasty || (d.cover? source).any (·.2.turn < d.turn))
    if l.isEmpty then none else some (t,id,l)

/-- The front unit can leave its place for one of these units. -/
def retreats (r : Rules) (d : CardDuel) : List Move :=
  if !r.lead || (d.seat d.active).retreated then [] else (d.front? d.active).elim [] fun b =>
    if b.helpless || b.words.rooted || (r.watch && d.barred r d.active .retreat) || (b.burns? r (b.toll r) []).isNone then [] else
    ((d.seat d.active).field.filter (·.id != b.id)).map (.retreat ·.id)

/-! ## Decisions -/

/-- The opponents to whom a player can turn now, at a table of more than two. An own effect that waits keeps its opponent, so the player cannot turn before it has worked. -/
def faces (d : CardDuel) (s : Side) : List Move :=
  if d.more.isEmpty || (d.seat s).faced || d.chain.any (·.owner = s) || d.waiting.any (·.owner = s) then [] else ((d.foes s).filter (· != d.foe s)).map .face

/-- The partners to whom the active player can give the word now, in rules with `joint`. -/
def yields (d : CardDuel) : List Move := if !d.joint || (d.seat d.active).faced then [] else (d.crew.filter fun s => s != d.active && !(d.seat s).spoke).map .yield

/-- The player can answer now, perhaps against another opponent than the one whom the player faces. -/
def able (r : Rules) (d : CardDuel) (s : Side) (ok : List Move → List Move) : Bool :=
  !(ok (replies r d s)).isEmpty || (d.faces s).any fun | .face t => !(ok (replies r (d.face s t) s)).isEmpty | _ => false

/-- The player who must decide now. -/
def turnOf (d : CardDuel) : Side :=
  if let some s := d.window then s else
  if let some s := d.saving then s else
  if let some s := d.culling then s else
  if let s :: _ := d.opening then s else
  if let some s := d.leading then s else
  if let some w := d.war.filter (·.ask) then (if w.stage == .block then (w.guard? d).getD (d.foe d.active) else d.active) else
  if !d.choosing || d.shedding then d.active else
  match d.placing,d.forges with
  | x :: _,_ => x.side
  | [],x :: _ => x.side
  | [],[] => match d.resolving,d.chain,d.waiting with
    | true,l :: _,_ => if d.swapped then d.foe l.owner else l.owner
    | _,_,l :: _ => if d.swapped then d.foe l.owner else l.owner
    | _,_,_ => d.active

/-- The effect that waits for a target. -/
def asking? (d : CardDuel) : Option Link := if d.resolving then d.chain.head? else d.waiting.head?

/-- What the owner of a waiting effect can choose. An effect that resolves needs no aim, so it can reach a veiled unit. -/
def aims (r : Rules) (d : CardDuel) (l : Link) : List Target :=
  (ability? r l.card l.ability).elim [] fun a =>
    let ts := choices r d l.owner l.card a [] l.source l.about d.resolving l.kept l.cards l.paid
    if a.defers && r.chain && !d.resolving && !ts.isEmpty then [.none] else ts

/-- The places and poses for a unit that just arrived. -/
def putsOf (r : Rules) (d : CardDuel) (x : Placing) : List Move :=
  match d.body? x.id with
  | none => match d.cover? x.id with
    | none => []
    -- The place of a spell or a trap.
    | some (s,c) => ((d.edit s fun p => {p with covers := p.covers.filter (·.id != x.id)}).slotsOf r s |>.eraseDups).map fun k => .put k (if c.up then .attack else .hidden)
  | some (s,b) =>
    if let some past := x.past then ((d.free r s).filter (· != past)).flatMap fun k => x.poses.map (.put k ·) else
    let c := r.cards[b.card]?
    let poses := if !r.poses then [b.pose] else if c.any (!·.arrows.isEmpty) then [.attack] else x.poses
    -- Without arrows and columns all places of a player are alike.
    let places := if !r.lanes && !(r.cards.any (!·.arrows.isEmpty)) then [b.place] else (d.edit s fun p => {p with field := p.field.filter (·.id != x.id)}).free r s x.vault (c.any (·.gated))
    let places := if places.isEmpty then [b.place] else places
    places.flatMap fun k => poses.map (.put k ·)

/-- Abilities at the front of the waiting effects that start at the same time and belong to one player. Their owner chooses the next one if there is more than one, and if the rules have `order`. -/
def ties (r : Rules) (d : CardDuel) : List Link :=
  if !r.order || d.resolving then [] else
  let info (l : Link) : Option (Side × Bool × Bool) := if l.agreed || l.first || l.target.isSome then none else
    (ability? r l.card l.ability).bind fun a => if a.moment matches .when .. then some (l.owner,a.may,a.may && a.source == .hand) else none
  match d.waiting with
  | [] => []
  | l :: _ => match info l with
    | none => []
    | some x => let all := d.waiting.takeWhile fun m => info m == some x; if all.length < 2 then [] else all

/-- The answers of a player who must choose outside the main phase. -/
def decisions (r : Rules) (d : CardDuel) : List Move :=
  if d.shedding then (d.seat d.active).hand.eraseDups.map .shed else
  if d.saving.isSome then (d.rescue? r).elim [] fun (_,id,l) => (l.map fun (z,source,card,k) => .use z (if source = 0 then card else source) card k (.body id)) ++ [.pass] else
  if d.culling.isSome then (d.cull? r).elim [] fun (_,l) => l.map fun id => .aim (.body id) else
  if let s :: _ := d.opening then
    let p := d.seat s
    (if r.slots ≤ p.field.length then [] else (basics r p.hand).map (.play ·)) ++ if p.field.isEmpty then [] else [.pass]
  else if let some s := d.leading then (d.seat s).field.map fun b => .aim (.body b.id) else
  if let some w := d.war.filter (·.ask) then
    if w.stage == .block then (d.fences w).map (fun (b,a) => .block b a) ++ if (w.sound d).length = w.blocks.length then [.pass] else [] else
    (w.unsorted? d).elim [] fun id => (List.range ((w.wall d id).filter (!w.placed.contains ·.id)).length).map .first
  else
  match d.placing,d.forges with
  | x :: _,_ => putsOf r d x
  | [],x :: _ => builds r d x.side x.key x.zones x.whose
  | [],[] =>
    let tied := d.ties r
    if !tied.isEmpty then (List.range tied.length).filterMap fun k => if tied.idxOf (tied.getD k default) = k then some (.first k) else none else
    match d.asking? with
    | none => match d.strike with
      | some x => if !x.again then [] else (d.body? x.attacker).elim [] fun (s,b) => (prey r d s b).map (.attack x.attacker) ++ [.pass]
      | none => []
    | some l => (aims r d l).map .aim ++ if (ability? r l.card l.ability).any (·.may) then [.pass] else []

/-- The moves of the active player without the end of the turn. `quick` are its own answers. -/
def mainMoves (r : Rules) (d : CardDuel) (quick : List Move) : List Move :=
  (if r.moves ≤ d.moves then [] else if d.war.isSome then attacks r d ++ d.faces d.active ++ d.yields else if r.stages && d.stage == .battle then attacks r d ++ quick ++ d.faces d.active ++ d.yields else
      (if r.stages && d.stage == .main && (r.firstAttack || 1 < d.turn) && !(r.watch && d.barred r d.active .strike) then [.battle] else []) ++ plays r d ++ (if r.poses then reveals r d ++ turns r d else []) ++ retreats r d ++ builds r d d.active ++ swings r d ++
      uses r d d.active (· == .act) ++ quick ++ attacks r d ++ d.faces d.active ++ d.yields)

/-- The moves that no `Ban.rule` stops. -/
def allowed (r : Rules) (d : CardDuel) (s : Side) (l : List Move) : List Move :=
  if r.customs.isEmpty then l else
  let k := (d.bansOf r s (· matches .rule _)).filterMap fun | .rule k => r.customs[k]? | _ => none
  if k.isEmpty then l else l.filter fun m => !k.any (·.bars d s m)

/-- All legal moves of the player who must decide. Without a result, the list holds `pass` or the answers to a question. -/
def legal (r : Rules) (d : CardDuel) : List Move :=
  if d.over then [] else
  match d.window with
  | some s => allowed r d s (replies r d s ++ d.faces s) ++ [.pass]
  | none =>
    if d.choosing then (match decisions r d with | [] => [.pass] | l => l) else
    -- A turn with too many moves can only end.
    let quick := if d.silenced r d.active then [] else if r.both then uses r d d.active fun m => match m with | .answer l => l.contains .any | _ => false else []
    -- A unit with the word `eager` must attack before the turn or the battle ends.
    let must := if (d.seat d.active).field.any (·.words.eager) && d.moves < r.moves then (allowed r d d.active (attacks r d)).filter fun | .attack id _ => (d.body? id).any (·.2.words.eager) | _ => false else []
    let free := allowed r d d.active (mainMoves r d quick)
    -- A partner with such a unit must get the word first.
    let held := d.joint && d.moves < r.moves && free.any fun | .yield t => (d.seat t).field.any (·.words.eager) && (allowed r d t (attacks r {d with active := t})).any (fun | .attack id _ => (d.body? id).any (·.2.words.eager) | _ => false) | _ => false
    match must with | m :: _ => m :: free.erase m | [] => match held,free with | true,m :: l => m :: l | _,_ => free ++ [.pass]

/-- No state without a result leaves a player without a legal move. -/
theorem legal_pass (r : Rules) (d : CardDuel) (h : d.over = false) : legal r d ≠ [] := by
  unfold legal
  rw [h]
  simp only [Bool.false_eq_true,ite_false]
  split
  · simp
  · split
    · split
      · simp
      · rename_i ne
        exact fun e => ne e
    · split
      · simp
      · split <;> simp

end Gamelib.CardDuel
