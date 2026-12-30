import Gamelib.Simulation.CardDuel.Recipes

/-! The course of a duel: legal targets and moves, waiting effects, answers, the chain, attacks and turns. `legal` lists the moves of the player who must decide, and `step` plays one of them.
`legal_pass` proves that a duel without a result always has a legal move. -/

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
    | z => (((d.seat p).pile z).filter (f.card r)).map (Target.card · (d.hops s p))
  match aim with
  | .none => [.none]
  | .unit w f => units w f
  | .any w => units w {} ++ (near w).map .player
  | .card z f w =>
    (near w).flatMap fun p => ((((d.seat p).pile z).filter (f.card r)).eraseDups).map (Target.card · (d.hops s p))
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
      let all := if r.choose then all else all.mergeSort fun x y => worth z x ≤ worth z y
      (List.range (min most all.length + 1 - least)).flatMap fun k => if r.choose then combos (least+k) all else [all.take (least+k)]
    | .lot z least most step false =>
      let all := ((d.seat s).pile z).mergeSort fun x y => worth .deck x ≤ worth .deck y
      ((List.range (min most all.length + 1)).filter fun n => least ≤ n && (n-least) % max 1 step = 0).flatMap fun n => if r.choose then combos n all else [all.take n]
    | .lot z least most step true => ((List.range (min most ((d.seat s).pile z).length + 1)).filter fun n => least ≤ n && (n-least) % max 1 step = 0).map ([·])
    | c => if !r.choose then [[]] else match c with
    | .use z n f | .banish z n f | .deck z n f | .vanish z n f => combos n (payers r (d.seat s) zone z card id f)
    | .show n f => combos n (payers r (d.seat s) zone .hand card id f)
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
private def swingBy (r : Rules) (d : CardDuel) (s : Side) (l : List (Zone × Nat)) : Option CardDuel :=
  l.foldlM (init := d) fun d (z,n) => if d.shut r s n || (d.free r s (z == .vault) true).isEmpty then none else (d.pick? s z n).map (·.land r s n false z)

/-- Units whose fact lies between the scales of a player arrive together, once in a turn. They come from the hand, or face up from the vault. -/
def swings (r : Rules) (d : CardDuel) : List Move :=
  let s := d.active
  let p := d.seat s
  match (p.covers.filter (·.scale)).filterMap fun c => (r.cards[c.card]?).bind (·.scale) with
  | [x,y] =>
    if p.swung || d.barred r s .arrive then [] else
    let fits (n : Nat) : Bool := !d.shut r s n && (r.cards[n]?).any fun c => c.kind == .unit && c.plain && (c.fact? r.scaled).any fun (k : Int) => ((min x y : Nat) : Int) < k && k < ((max x y : Nat) : Int)
    let all := (p.hand.filter fits).map (Zone.hand,·) ++ ((p.shown.filter fun n => p.vault.contains n && fits n).map (Zone.vault,·))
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
private def able (r : Rules) (d : CardDuel) (s : Side) (ok : List Move → List Move) : Bool :=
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

/-! ## Effects and the chain -/

/-- The zone from which `call`, `take`, `bury` and others take the target card. -/
def Aim.zone : Aim → Zone | .card z .. => z | .kept z => z | .every z .. | .rest z .. => z | .offered => .deck | .pair x y => if x matches .card .. | .top .. | .tops _ then x.zone else y.zone | _ => .deck

/-- Tell the units of the opponents that an effect took away: those of the list that are gone. -/
private def evict (r : Rules) (was : List (Side × Nat × Nat)) (d : CardDuel) : CardDuel :=
  was.foldl (fun d (s,id,card) => if (d.body? id).isSome then d else d.note r .ousted s card id) d

/-- The events of the design between two states. -/
private def told (r : Rules) (by_ : Cause) (was d : CardDuel) : CardDuel :=
  if r.customs.isEmpty then d else r.customs.zipIdx.foldl (init := d) fun e (x,k) => (x.tells by_ was d).foldl (init := e) fun e (s,card,id) => e.note r (.rule k) s card id

/-- Do the text of a link. A denied link does nothing, and neither does a card that had to stay on the table and has gone. In a clash, units fall after each step of the text. Otherwise death waits until the whole text is done. -/
def resolve (r : Rules) (d : CardDuel) (l : Link) : CardDuel :=
  let d := evict r l.stood d
  let l := if l.stood.isEmpty then l else {l with stood := []}
  if (l.step = 0 && (ability? r l.card l.ability).any fun a => a.proven && !a.needs.all (·.met r d l.owner l.source)) || l.denied || d.empty r l.owner l.card (fun _ => touches r l.card l.ability) || (l.column.or (d.column? r l.source)).any d.dulled then d else
  match r.cards[l.card]? with
  | none => d
  | some c => match c.abilities[l.ability]? with
    | none => d
    | some a =>
      let stays := c.stay.rests && c.kind != .unit && l.source != 0
      -- A card that stays works only on the table. But it can leave as its own cost, and then the abilities that follow in its text still work.
      if stays && !a.pays.contains .self && a.moment != .follow && (d.cover? l.source).isNone then d else
      -- A follower can still name units that leave the table now.
      let ids := (l.target.getD .none).all.filterMap fun | .body id => (d.body? id).map fun (t,b) => (id,d.owner t b,b.card) | _ => none
      let mine := (l.target.getD .none).all.map fun (t : Target) => match t with | .body id => (d.body? id).elim 0 (·.2.force) | _ => 0
      let l := if l.step != 0 then l else {l with cards := ids ++ l.cards,mine := mine.sum}
      -- A search shuffles the deck.
      let d := match a.aim with | .card .deck _ w => (w.sides d l.owner).foldl (fun d p => d.edit p Seat.stir) d | _ => d
      let dead (p : Seat) : Bool := p.field.any (·.health = 0) || p.covers.any (·.doomed)
      let others (d : CardDuel) : List (Side × Nat × Nat) := if r.watch && r.clash then (d.foes l.owner).flatMap fun t => (d.seat t).field.map fun b => (t,b.id,b.card) else []
      let (d,left) := (a.does.zipIdx.drop l.step).foldl (init := (d,(none : Option (Nat × List (Side × Nat × Nat))))) fun (d,left) (e,i) => if d.over || left.isSome then (d,left) else
        let was := others d
        let d := {d with tick := d.tick+1}
        let d := told r .effect d (e.run r l a.aim.zone a.source d)
        if !r.clash then (d,none) else
        -- A player can save a card before the next step.
        let gone := d.anySeat dead
        if gone && (d.rescue? r).isSome then (d,if i+1 < a.does.length || !was.isEmpty then some (i+1,was) else none) else
        let d := if gone then d.tidy r else d
        (evict r was d,none)
      if let some (step,stood) := left then (if r.chain then {d with chain := {l with step,stood} :: d.chain} else {d with waiting := {l with step,stood} :: d.waiting}) else
      -- A card that found no unit to wear it does not stay.
      if c.stay == .worn && (d.cover? l.source).any (·.2.host = 0) then d.scrap r l.source else d

/-- A unit falls in a fight against the unit `by_`. -/
def fall (r : Rules) (d : CardDuel) (id by_ : Nat) : CardDuel :=
  match d.body? id with
  | none => d
  | some (t,c) =>
    let d := (d.touch id (wound r (max 1 c.guards) true)).note r .slain t c.card id
    match d.body? by_ with | some (s,b) => d.note r .slays s b.card by_ | none => d

/-- Count a fight. The answer holds the damage and the units that fall, each with its winner. A `calm` unit keeps its player from damage. -/
def count (r : Rules) (d : CardDuel) (s t : Side) (b : Body) (c : Option Body) : CardDuel × List (Nat × Nat) :=
  let gain (d : CardDuel) (s : Side) (b : Body) (n : Nat) : CardDuel := if b.words.drain then d.heal r s n else d
  let versus (p : Side) : Side := if p = s then t else s
  -- A unit with `mirror` sends the damage of its player to the other one too.
  let back (p : Side) (own : Option Body) (n : Nat) (d : CardDuel) : CardDuel := if own.any (·.words.mirror) && !d.barred r (versus p) .fights then d.hit (versus p) (d.halved r (versus p) n) else d
  -- The unit `by_` damages the player `p`, and `own` is the unit of this player.
  let harm (d : CardDuel) (p : Side) (n : Nat) (by_ : Body) (own : Option Body) : CardDuel :=
    let n := if by_.words.light then n/2 else n
    if own.any (·.words.calm) || d.barred r p .fights then d else (back p own n (d.hit p (d.halved r p n))).note r .scores (versus p) by_.card by_.id (d.halved r p n)
  let met (d : CardDuel) (s : Side) (b : Body) : CardDuel := d.note r .fought s b.card b.id
  match c with
  | none => let d := met d s b; (harm (gain d s b b.force) t b.force b none,[])
  | some c =>
    let d := met (met d s b) t c
    if !r.clash then (gain (gain d s b b.force) t c c.force,[]) else
    let lose (x y : Body) : List (Nat × Nat) := if x.words.firm || d.kept r x.id true ((d.body? y.id).elim 0 (·.1)) (·.body r y) then [] else [(x.id,y.id)]
    if c.pose == .attack then
      let d := if b.force < c.force then harm d s (c.force-b.force) c (some b) else if c.force < b.force then harm d t (b.force-c.force) b (some c) else d
      -- Two units without attack stay as they are.
      let some_ := 0 < max b.force c.force
      (d,(if (c.force ≤ b.force || b.words.venom) && some_ then lose c b else []) ++ if (b.force ≤ c.force || c.words.venom) && some_ then lose b c else [])
    else if b.force < c.wall then (if b.words.calm || d.barred r s .fights then d else back s (some b) (c.wall-b.force) (d.hit s (d.halved r s (c.wall-b.force))),[])
    else if c.wall < b.force || b.words.venom then (if b.words.pierce && c.wall < b.force then harm d t (b.force-c.wall) b (some c) else d,if 0 < b.force then lose c b else [])
    else (d,[])

/-- Both units meet, or a unit meets the player. If one of them has gone, nothing happens. -/
def meet (r : Rules) (d : CardDuel) (x : Strike) : CardDuel :=
  match d.body? x.attacker with
  | none => d
  | some (s,b) =>
    let worn (d : CardDuel) : CardDuel := if b.traits.gear then d.touch b.id fun b => {b with health := b.health-1} else d
    worn <| match x.target with
    | none => (count r d s (x.foe d) b none).1
    | some id =>
      match d.body? id with
      | none => d
      | some (t,c) =>
        let d := if c.pose == .hidden then d.pose r id .defense else d
        let c := if c.pose == .hidden then {c with pose := .defense} else c
        let (d,lost) := count r d s t b (some c)
        if r.clash then lost.foldl (fun d (id,by_) => d.fall r id by_) d else
          let harm (d : CardDuel) (p : Side) (x : Body) (n : Nat) (venom : Bool) : CardDuel :=
            let e := d.touch x.id (wound r n venom)
            match e.body? x.id with | some (_,y) => if y.health < x.health then e.note r .hurt p x.card x.id n else e | none => e
          let d := harm d t c b.force b.words.venom
          if b.traits.gear then d.hit s c.force else harm d s b c.force c.words.venom

/-- A fight goes on to its next part, and players can answer there. It ends early if one of the units has gone or no longer attacks. -/
def beat (r : Rules) (d : CardDuel) (f : Fight) : CardDuel :=
  let d := {d with tick := d.tick+1}
  let goes (d : CardDuel) (f : Fight) : CardDuel := {d with fight := some f,pause := true,passes := 0}
  let turned (d : CardDuel) : CardDuel := if !f.flipped then d else (f.target.bind d.body?).elim d fun (t,c) => d.note r .flips t c.card c.id
  let over_ (d : CardDuel) : CardDuel :=
    {d.mapSeats (fun p => {p with field := p.field.map (·.expire false)}) with fight := none}
  let live := (d.body? f.attacker).any (fun (_,b) => b.pose == .attack) && f.target.all fun id => (d.body? id).isSome
  match f.beat with
  | .opening =>
    if !live then over_ d else
    let dark := (f.target.bind d.body?).any fun (_,c) => c.pose == .hidden
    goes (if dark then f.target.elim d fun id => d.touch id ({· with pose := .defense}) else d) {f with beat := .before,flipped := dark}
  | .before => if live then goes d {f with beat := .count} else over_ (turned d)
  | .count =>
    if !live then over_ (turned d) else
    match d.body? f.attacker with
    | none => over_ d
    | some (s,b) =>
      let (d,doomed) := count r d s (f.foe d) b ((f.target.bind d.body?).map (·.2))
      goes (turned d) {f with beat := .after,doomed}
  | .after => goes (f.doomed.foldl (fun d (id,by_) => d.fall r id by_) d) {f with beat := .closing}
  | .closing => over_ d

def Strike.ask (x : Strike) : Strike := {x with asked := true}
def Attempt.ask (x : Attempt) : Attempt := {x with asked := true}

/-- The turn ends: cards hear it, and abilities that waited for this end begin. -/
def dusk (r : Rules) (d : CardDuel) : CardDuel :=
  let d := d.crew.foldl (fun d s => (d.listen r s .dusk).note r .dusk s 0) d
  let d := if r.lead then d.checkup r else d
  if d.delayed.isEmpty then d else
  let (now,rest) := d.delayed.partition (·.1 = 0)
  {d with waiting := d.waiting ++ now.map (·.2),delayed := rest.map fun (n,l) => (n-1,l)}

/-- Nobody answers any more: the chain resolves, or the last event happens. At the end of a turn its own effects come after the last answer. -/
def close (r : Rules) (d : CardDuel) : CardDuel :=
  let d := {d with passes := 0}
  if !d.chain.isEmpty then {d with resolving := true,came := []} else
  if (d.attempt).any (!·.asked) then {d with attempt := d.attempt.map Attempt.ask} else
  if !d.came.isEmpty || d.strike.any (!·.asked) then {d with came := [],strike := d.strike.map Strike.ask} else
  if !d.pause then d else
  if d.waking then d.crew.foldl (fun d s => (d.listen r s .dawn).note r .dawn s 0) {d with waking := false} else
  let d := {d with pause := false,stage := if d.stage == .start then .main else d.stage}
  if d.ending && d.fight.isNone then d.dusk r else d

/-- The players who can answer now, in their order. If the rules have `both`, all players can do it, and otherwise the opponents of the player who acts. -/
def askers (r : Rules) (d : CardDuel) : List Side :=
  if !r.chain then [] else
  -- The player who acted comes last.
  let last (s : Side) : List Side := if r.both then d.after s ++ (d.around s).take 1 |>.eraseDups else d.foes s
  match d.chain,d.attempt.filter (fun x => !x.asked),d.came with
    | l :: _,_,_ => last l.owner
    | [],some x,_ => last x.side
    | [],none,(s,_) :: _ => if r.both then d.around d.active else d.foes s
    | [],none,[] => if r.both && d.pause && (d.fight.isSome || d.war.isSome) then d.around d.active else if d.strike.any (fun x => !x.asked) || d.pause then last d.active else []
/-- The player who can answer now. Those before this one passed. -/
def asked? (r : Rules) (d : CardDuel) : Option Side := (askers r d)[d.passes]?

/-- A player gives no answer: the next one can do it, and after the last one the event goes on. -/
private def skip (r : Rules) (d : CardDuel) : CardDuel := if d.passes+1 < (askers r d).length then {d with passes := d.passes+1} else d.close r

/-- Cards that heard something let their abilities wait: first those of the active player, and for each player first those that nobody can refuse. -/
def gather (r : Rules) (d : CardDuel) : CardDuel :=
  if d.heard.isEmpty then d else
  let heard := d.heard.reverse
  let d := {d with heard := []}
  let of_ (s : Side) : List (Link × Nat) :=
    let p := d.seat s
    -- With `order`, abilities from the hidden hand come last.
    let rank (a : Ability) : Nat := if !a.may then 0 else if r.order && a.source == .hand then 2 else 1
    -- A quick test, because most cards listen to nothing.
    let listens (zone : Zone) (card : Nat) : Bool := (r.cards[card]?).any (·.abilities.any fun a => a.source == zone && match a.moment with | .when what .. => heard.any (·.what == what) | _ => false)
    let read (zone : Zone) (id card : Nat) : List (Link × Nat) := if !listens zone card then [] else
      ((r.cards[card]?).elim [] (·.abilities)).zipIdx.filterMap fun (a,k) => if a.dormant then none else
        match a.moment with
        | .when what self whose filter =>
          if a.source != zone then none else
          let hit := heard.find? fun h => h.what == what && (!a.prompt || h.tick = d.tick) && if self then h.side = s && h.card = card && (id = 0 || h.id = id) else (whose.sides d s).contains h.side && (h.id = 0 || h.id != id) && filter.card r h.card
          hit.map fun h => ({owner := s,card,ability := k,source := id,about := h.id,size := h.size},rank a)
        | _ => none
    -- An ability from another card listens for this unit.
    let gained (b : Body) : List (Link × Nat) := b.gained.filterMap fun (c,k) => (ability? r c k).bind fun a => match a.moment with
      | .when what self whose filter =>
        (heard.find? fun h => h.what == what && (!a.prompt || h.tick = d.tick) && if self then h.side = s && h.id = b.id else (whose.sides d s).contains h.side && (h.id = 0 || h.id != b.id) && filter.card r h.card).map fun h =>
          (({owner := s,card := c,ability := k,source := b.id,about := h.id,size := h.size} : Link),rank a)
      | _ => none
    let pile (z : Zone) := let l := p.pile z; if l.isEmpty then [] else ((l.filter (listens z)).eraseDups).flatMap (read z 0)
    -- A card that has left the table still tells what happened to it there.
    let gone := heard.flatMap fun h =>
      if h.side != s || h.id = 0 || (d.body? h.id).isSome || (d.cover? h.id).isSome then [] else
      ((r.cards[h.card]?).elim [] (·.abilities)).zipIdx.filterMap fun (a,k) => if a.dormant then none else match a.moment with
        | .when what true .. => if what == h.what && (!a.prompt || h.tick = d.tick) && a.source matches .field | .stand then some (({owner := s,card := h.card,ability := k,source := h.id,about := h.id,size := h.size} : Link),rank a) else none
        | _ => none
    gone ++ p.field.flatMap (fun b => if b.speaks then read .field b.id b.face ++ gained b else []) ++ p.covers.flatMap (fun c => read (if c.up then .stand else .set) c.id c.card) ++ pile .hand ++ pile .grave ++ pile .exile ++ p.vows.filterMap fun (_,card,k) => (ability? r card k).bind fun a => match a.moment with
      | .when what _ whose filter =>
        (heard.find? fun h => h.what == what && (whose.sides d s).contains h.side && filter.card r h.card).map fun h => ({owner := s,card,ability := k,about := h.id,size := h.size},rank a)
      | _ => none
  let rows := (d.around d.active).map of_
  let part (l : List (Link × Nat)) (k : Nat) := (l.filter (·.2 = k)).map (·.1)
  let all := [0,1,2].flatMap fun k => rows.flatMap (part · k)
  -- A secret comes before the spell that it answers.
  let (first,rest) := all.partition fun l => (r.cards[l.card]?).any (·.stay == .secret) && (d.cover? l.source).any (!·.2.up)
  {d with waiting := first ++ d.waiting ++ rest}

/-- A unit, a spell or a trap takes its place. -/
def lie (r : Rules) (d : CardDuel) (x : Placing) (place : Nat) (pose : Pose) : CardDuel :=
  let id := x.id
  if let some (s,b) := d.body? id then
    let d := d.touch id fun b => {b with place,pose}
    if x.past.isSome then d.note r .moved s b.card id else d
  else d.touchCover id ({· with place})

/-- An ability with `Moment.brink` saves a player without life. -/
def brink? (r : Rules) (d : CardDuel) : Option CardDuel :=
  if !r.watch || d.allSeats (0 < ·.life) then none else
  (d.around d.active).findSome? fun s =>
    let p := d.seat s
    if 0 < p.life || p.brink = 0 || p.out then none else
    let of_ (z : Zone) (id card : Nat) : Option CardDuel := ((r.cards[card]?).elim [] (·.abilities)).zipIdx.findSome? fun (a,k) =>
      if a.moment != .brink || a.source != z || !ready? r d s z id card k a then none else do
        let d ← (d.edit s fun p => {p with life := p.brink,brink := 0}).payAll? r s z card id a.pays
        let d := d.spend s a (a.key card k id)
        let d := if z == .set && (r.cards[card]?).any (·.stay == .secret) then d.scrap r id else d
        return resolve r d {owner := s,card,ability := k,source := id,agreed := true,target := some .none}
    (p.field.findSome? fun b => if b.speaks then of_ .field b.id b.face else none).or ((p.covers.findSome? fun c => of_ (if c.up then .stand else .set) c.id c.card).or
      ([Zone.hand,.grave].findSome? fun z => (p.pile z).eraseDups.findSome? (of_ z 0)))

/-- An attacked player has named all blocks. The next one follows, and after the last one the active player orders the blockers. -/
private def blocked (r : Rules) (d : CardDuel) (w : War) (l : List (Nat × Nat)) : CardDuel :=
  let new := l.filter fun x => (w.guard? d).any fun t => (d.body? x.1).any fun y => (d.shields t).contains y.1 && (d.more.isEmpty || w.versus d x.2 = t)
  let d := new.foldl (fun d (id,_) => (d.body? id).elim d fun (s,b) => d.note r .blocks s b.card id) d
  let w := {w with blocks := l,ask := false,done := (w.guard? d).toList ++ w.done}
  if !d.more.isEmpty && (w.guard? d).isSome then {d with war := some w} else
  {d with war := some {w with stage := .order,blocked := (l.map (·.2)).eraseDups},pause := r.both,passes := 0}

/-- The attack goes on to its next part. The answer says whether a player must decide now. `foreign` names the players who only exist in a plan. -/
def advanceWar (r : Rules) (d : CardDuel) (w : War) (foreign : Side → Bool) : CardDuel × Bool :=
  let d := {d with came := [],tick := d.tick+1}
  let next (d : CardDuel) (w : War) (pause : Bool) : CardDuel × Bool := ({d with war := some {w with ask := false},pause := pause && r.both,passes := 0},false)
  match w.stage with
  | .gather => (d,true)
  | .block =>
    let done (l : List (Nat × Nat)) := (blocked r d w l,false)
    if (d.fences w).isEmpty then done (w.sound d) else if (w.guard? d).any foreign then done (d.simpleBlocks {w with blocks := w.sound d}) else ({d with war := some {w with ask := true},choosing := true},true)
  | .order => match w.unsorted? d with
    | none => next d {w with stage := .keen} false
    | some id => if foreign d.active then next d {w with sorted := id :: w.sorted} false else ({d with war := some {w with ask := true},choosing := true},true)
  | .keen => if (w.blows d true).isEmpty then next d {w with stage := .rest} false else next (w.strike r d true) {w with stage := .rest} true
  | .rest => ({(w.strike r d false).mapSeats (fun p => {p with field := p.field.map (·.expire false)}) with war := none},false)

/-- Work until a player must decide. First units without health leave, and new units get their place. A chain that resolves goes on to its end. Then waiting effects join the chain, or resolve at once
without a chain. Then players can answer the last event. Then an attack happens. `fuel` limits the steps, and a duel that needs more is `endless` and has no winner. -/
def run (r : Rules) : Nat → CardDuel → CardDuel
  | 0,d => {d with endless := true,result := d.result.or (some .tie)}
  | fuel+1,d =>
    let ask (d : CardDuel) : CardDuel := {d with choosing := true}
    let foreign (s : Side) : Bool := d.dream.any (· != s)
    let d := d.pool r
    let d := (if d.over then none else d.brink? r).getD d
    match (if d.over then none else d.rescue? r) with
    | some (t,id,_) => if foreign t then run r fuel {d with refused := id :: d.refused} else {ask d with saving := some t}
    | none =>
    let d := told r .fight d (((d.award r).tidy r).verdict r)
    if d.over then d else
    -- A player without a front unit names a new one.
    match (if !r.lead || !d.opening.isEmpty then none else (d.around d.active).find? fun s => !(d.seat s).field.isEmpty && (d.front? s).isNone) with
    | some s =>
      let l := (d.seat s).field
      if l.length = 1 || foreign s then run r fuel (d.setFront s ((l.foldl (fun (x : Body) b => if x.health < b.health then b else x) (l.headD default)).id)) else {ask d with leading := some s}
    | none =>
    match d.cull? r with
    | some (s,l) => if foreign s then run r fuel (d.remove r [l.getLastD 0]) else {ask d with culling := some s}
    | none =>
    match d.placing,d.forges with
    | x :: rest,_ =>
      match putsOf r d x with
      | [] => run r fuel {d with placing := rest}
      | [.put place pose] => run r fuel ({d with placing := rest}.lie r x place pose)
      | _ => if foreign x.side then run r fuel {d with placing := rest} else ask d
    | [],x :: rest => if foreign x.side || (builds r d x.side x.key x.zones x.whose).isEmpty then run r fuel {d with forges := rest} else ask d
    | [],[] =>
    -- Give a waiting effect its target, ask its owner, or drop it.
    let settle (l : Link) (drop : CardDuel) (go : Link → CardDuel) : CardDuel :=
      match ability? r l.card l.ability with
      | none => run r fuel drop
      | some a =>
        -- A player who used an ability met its conditions and paid for it at that moment.
        let used := !l.owes && (a.moment == .play || a.moment == .act || (a.moment matches .answer _))
        if !used && !ready? r d l.owner a.source l.source l.card l.ability {a with needs := if d.resolving && !l.owes then [] else a.needs,pays := if d.resolving && !l.owes then [] else a.pays,once := a.once && !d.resolving,batch := if d.resolving then none else a.batch,strike := false,fuel := [],lone := a.lone && !d.resolving} then run r fuel drop else
        match aims r d l with
        | [] => run r fuel drop
        | t :: more =>
          let final := !(a.defers && r.chain && !d.resolving)
          if a.blind && final && (!a.may || l.agreed) then
            let all := t :: more
            -- Nobody knows the result before. A plan expects one of the targets.
            let (k,dice) := if d.dream.isSome then (more.length/2,d.dice) else d.dice.roll all.length
            run r fuel (({go {l with agreed := true,target := some (all.getD k t)} with dice,news := d.news+1}))
          else if foreign (if a.other then d.foe l.owner else l.owner) || (more.isEmpty && !(a.may && !l.agreed)) then run r fuel (go {l with agreed := true,target := if a.defers && r.chain && !d.resolving then none else some t}) else {ask d with swapped := a.other}
    if d.resolving then
      match d.chain with
      | l :: rest =>
        let d := {d with chain := rest}
        if l.denied then run r fuel d else
        if l.target.isNone then settle l d fun l => {d with chain := l :: rest} else
        let d := if !l.owes then d else told r .play d (((ability? r l.card l.ability).bind fun a => d.payAll? r l.owner a.source l.card l.source a.pays).getD d)
        run r fuel (resolve r {d with tick := d.tick+1} l)
      | [] => run r fuel ({d with resolving := false}.clear r)
    else if !d.heard.isEmpty then run r fuel (d.gather r)
    else if !(d.ties r).isEmpty then
      match d.waiting with
      | l :: rest => if foreign l.owner then run r fuel {d with waiting := {l with first := true} :: rest} else ask d
      | [] => d
    else match d.waiting with
    | l :: rest =>
      let d := {d with waiting := rest}
      if l.step != 0 then run r fuel (resolve r d l) else
      match ability? r l.card l.ability with
      | none => run r fuel d
      | some a =>
        if l.target.isNone && (!l.agreed || (!r.chain && (ability? r l.card l.ability).any (·.blind))) then settle l d fun l => {d with waiting := l :: rest} else
        -- The costs of an effect that starts by itself.
        let d := if !l.owes && (a.moment == .play || a.moment == .act || (a.moment matches .answer _)) then d else told r .play d ((d.payAll? r l.owner a.source l.card l.source a.pays).getD d)
        let l := {l with owes := false}
        -- A secret has done its work.
        let d := if a.source == .set && (r.cards[l.card]?).any (·.stay == .secret) then d.scrap r l.source else d
        let d := d.spend l.owner a (a.key l.card l.ability l.source)
        if r.chain then run r fuel {d with chain := l :: d.chain,passes := 0} else run r fuel (resolve r d l)
    | [] =>
      match asked? r d with
      | some s =>
        if foreign s || !able r d s (allowed r d s) then run r fuel (skip r d)
        else {d with window := some s,chances := if s = d.active then d.chances else d.chances+1}
      | none =>
        match d.attempt,d.strike with
        | some x,_ => run r fuel (told r .play d (d.arrive r x))
        | none,some x =>
          let foes := (d.seat (x.foe d)).field.map (·.id)
          if r.replay && foes != x.foes then
            -- Other units stand there now, so the player of the attacker chooses again.
            let can := (d.body? x.attacker).any fun (s,b) => d.acts s && b.pose == .attack && !b.words.still && !(prey r d s b).isEmpty
            if !can then run r fuel {d with strike := none} else ask {d with strike := some {x with again := true}}
          else if r.beats && r.clash then run r fuel {d with strike := none,came := [],tick := d.tick+1,fight := some {attacker := x.attacker,target := x.target,side := x.side},pause := true,passes := 0}
          else run r fuel (told r .fight d ({d with strike := none,came := [],tick := d.tick+1}.meet r x))
        | none,none => match d.fight with
          | some f => run r fuel (told r .fight d (d.beat r f))
          | none => match d.war with
            | some w => let (e,stop) := advanceWar r d w foreign; if stop then e else run r fuel (told r .fight d e)
            | none => {d with came := []}

/-- The most steps between two decisions. -/
def fuel : Nat := 300

/-! ## Turns -/

/-- Life, units and cards of the first player minus those of the best opponent. An attack point counts 2, a point of life and of health 1, a card in the hand or a cover 3. -/
def lead (r : Rules) (d : CardDuel) : Int :=
  let of_ (p : Seat) : Int := p.life + p.armor + ((p.field.map fun b => 2*b.force + if r.clash then 0 else b.health).sum + 3*(p.hand.length + p.covers.length) : Nat)
  of_ d.a - (d.more.map of_).foldl max (of_ d.b)

/-- Start the turn of the active player, and in rules with `joint` of all partners. -/
def dawn (r : Rules) (d : CardDuel) : CardDuel :=
  let turn := d.turn+1
  let d := {d with turn,moves := 0,answers := 0,chances := 0,fought := false,late := false,came := [],pause := r.both,passes := 0,stage := .main,war := none}
  let crew := d.crew
  let d := crew.foldl (init := d) fun d s => d.edit s fun p =>
    let most := min r.mana (p.most+1)
    {p with most,owed := 0,mana := most - p.owed + (if 1 < turn && turn ≤ d.width then r.early else 0),summons := r.summons,used := [],cast := 0,swung := false,thrift := [],field := p.field.map ({· with ready := true,struck := 0,met := [],turned := false,rested := false}),covers := if r.sources then p.covers.map ({· with rested := false}) else p.covers,sown := 0,sows := 0,retreated := false}
  let d := (d.after d.active).foldl (fun d t => if crew.contains t then d else d.edit t ({· with used := [],cast := 0})) d
  let d := d.mapSeats ({· with young := [],brought := [],landed := 0,spoke := false})
  -- Everybody faces the active player again.
  let d := if d.more.isEmpty then d else d.mapSeats ({· with facing := none,faced := false})
  let d := crew.foldl (init := d) fun d s => if (1 < turn || r.firstDraw) && !d.barred r s .turnDraw then d.draw r s 1 else d
  if r.stages && r.both then run r fuel {d with stage := .start,waking := true} else run r fuel (crew.foldl (fun d s => (d.listen r s .dawn).note r .dawn s 0) d)

private def record (r : Rules) (d : CardDuel) : CardDuel :=
  {d with log := {side := d.active,moves := d.moves,answers := d.answers,chances := d.chances,life := (d.a.life,d.b.life),lead := d.lead r,rest := d.more.map (·.life)} :: d.log}

/-- What holds until the end of the turn is over. Units whose control ends go back to their owner. -/
private def fade (r : Rules) (d : CardDuel) : CardDuel :=
  let back := d.fields.filterMap fun b => if b.guest.any fun t => (t.after true).isNone then some b.id else none
  let calm (b : Body) : Body :=
    let b := if b.swollen = 0 || b.health = 0 then {b with swollen := 0} else
      let most := (b.most-b.swollen).toNat
      {b with most,health := if b.swollen < 0 then min most (b.health+b.swollen.natAbs) else min most b.health,swollen := 0}
    if r.mends && 0 < b.health && !b.words.post then {b with health := b.most} else b
  let dry (p : Seat) : Seat := if r.sources then {p with pool := [],mana := 0} else p
  let f (p : Seat) : Seat := dry {p with vows := p.vows.filterMap (fun (t,x) => (t.after true).map (·,x)),bans := p.soon ++ p.long.map (·.2),soon := [],long := (p.long.filter (1 < ·.1)).map fun (n,b) => (n-1,b),spent := [],field := p.field.map fun b => {calm (b.expire true) with guest := b.guest.bind (·.after true)}}
  back.foldl (·.giveBack r ·) (d.mapSeats f)

/-- The active player ends the turn. -/
def endTurn (r : Rules) (d : CardDuel) : CardDuel :=
  let d := {d with stage := if r.stages then .finish else d.stage,ending := true,final := false,endless := d.endless || r.moves ≤ d.moves}
  run r fuel (if r.both then {d with pause := true,passes := 0} else d.dusk r)

/-- Record a duel that is over. If the turn has ended and nobody must decide, the next player begins. A player can be out at the start of the own turn, and then this turn ends too. `rounds` limits how often
that happens. -/
def settle (r : Rules) (d : CardDuel) (rounds : Nat := 20) : CardDuel :=
  if d.over then record r d else
  -- After the strike of one partner, the next one goes on.
  let d := if !d.joint || !d.final || d.choosing || d.window.isSome || d.ending then d else
    let d := d.edit d.active ({· with spoke := true})
    match d.crew.find? fun s => !(d.seat s).spoke with | some s => {d with active := s,final := false} | none => d
  let d := if d.final && !d.choosing && d.window.isNone && !d.ending then endTurn r d else d
  if d.over then record r d else
  if !d.ending || d.window.isSome || d.choosing then d else
  -- More cards in the hand than the rules allow go to the grave, one after the other.
  if let some s := d.crew.find? fun s => r.keep.any (· < (d.seat s).hand.length) then {d with active := s,choosing := true,shedding := true} else
  let d := {d with active := d.crew.headD d.active}
  let d := record r {d with ending := false}
  if r.turns ≤ d.turn then {d with result := some .tie} else
  -- A player with an extra turn goes on.
  let again := d.crew.find? fun s => 0 < (d.seat s).extra
  let more := again.isSome
  let d := d.edit (again.getD d.active) fun p => {p with extra := p.extra-1}
  let d := d.fade r
  let next := if more then d.active else if d.joint then d.queueUp.headD d.active else (d.after d.active).headD d.active
  -- The empty turns of players who are out count too.
  let d := dawn r {d with active := next,turn := d.turn+(if d.more.isEmpty || more then 0 else d.hops d.active next-1)}
  if d.over then record r d else
  match rounds with
  | 0 => d
  | rounds+1 => if (d.seat d.active).out then settle r d rounds else d

/-- The text of a card for its play, if its owner can use it with this target. -/
private def textOf (r : Rules) (d : CardDuel) (s : Side) (c : Card) (n : Nat) (t : Target) : Option (Ability × Nat) :=
  -- A unit without a legal target or without its condition still comes, but its text does nothing.
  (c.abilities.zipIdx.find? (·.1.moment == .play)).filter fun (a,k) => if a.aim == .none || a.defers then ready? r d s .hand 0 n k a else t != .none

/-- Play a card of the active player, from the hand or from its cover. The card leaves its place and the costs are paid before anybody can answer. -/
private def playCard (r : Rules) (d : CardDuel) (n : Nat) (t : Target) (paid : List (List Nat)) (cover : Option Nat := none) : CardDuel :=
  let s := d.active
  let cost := d.price r s n
  -- The card takes its changed cost along, and the next card pays the normal cost again.
  let d := if cover.isSome then d else d.edit s fun p => {p with costs := match d.costOf s n with | some k => p.costs.erase (n,k) | none => p.costs,thrift := p.thrift.filter fun x => !x.1.card r n}
  match r.cards[n]? with
  | none => d
  | some c =>
    if c.ground then
      let d := d.edit s fun p => {p.release n with sown := p.sown+1}
      match t with
      | .body id => (d.touch id fun b => {b with below := (s,n) :: b.below}).note r .sown s n id
      | _ => d.rack r s s n true
    else
    let d := if r.sources then (d.payHues? r s cost c.hues).getD d else d
    if let (some _,.body id) := (c.base,t) then
      (d.edit s fun p => {p.release n with mana := if 0 < r.mana then p.mana-cost else p.mana,cast := p.cast+1}).growInto r s id n
    else
    let text := textOf r d s c n t
    match d.payAll? r s .hand n 0 (c.pays ++ text.elim [] (·.1.pays)) paid with
    | none => d
    | some d =>
      let d := {d with late := d.late || d.fought}
      let d := match cover with
        | some id => if r.linger && c.stay != Stay.ground then d.touchCover id ({· with up := true}) else (d.unset? id).elim d (·.2.2)
        | none => d.edit s (·.release n)
      let d := d.edit s fun p => {p with mana := if 0 < r.mana then p.mana-cost else p.mana,cast := p.cast+1}
      let speak (source : Nat) : Option Link := text.map fun (a,k) => {owner := s,card := n,ability := k,source,paid := someOf (c.pays ++ a.pays) paid,target := if a.defers then none else some t,agreed := r.chain || !a.defers}
      match c.kind with
      | .unit =>
        let id := d.fresh
        let d := {d with fresh := id+1}.edit s fun p => {p with summons := p.summons-1}
        -- The own text comes before the texts of other units.
        let x : Attempt := {side := s,body := {c.body id n with place := ((d.free r s).head?).getD 0},text := speak id}
        if r.both then {d with attempt := some x} else d.arrive r x
      | _ =>
        let d := d.note r .casts s n
        if r.linger && c.stay != Stay.ground then
          let id := cover.getD d.fresh
          let d := if cover.isSome then d else d.rack r s s n true
          let d := d.touchCover id ({· with brief := c.stay == Stay.gone})
          ((speak id).elim d d.later).listen r s .cast
        else if c.stay == .secret then d.rack r s s n false
        else if c.stay == .gone then
          let d := if 0 < c.copies then d.inter r s [n] else d
          -- A spell acts before the units that listen to it.
          ((speak 0).elim d d.later).listen r s .cast
        else
          let id := d.fresh
          let d := d.rack r s s n true
          ((speak id).elim d d.later).listen r s .cast

/-- The unit or the cover that pays. In other zones the source is a card number, which can be equal to the number of a unit. -/
private def payer (zone : Zone) (source : Nat) : Nat := if zone matches .field | .set | .stand then source else 0

/-- Use an ability: pay for it, and turn a trap up. The answer holds the link. -/
private def useBy (r : Rules) (d : CardDuel) (s : Side) (zone : Zone) (id card k : Nat) (t : Target) (paid : List (List Nat)) : Option (CardDuel × Link) := do
  let a ← ability? r card k
  let c ← r.cards[card]?
  let column := if zone matches .set | .stand then d.column? r id else none
  let d ← d.payAll? r s zone card (payer zone id) a.pays paid
  let d := d.spend s a (a.key card k (payer zone id))
  let stays := c.stay.rests
  let hand := r.enters c zone a
  let source := if zone matches .field | .stand || (zone == .set && (stays || r.linger)) then id else if hand then d.fresh else 0
  let d ← if hand then (d.pick? s .hand card).map (·.rack r s s card true) else some d
  let d := if hand || (zone == .set && (stays || r.linger)) then d.touchCover source ({· with up := true,brief := !stays}) else if zone != .set then d else (d.unset? id).elim d fun (_,_,d) => d.inter r s [card]
  let thrown := zone == .hand && a.source == .set && !hand
  let d ← if thrown then (d.pick? s .hand card).map (·.inter r s [card]) else some d
  let d := if c.kind == .unit then d.note r .acts s card source else if thrown || zone == .set || hand || (r.sources && zone == .hand && a.pays.contains .self) then d.note r .casts s card else d
  return (d,{owner := s,card,ability := k,source,column,paid := someOf a.pays paid,target := if a.defers then none else some t,agreed := r.chain || !a.defers})

/-- A card stays on the table, and nobody hears that it fell. -/
def spare (d : CardDuel) (id : Nat) : CardDuel :=
  let d := (d.touch id fun b => {b with health := max 1 b.health}).touchCover id ({· with doomed := false})
  let gone (h : Heard) : Bool := h.id = id && (h.what == .slain || h.what == .broken)
  -- The newest event stands first, so the entry of the winner stands before the one of the loser.
  let clean := d.heard.foldr (init := ([] : List Heard)) fun h l => if gone h then {h with card := 0,id := 0,what := .leaves,tick := d.tick+1000000} :: l else
    match l with | x :: rest => if x.tick = d.tick+1000000 then (if h.what == .slays then rest else h :: rest) else h :: l | [] => [h]
  {d with heard := clean.filter (·.tick != d.tick+1000000)}

/-- Play one move of the player who must decide, without the change of turns. -/
private def advance (r : Rules) (d : CardDuel) (m : Move) : CardDuel :=
  let old := d
  let go (d : CardDuel) : CardDuel := run r fuel (told r .play old d)
  match d.window with
  | some s =>
    let d := {d with window := none}
    match m with
    | .use zone id card k t paid =>
      match useBy r d s zone id card k t paid with
      | none => d
      | some (d,l) =>
        let mine := d.acts s
        let d := {d with news := d.news+1,answers := (d.answers + if mine then 0 else 1),came := [],strike := d.strike.map Strike.ask,attempt := d.attempt.map Attempt.ask,passes := 0,
                          fight := d.fight.map fun (f : Fight) => {f with spent := f.spent || f.beat == Beat.count}}
        go {d with chain := l :: d.chain}
    | .face t => {d.face s t with window := some s}
    | _ => go (skip r d)
  | none =>
    if d.saving.isSome then
      let d := {d with choosing := false,saving := none}
      match d.rescue? r,m with
      | some (t,id,_),.use zone source card k _ paid =>
        match useBy r d t zone source card k .none paid with
        | none => go {d with refused := id :: d.refused}
        | some (d,l) => run r fuel (resolve r (told r .play old (d.spare id)) {l with target := some .none})
      | some (_,id,_),_ => go {d with refused := id :: d.refused}
      | none,_ => go d
    else if d.culling.isSome then
      let d := {d with choosing := false,culling := none}
      match d.cull? r with
      | none => go d
      | some (_,l) => go (d.remove r [match m with | .aim (.body id) => if l.contains id then id else l.getLastD 0 | _ => l.getLastD 0])
    else if let s :: rest := d.opening then
      match m with
      | .play n _ _ => d.layFirst r s n
      | _ =>
        -- A plan ends with the first units.
        if d.dream.isSome then {d with opening := rest} else
        if rest.isEmpty then dawn r {d with opening := [],choosing := false} else {d with opening := rest}
    else if let some s := d.leading then
      let d := {d with choosing := false,leading := none}
      go (match m with | .aim (.body id) => if (d.seat s).field.any (·.id = id) then d.setFront s id else d | _ => d)
    else if let some w := d.war.filter (·.ask) then
      let d := {d with choosing := false}
      match w.stage,m with
      | .block,.block b a => go {d with war := some {w with blocks := w.blocks ++ [(b,a)],ask := false}}
      | .order,.first k => match w.unsorted? d with
        | none => go {d with war := some {w with ask := false}}
        | some id =>
          let left := ((w.wall d id).map (·.id)).filter (!w.placed.contains ·)
          let placed := w.placed ++ (left[k]?).toList
          let left := left.eraseIdx k
          if 1 < left.length then go {d with war := some {w with placed,ask := false}} else
          go {d with war := some {w with blocks := (placed ++ left).map (·,id) ++ w.blocks.filter (·.2 != id),sorted := id :: w.sorted,placed := [],ask := false}}
      | .block,_ => go (blocked r d w (w.sound d))
      | _,_ => go {d with war := some {w with ask := false,sorted := (w.unsorted? d).toList ++ w.sorted}}
    else if d.shedding then
      let hand := (d.seat d.active).hand
      let card := match m with | .shed c => if hand.contains c then c else hand.headD 0 | _ => hand.headD 0
      let d := (d.pick? d.active .hand card).elim d fun d => (d.inter r d.active [card]).note r .discarded d.active card
      if r.keep.any (· < (d.seat d.active).hand.length) then d else go {d with choosing := false,shedding := false}
    else if d.choosing then
      let d := {d with choosing := false,swapped := false}
      match d.placing,d.forges with
      | x :: rest,_ =>
        let d := {d with placing := rest}
        go (match m with | .put place pose => d.lie r x place pose | _ => d)
      | [],x :: rest =>
        let d := {d with forges := rest}
        go (match m with | .build card recipe parts => d.construct r x.side card recipe parts | _ => d)
      | [],[] =>
        if !(d.ties r).isEmpty then
          let k := match m with | .first k => if k < (d.ties r).length then k else 0 | _ => 0
          go {d with waiting := (d.waiting[k]?).toList.map ({· with first := true}) ++ d.waiting.eraseIdx k}
        else if d.asking?.isNone && d.strike.any (·.again) then
          go {d with strike := match m,d.strike with
            | .attack _ t,some x => some {x with target := t,foes := (d.seat (x.foe d)).field.map (·.id),again := false,asked := true}
            | _,_ => none}
        else
        -- An effect that waits for the chain keeps a late target open.
        let set (l : Link) (t : Target) : Link := {l with agreed := true,target := if !d.resolving && r.chain && (ability? r l.card l.ability).any (fun a => a.defers) then none else some t}
        let change (l : List Link) : List Link := match m,l with | .aim t,l :: rest => set l t :: rest | _,_ :: rest => rest | _,[] => []
        go (if d.resolving then {d with chain := change d.chain} else {d with waiting := change d.waiting})
    else
      let s := d.active
      let count (d : CardDuel) : CardDuel := {d with moves := d.moves+1}
      let late (d : CardDuel) : CardDuel := {d with late := d.late || d.fought}
      match m with
      | .play n t paid => go (count (playCard r d n t paid))
      | .reveal id t paid => match d.cover? id with
        | none => d
        | some (_,c) => go (count (playCard r d c.card t paid (some id)))
      | .cover n paid =>
        let unit := (r.cards[n]?).filter (·.kind == .unit)
        match (d.payAll? r s .hand n 0 (unit.elim [] (·.pays)) paid).bind (·.pick? s .hand n) with
        | none => d
        | some d =>
          let id := d.fresh
          let d := (count (late {d with fresh := id+1})).edit s fun p => {p with cast := p.cast+1}
          match unit with
          | none => let d := {d with fresh := id}.rack r s s n false; if r.lanes || !d.heard.isEmpty then go d else d
          | some c =>
            let body := {c.body id n with pose := .hidden,place := ((d.free r s).head?).getD 0,since := d.turn}
            go (({d with placing := if r.spots.isEmpty then d.placing else d.placing ++ [({side := s,id,poses := [.hidden]} : Placing)]}.edit s fun p => {p with summons := p.summons-1,field := p.field ++ [body]}).note r .laid s n id)
      | .use zone id card k t paid =>
        match useBy r d s zone id card k t paid with
        | none => d
        | some (e,l) =>
          let e := late (count e)
          if !(ability? r card k).any (·.strike) then go (e.later l) else
          let e := {e with final := true}
          -- A unit in a daze can hurt itself in place of the strike.
          if d.dream.isSome || !(d.body? id).any (·.2.ails.contains .daze) then go (e.later l) else
          let (k,dice) := e.dice.roll 2
          let e := {e with dice,news := e.news+1}
          go (if k = 0 then e.later l else e.stumble r id)
      | .turn id => go (match d.body? id with
        | none => d
        | some (_,b) => (count (late d)).pose r id (if b.pose == .attack then .defense else .attack) |>.touch id ({· with turned := true}))
      | .build card recipe parts => go ((late (count d)).construct r s card recipe parts)
      | .hang n => match d.pick? s .hand n with
        | none => d
        | some d => go ((late (count d)).rack r s s n true d.turn 0 true)
      | .swing l => go ((swingBy r ((late (count d)).edit s fun p => {p with swung := true}) s l).getD d)
      | .block .. => d
      | .face t => d.face s t
      | .yield t => {d.edit s ({· with faced := true}) with active := t}
      | .retreat to_ => match d.front? s with
        | none => d
        | some b =>
          let l := (b.burns? r (b.toll r) []).getD []
          go (((late (count d)).unload r b.id l).setFront s to_ |>.edit s ({· with retreated := true}))
      | .attack id t =>
        let against := if d.more.isEmpty then [] else [(id,d.foe s)]
        if r.ranks then count {d with war := some (match d.war with | some w => {w with attackers := w.attackers ++ [(id,t)],against := w.against ++ against} | none => {attackers := [(id,t)],against})} else
        let d := count {d with fought := !r.stages || d.fought}
        let d := (d.body? id).elim d fun (_,b) => d.note r .attacks s b.card id
        go {(d.touch id fun b => {(if b.words.lurk then b.unlearn {lurk := true} else b) with ready := (b.words.double && b.struck = 0) || b.words.wide,struck := b.struck+1,turned := true,met := t.toList ++ b.met}) with
          strike := some {attacker := id,target := t,side := (against.head?).map (·.2),foes := (d.seat (d.foe s)).field.map (·.id)}}
      | .battle => go ({d with stage := .battle,pause := r.both,passes := 0,tick := d.tick+1}.note r .battle s 0)
      | .aim _ | .put .. | .first _ | .shed _ | .pass =>
        if let some w := d.war then
          -- The attack begins.
          let d := {d with war := some {w with stage := .block},fought := true,pause := r.both,passes := 0,tick := d.tick+1}
          go (w.attackers.foldl (init := d) fun d (id,_) => (d.body? id).elim d fun (_,b) =>
            (d.touch id fun b => {(if b.words.lurk then b.unlearn {lurk := true} else b) with rested := !b.words.watchful,struck := b.struck+1,turned := true}).note r .attacks s b.card id)
        else
        if r.stages && d.stage == .battle then go ({d with stage := .last,fought := true,pause := r.both,passes := 0,tick := d.tick+1}.note r .truce s 0) else
        endTurn r (told r .play old d)

/-- Play one move of the player who must decide. Give only moves of `legal`. Another move can change the state in a way that the rules do not allow. -/
def step (r : Rules) (d : CardDuel) (m : Move) : CardDuel :=
  if d.over then d else
  -- After another move, the player can turn to an opponent again.
  let d := if d.more.isEmpty || m matches .face _ then d else if d.joint && !(m matches .yield _) then d.mapSeats ({· with faced := false}) else if m matches .yield _ then d else d.edit d.turnOf ({· with faced := false})
  settle r (advance r d m)
/-- Play these moves one after the other. -/
def steps (r : Rules) (d : CardDuel) (moves : List Move) : CardDuel := moves.foldl (step r) d

/-! ## Start -/

/-- A list of cards with the cards beside it. -/
structure Deck where
  name : String
  cards : List Nat
  vault : List Nat := []
  /-- Cards that lie on the table from the start, such as a leader with an ability. They take a place. -/
  table : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- Draw a hand by chance. -/
def deal (n : Nat) (deck : List Nat) (dice : Lab.Dice) : List Nat × List Nat × Lab.Dice :=
  n.repeat (fun (hand,deck,dice) => match deck with
    | [] => (hand,deck,dice)
    | _ => let (k,dice) := Lab.Dice.roll dice deck.length; (deck.getD k 0 :: hand,deck.eraseIdx k,dice)) ([],deck,dice)

/-- Draw the first hand. Cards that `keep` refuses are replaced once, and they return to the deck after the new cards. -/
def open_ (r : Rules) (keep : Nat → Bool) (deck : List Nat) (n : Nat) (dice : Lab.Dice) : List Nat × List Nat × Lab.Dice :=
  let (hand,deck,dice) := deal n deck dice
  if !r.mulligan then (hand,deck,dice) else
  let (good,bad) := hand.partition keep
  let (more,deck,dice) := deal bad.length deck dice
  (more ++ good,bad ++ deck,dice)

/-- The first hand, and how often the player had to draw it again: in rules with `lead` it needs a card of `basics`. -/
def first (r : Rules) (keep : Nat → Bool) (deck : List Nat) (n : Nat) (dice : Lab.Dice) : Nat → (List Nat × List Nat × Lab.Dice) × Nat
  | 0 => (open_ r keep deck n dice,0)
  | more+1 =>
    let x := open_ r keep deck n dice
    if !r.lead || !(basics r x.1).isEmpty then (x,0) else let (y,k) := first r keep deck n x.2.2 more; (y,k+1)

/-- Set up a duel of all these players, who sit in the order of turns. Each deck comes with a test for the cards that its player keeps. In rules with `lead` all players first lay their units, and each
later player sees what the ones before laid. Each player gets one card for each hand that another player drew again more often. -/
def startTable (r : Rules) (l : List (Deck × (Nat → Bool))) (dice : Lab.Dice) : CardDuel :=
  let (rows,dice) := l.zipIdx.foldl (init := (([] : List (Deck × List Nat × List Nat × Nat)),dice)) fun (out,dice) ((x,keep),k) =>
    let ((hand,deck,dice),again) := first r keep x.cards (if k = 0 then r.hand else r.second) dice 100
    (out ++ [(x,hand,deck,again)],dice)
  let (rows,dice) := rows.foldl (init := (([] : List (Deck × List Nat × List Nat × Nat × List Nat)),dice)) fun (out,dice) (x,hand,deck,again) =>
    let (prizes,deck,dice) := deal r.prizes deck dice
    (out ++ [(x,hand,deck,again,prizes)],dice)
  let most := (rows.map (·.2.2.2.1)).foldl max 0
  let (seats,dice) := rows.zipIdx.foldl (init := (([] : List Seat),dice)) fun (out,dice) ((x,hand,deck,again,prizes),k) =>
    let (more,deck,dice) := deal (most-again) deck dice
    let marks := if k = 0 then r.purse else r.secondPurse ++ r.purse.filter fun x => !r.secondPurse.any (·.1 = x.1)
    (out ++ [{life := r.life,hand := more ++ hand ++ if k = 0 then [] else r.gift,deck,vault := x.vault,prizes,marks,team := r.teams.getD k 0,pooled := if r.bond then r.life else 0}],dice)
  let d : CardDuel := {a := seats.getD 0 default,b := seats.getD 1 default,more := seats.drop 2,dice,joint := r.joint}
  let d := l.zipIdx.foldl (fun d ((x,_),k) => x.table.foldl (·.rack r ⟨k⟩ ⟨k⟩ · true) d) d
  if r.lead then {d with opening := d.sides,choosing := true} else dawn r d

/-- Set up a duel of two. The first deck begins. -/
def start (r : Rules) (x y : Deck) (keepX keepY : Nat → Bool) (dice : Lab.Dice) : CardDuel := startTable r [(x,keepX),(y,keepY)] dice

end Gamelib.CardDuel
