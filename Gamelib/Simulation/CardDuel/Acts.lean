import Gamelib.Simulation.CardDuel.Front
import Gamelib.Simulation.CardDuel.Ranks

/-! What each effect and each cost of a duel does to the state, and which cards a player can choose for a cost. A target that has gone makes a step empty, and the other steps still happen. -/

namespace Gamelib.CardDuel

/-- Take the target from its place. The answer holds the player who owns the card, its number and the new state. `zone` is the zone of the aim. -/
private def seizeCard? (r : Rules) (d : CardDuel) (s : Side) (zone : Zone) : Target → Option (Side × Nat × CardDuel)
  | .body id => if (d.body? id).any (·.2.words.rooted) then none else (d.lift? r id).map fun (t,b,d) => (d.owner t b,b.card,d)
  | .cover id => (d.unset? id).map fun (t,c,d) => (t,c.card,d)
  | .card n steps => let o := d.past s steps; (d.pick? o zone n).map fun d => (o,n,d)
  | _ => none

/-- Move the target to another zone. A unit with the word `lost` leaves the game in place of it. -/
private def carry (r : Rules) (d : CardDuel) (s : Side) (zone : Zone) (t : Target) (f : CardDuel → Side → Nat → CardDuel) : CardDuel :=
  let lost : Bool := match t with | .body id => (d.body? id).any (·.2.words.lost) | _ => false
  (seizeCard? r d s zone t).elim d fun (o,n,d) => if lost then d.expel r o [n] else f d o n

/-- `carry` to a hand or a deck. Cards hear it if the target was on the table. -/
private def back (r : Rules) (d : CardDuel) (s : Side) (zone : Zone) (t : Target) (f : CardDuel → Side → Nat → CardDuel) : CardDuel :=
  carry r d s zone t fun d o n => let d := f d o n; match t with
    | .body id | .cover id => if (r.cards[n]?).any fun c => 0 < c.copies || c.vault then d.note r .returned o n id else d
    | _ => d

/-- The cards that belong to a card in play go below it. -/
private def bed (r : Rules) (d : CardDuel) (id : Nat) (owner : Side) (card : Nat) : CardDuel :=
  if (d.body? id).isNone then d.inter r owner [card] true else d.touch id fun b => {b with below := (owner,card) :: b.below}

/-- Send a spell or a trap from the table to the grave. -/
def scrap (r : Rules) (d : CardDuel) (id : Nat) : CardDuel := (d.unset? id).elim d fun (s,c,d) => d.inter r s [c.card] true

private def Pose.of : Pose → Body → Body := fun p b => {b with pose := p}

/-- Turn a unit. If it shows its face for the first time, cards can hear it. -/
def pose (r : Rules) (d : CardDuel) (id : Nat) (to_ : Pose) : CardDuel :=
  match d.body? id with
  | none => d
  | some (s,b) =>
    let d := d.touch id to_.of
    let d := if b.pose == to_ then d else d.note r .turns s b.card id
    if b.pose == .hidden && to_ != .hidden then d.note r .flips s b.card id else d

/-! ## Costs -/

/-- Cards of a player return to the deck, or to the vault. -/
def refile (r : Rules) (d : CardDuel) (o : Side) (n : Nat) : CardDuel := match r.cards[n]? with
  | none => d
  | some c => if c.vault then (d.edit o fun p => {p with vault := n :: p.vault}).note r .stored o n else if c.copies = 0 then d else d.edit o fun p => {p with deck := n :: p.deck}.stir

/-- A card leaves the game face down. -/
def lose (d : CardDuel) (s : Side) (n : Nat) : CardDuel := d.edit s fun p => {p with gone := n :: p.gone}

/-- The matching cards that a cost takes, the lowest worth first. Lots decide between cards of equal worth. -/
def cheapest (r : Rules) (d : CardDuel) (l : List Nat) (n : Nat) : List Nat := (d.sortBy (fun c => (r.cards[c]?).elim 0 (·.worth)) l).take n

/-- The cards that can pay for `use` and `banish`: numbers on the table, or numbers of cards. -/
def payers (r : Rules) (p : Seat) (from_ zone : Zone) (self id : Nat) (f : Filter) : List Nat := match zone with
  | .field => (p.field.filter fun b => b.id != id && !b.words.precious && f.body r b).map (·.id)
  | .set | .stand => (p.covers.filter fun c => c.id != id && c.up == (zone == .stand) && f.card r c.card).map (·.id)
  | z => (if from_ = z then (p.pile z).erase self else p.pile z).filter (f.card r)

/-- All sets of cards for `Pay.total`, the ones with the lowest worth first. -/
def totals (r : Rules) (d : CardDuel) (p : Seat) (from_ zone : Zone) (self id key least most : Nat) (f : Filter) : List (List Nat) :=
  let table := zone matches .field | .set | .stand
  let card (k : Nat) : Option Card := (if table then ((d.body? k).map (·.2.card)).or ((d.cover? k).map (·.2.card)) else some k).bind (r.cards[·]?)
  let value (k : Nat) : Nat := ((if zone == .field then (d.body? k).bind (·.2.fact? r key) else (card k).bind (·.fact? key)).elim 1 Int.toNat)
  let worth (k : Nat) : Nat := (card k).elim 0 (·.worth)
  -- `left` is the sum of the cards that follow. The last number bounds the search.
  let rec go : List Nat → List Nat → Nat → List (List Nat) × Nat → List (List Nat) × Nat
    | [],_,_,out => out
    | x :: rest,picked,sum,(out,fuel) =>
      if fuel = 0 || 200 ≤ out.length || sum + value x + (rest.map value).sum < least then (out,fuel-1) else
      let now := sum+value x
      let next := if value x = 0 || most < now then (out,fuel-1)
        else if least ≤ now then (if picked.all fun y => now < least+value y then ((x :: picked).reverse :: out,fuel-1) else (out,fuel-1))
        else go rest (x :: picked) now (out,fuel-1)
      go rest picked sum next
  (go (d.sortBy worth (payers r p from_ zone self id f)) [] 0 ([],20000)).1.reverse.eraseDups

/-- A ban on `Touch.grave` or `Touch.exile` stops this cost. -/
private def Pay.stopped (r : Rules) (s : Side) (from_ : Zone) (d : CardDuel) (c : Pay) : Bool :=
  let (grave,exile) := match c with
    | .use .grave .. | .many .grave .. | .total .grave .. | .deck .grave .. => (true,c matches .use .. | .many .. | .total ..) | .self => (from_ == .grave,from_ == .grave) | .banish z .. | .vanish z .. | .lot z .. => (z == .grave,true) | .top _ lost => (false,lost) | _ => (false,false)
  (grave && d.barred r s (.touch .grave)) || (exile && d.barred r s (.touch .exile))

/-- Pay one cost, or answer `none` if the player cannot. `self` is the card number and `id` the unit or the cover. `picked` names the cards, and without it the cards with the lowest worth go. -/
def Pay.run? (r : Rules) (s : Side) (from_ : Zone) (self id : Nat) (d : CardDuel) (c : Pay) (picked : List Nat := []) : Option CardDuel :=
  if c.stopped r s from_ d then none else
  let p := d.seat s
  let choose (zone : Zone) (n : Nat) (f : Filter) (p : Seat := p) : Option (List Nat) :=
    let all := payers r p from_ zone self id f
    let l := if !picked.isEmpty then picked else match zone with
      | .field | .set | .stand =>
        let card (k : Nat) := ((d.body? k).map (·.2.card)).or ((d.cover? k).map (·.2.card))
        let w (k : Nat) := ((card k).bind (r.cards[·]?)).elim 0 (·.worth)
        (d.sortBy w all).take n
      | _ => cheapest r d all n
    if l.length = n && l.all fun x => l.count x ≤ all.count x then some l else none
  let strip (zone : Zone) (l : List Nat) : CardDuel := l.foldl (fun d n => (d.pick? s zone n).getD d) d
  -- Cards of a zone go to the grave, or out of the game from there.
  let use (zone : Zone) (l : List Nat) : CardDuel := match zone with
    | .field => (l.foldl (fun d id => (d.body? id).elim d fun (t,b) => d.note r .offered t b.card id) d).remove r l
    | .set | .stand => l.foldl (fun d id => d.scrap r id) d
    -- Cards that are in the grave leave the game.
    | .grave => (strip zone l).expel r s l
    | .hand => l.foldl (fun d n => d.note r .discarded s n) ((strip zone l).inter r s l)
    | _ => (strip zone l).inter r s l
  match c with
  | .mana n => if r.sources then d.payHues? r s n [] else if n ≤ p.mana then some (d.edit s fun p => {p with mana := p.mana-n}) else none
  | .life n => if n < p.life then some (d.edit s fun p => {p with life := p.life-n}) else none
  | .half => some (d.edit s fun p => {p with life := p.life - p.life/2})
  | .use zone n f => (choose zone n f).map (use zone)
  | .many zone least most f => if picked.isEmpty then (choose zone least f).map (use zone) else if picked.length < least || most < picked.length then none else (choose zone picked.length f).map (use zone)
  | .vanish zone n f => (choose zone n f).map fun l => match zone with
    | .field => l.foldl (fun d id => (d.lift? r id).elim d fun (t,b,d) => d.lose (d.owner t b) b.card) d
    | .set | .stand => l.foldl (fun d id => (d.unset? id).elim d fun (t,c,d) => d.lose t c.card) d
    | _ => l.foldl (fun d n => d.lose s n) (strip zone l)
  | .lot zone least most step false =>
    let l := if picked.isEmpty then cheapest r d ((d.seat s).pile zone) least else picked
    if l.length < least || most < l.length || (l.length-least) % max 1 step != 0 then none else l.foldlM (fun d c => (d.pick? s zone c).map (·.lose s c)) d
  | .lot zone least most step true =>
    let n := match picked with | [] => least | k :: _ => k
    let l := (d.seat s).pile zone
    if l.length < n || n < least || most < n || (n-least) % max 1 step != 0 then none else some (n.repeat (fun d =>
      let l := (d.seat s).pile zone
      -- A plan does not know which cards go.
      let (k,dice) := if d.dream.isSome then (l.idxOf (d.expectCard l),d.dice) else d.dice.roll l.length
      let c := l.getD k 0
      (({d with dice,news := d.news+1} : CardDuel).pick? s zone c).elim d (·.lose s c)) d)
  | .total zone key least most f =>
    let sets := totals r d p from_ zone self id key least most f
    (if picked.isEmpty then sets.head? else if sets.any (·.mergeSort == picked.mergeSort) then some picked else none).map (use zone)
  | .summon => if 0 < p.summons then some (d.edit s fun p => {p with summons := p.summons-1}) else none
  | .spend key n => let k := (p.marks.lookup key).getD 0; if k < n then none else some (d.edit s fun p => {p with marks := (key,k-n) :: p.marks.filter (·.1 != key)})
  | .rule k => (r.customs[k]?).bind (·.pay d s id)
  | .tap => match d.body? id with
    | some (_,b) => if b.rested || !(b.ready || b.words.swift) then none else some (d.touch id ({· with rested := true}))
    | none => (d.cover? id).bind fun (_,c) => if c.rested then none else some (d.touchCover id ({· with rested := true}))
  | .tint n hues => d.payHues? r s n hues
  | .surge least most =>
    let n := match picked with | [] => least | k :: _ => k
    if n < least || most < n then none else if r.sources then d.payHues? r s n [] else if n ≤ p.mana then some (d.edit s fun p => {p with mana := p.mana-n}) else none
  | .unload n hues => ((d.body? id).bind (·.2.burns? r n hues)).map (d.unload r id)
  | .wound n => (d.body? id).bind fun (_,b) => if n ≤ b.health then some (d.touch id ({· with health := b.health-n})) else none
  | .force n => (d.body? id).bind fun (_,b) => if n ≤ b.force then some (d.touch id (·.lend .stay {attack := -(n : Int)})) else none
  | .banish zone n f => (choose zone n f).map fun l => match zone with
    | .field => l.foldl (fun d id => (d.lift? r id).elim d fun (t,b,d) => d.expel r (d.owner t b) [b.card]) d
    | .set | .stand => l.foldl (fun d id => (d.unset? id).elim d fun (t,c,d) => d.expel r t [c.card]) d
    | _ => (strip zone l).expel r s l
  | .detach n => match d.body? id with
    | some (_,b) => if b.below.length < n then none else some ((d.touch id fun b => {b with below := b.below.drop n}).interBelow r (b.below.take n))
    | none => none
  | .prey n f => (choose .field n f (d.seat (d.foe s))).map fun l => (l.foldl (fun d id => (d.body? id).elim d fun (t,b) => d.note r .offered t b.card id) d).remove r l
  | .show n f => (choose .hand n f).map fun l => d.edit s fun p => {p with seen := l ++ l.foldl (·.erase ·) p.seen}
  | .deck zone n f => (choose zone n f).map fun l => match zone with
    | .field => l.foldl (fun d id => (d.lift? r id).elim d fun (t,b,d) => if b.words.lost then d.expel r (d.owner t b) [b.card] else d.refile r (d.owner t b) b.card) d
    | .set | .stand => l.foldl (fun d id => (d.unset? id).elim d fun (t,c,d) => d.refile r t c.card) d
    | _ => l.foldl (fun d n => d.refile r s n) (strip zone l)
  | .top n lost => if p.deck.length < n then none else
    if !lost then some (d.mill r s n) else some (n.repeat (fun d => (d.next? r s).elim d fun (c,d) => d.edit s fun p => {p with gone := c :: p.gone}) d)
  | .unmark key n => let k := d.marksOf id key; if k < n then none else some (d.setMarks id key (k-n))
  | .self => match from_ with
    | .field => if p.field.any (·.id = id) then some (((d.body? id).elim d fun (t,b) => d.note r .offered t b.card id).remove r [id]) else none
    | .set | .stand => if p.covers.any (·.id = id) then some (d.scrap r id) else none
    | .grave => (d.pick? s .grave self).map (·.expel r s [self])
    | .hand => (d.pick? s .hand self).map (fun d => (d.inter r s [self]).note r .discarded s self)
    | _ => none

/-- Pay all costs. `picked` holds one list of cards for each cost. -/
def payAll? (r : Rules) (s : Side) (from_ : Zone) (self id : Nat) (d : CardDuel) (l : List Pay) (picked : List (List Nat) := []) : Option CardDuel :=
  if picked.isEmpty then l.foldlM (fun d p => p.run? r s from_ self id d) d else
  (l.zipIdx).foldlM (fun d (p,i) => p.run? r s from_ self id d (picked.getD i [])) d

/-! ## Effects -/

/-- The ability of the same card that goes on after this link, with the targets of this link. -/
private def follower (l : Link) (k : Nat) : Link :=
  {owner := l.owner,card := l.card,ability := k,source := l.source,about := l.about,owes := true,kept := (l.target.getD .none).all ++ l.kept,cards := l.cards,force := l.mine+l.force,paid := l.paid,size := l.size}

/-- The same targets of the player `s`, seen from the player `t`. -/
private def Target.mirror (d : CardDuel) (s t : Side) : Target → Target | .card n steps => .card n (d.hops t (d.past s steps)) | .also x y => .also (x.mirror d s t) (y.mirror d s t) | x => x

/-- A player faces this opponent for one step of a text. -/
private def against (d : CardDuel) (s t : Side) (f : CardDuel → CardDuel) : CardDuel :=
  if d.more.isEmpty then f d else
  let was := (d.seat s).facing
  (f (d.edit s ({· with facing := some t}))).edit s ({· with facing := was})

/-- The turns that still end before the next turn of a player, after the one that goes on. -/
def waits (d : CardDuel) (s : Side) : Nat :=
  if !d.joint then if s = d.active then (d.sides.length)-1 else (d.after d.active).idxOf s else
  -- Partners end one turn together.
  d.queueUp.findIdx (d.allied s ·)

/-- The effect with a change of the time for which it holds. -/
private def Effect.timed (f : Span → Span) : Effect → Effect
  | .seize x => .seize (f x) | .lend a b t l x => .lend a b t l (f x) | .lendAll w g a b t x => .lendAll w g a b t (f x) | .lendBy c a b x => .lendBy c a b (f x) | .times n k x => .times n k (f x)
  | .lock w b x => .lock w b (f x) | .outlaw w x => .outlaw w (f x) | .vow k x => .vow k (f x) | .become l x => .become l (f x) | .copy x => .copy (f x) | .dull x => .dull (f x)
  | .equal c h x => .equal c h (f x) | .hollow w x => .hollow w (f x) | e => e

/-- A number for the text of this link. The targets come before the source. -/
def Count.of (c : Count) (r : Rules) (d : CardDuel) (l : Link) : Nat :=
  let sum (f : Body → Nat) : Nat := ((l.target.getD .none).all.map fun (t : Target) => match t with | .body id => (d.body? id).elim 0 (fun x => f x.2) | _ => 0).sum
  let aimed := (l.target.getD .none).all.any (· matches .body _)
  match c with
  | .force => if aimed then sum (·.force) else c.read r d l.owner l.source
  | .wall => if aimed then sum (·.wall) else c.read r d l.owner l.source
  | .fuel => if aimed then ((l.target.getD .none).all.map fun t => match t with | .body id => Count.fuel.read r d l.owner id | _ => 0).sum else c.read r d l.owner l.source
  | .fact key => if aimed then sum fun b => (b.fact? r key).elim 0 (·.toNat) else c.read r d l.owner l.source
  | .health => if aimed then sum (·.health) else c.read r d l.owner l.source
  | .event => l.size
  | .kept => l.kept.length
  | .keptForce => l.force
  | .chain => d.chain.length+1
  | .paid => l.paid
  | .bundles n => l.paid / max 1 n
  | c => c.read r d l.owner l.source

/-- The effect with numbers that are `k` times as large, or `none` if it has no number that grows. -/
def Effect.scale (k : Nat) : Effect → Option Effect
  | .hurt n => some (.hurt (k*n)) | .hurtAll w n => some (.hurtAll w (k*n)) | .burn n => some (.burn (k*n)) | .heal n => some (.heal (k*n)) | .bleed n => some (.bleed (k*n)) | .draw n => some (.draw (k*n))
  | .drop n => some (.drop (k*n)) | .mill w n => some (.mill w (k*n)) | .grow a h x => some (.grow (a*k) (h*k) x) | .growAll a h => some (.growAll (a*k) (h*k)) | .make c n => some (.make c (k*n)) | .give c n => some (.give c (k*n))
  | .peek n secret w => some (.peek (k*n) secret w) | .sink n => some (.sink (k*n)) | .mana n => some (.mana (k*n)) | .summons n => some (.summons (k*n)) | .mark key n => some (.mark key (k*n)) | .markOn key n => some (.markOn key (k*n))
  | .lend a h x f span => some (.lend (a*k) (h*k) x (f.map fun (y,n) => (y,n*k)) span) | .lendAll w f a h x span => some (.lendAll w f (a*k) (h*k) x span)
  | .smite n => some (.smite (k*n)) | .swell a h => some (.swell (a*k) (h*k)) | .unload n => some (.unload (k*n)) | .flow n => some (.flow (k*n)) | .claim n => some (.claim (k*n)) | .sow n => some (.sow (k*n))
  | .mend n => some (.mend (k*n)) | .armor n => some (.armor (k*n)) | .splash w n => some (.splash w (k*n)) | .crystals n => some (.crystals (n*k)) | .gain key n => some (.gain key (k*n)) | .flank e => (e.scale k).map .flank | .each e => (e.scale k).map .each
  | _ => none

/-- Free places for one more spell or trap. Without `lanes` the answer is `[0]` as long as there is room. -/
def slotsOf (r : Rules) (d : CardDuel) (s : Side) : List Nat :=
  let l := (d.seat s).covers.filter fun c => (r.cards[c.card]?).all fun c => c.stay != .ground && !c.ground
  if r.covers ≤ l.length+d.lessRoom r s false then [] else if !r.lanes then [0] else (List.range r.covers).filter fun k => !l.any (·.place = k)

/-- Put a card to the spells and traps of the player `s`. A card for the ground takes the place of the old one, and a card without a place goes to the grave of its owner. -/
def rack (r : Rules) (d : CardDuel) (s o : Side) (card : Nat) (up : Bool) (turn : Nat := d.turn) (host : Nat := 0) (scale : Bool := false) : CardDuel :=
  let ground := (r.cards[card]?).any (·.stay == .ground)
  let old := if !ground || !up then [] else (((d.seat s).covers ++ if r.common then (d.after s).flatMap fun t => (d.seat t).covers else []).filter fun x => x.up && (r.cards[x.card]?).any (·.stay == .ground)).map (·.id)
  let d := old.foldl (·.scrap r ·) d
  if ground || (r.cards[card]?).any (·.ground) || !(d.slotsOf r s).isEmpty then
    let id := d.fresh
    let ask := r.lanes && !ground
    let place := if ask then ((d.slotsOf r s).head?).getD 0 else 0
    let d := if !up then d.note r .laid s card id else if (r.cards[card]?).any (·.ground) then d.note r .sown s card id else d
    ({d with fresh := id+1,placing := if ask then d.placing ++ [({side := s,id} : Placing)] else d.placing} : CardDuel).edit s fun p => {p with covers := p.covers ++ [{id,card,turn,up,host,scale,place,stolen := d.hops s o}]}
  else d.inter r o [card] true

/-- With `Rules.linger`, the spells and traps of a chain that has ended go to the grave. -/
def clear (r : Rules) (d : CardDuel) : CardDuel :=
  if !r.linger then d else (d.around d.active).foldl (init := d) fun d s => ((d.seat s).covers.filter (·.brief)).foldl (init := d) fun d c =>
    (d.unset? c.id).elim d fun (o,_,d) => if (r.cards[c.card]?).any (0 < ·.copies) then d.inter r o [c.card] else d

/-- Abilities of a player that can save this card of the player from its end, without a limit for the number of times: the zone, the unit or the cover, the card and the ability. `ok` tests one of them. -/
def savers (r : Rules) (d : CardDuel) (t : Side) (id : Nat) (ok : Zone → Nat → Nat → Nat → Ability → Bool) : List (Zone × Nat × Nat × Nat) :=
  let p := d.seat t
  let fits (z : Zone) (source card : Nat) : List (Zone × Nat × Nat × Nat) := ((r.cards[card]?).elim [] (·.abilities)).zipIdx.filterMap fun (a,k) => match a.moment with
    | .instead self f =>
      let hit := if self then source = id else source != id && (d.body? id).any fun x => f.body r x.2
      if a.source == z && hit && ok z source card k a then some (z,source,card,k) else none
    | _ => none
  p.field.flatMap (fun b => if b.speaks then fits .field b.id b.face else []) ++ p.covers.flatMap (fun c => if c.up then fits .stand c.id c.card else fits .set c.id c.card) ++
    ([Zone.hand,.grave,.exile]).flatMap fun z => (p.pile z).eraseDups.flatMap (fits z 0)

/-- A ban holds for a time. -/
def Seat.forbid (q : Seat) (b : Ban) : Span → Seat
  | .stay => {q with always := b :: q.always} | .next => {q with bans := b :: q.bans,soon := b :: q.soon} | .round => {q with bans := b :: q.bans,soon := b :: q.soon}
  | .ends (n+1) => {q with bans := b :: q.bans,long := (n+1,b) :: q.long} | _ => {q with bans := b :: q.bans}

/-- Put a link on the chain, or let it wait without one. -/
private def enqueue (r : Rules) (d : CardDuel) (x : Link) : CardDuel := if r.chain then {d with chain := x :: d.chain} else {d with waiting := x :: d.waiting}
/-- The number of the card of a target. -/
private def cardOf? (d : CardDuel) : Target → Option Nat
  | .card n _ => some n | .body id => (d.body? id).map (·.2.card) | .cover id => (d.cover? id).map (·.2.card) | _ => none
/-- Nothing cancels a link with this ability. -/
private def sure (r : Rules) (x : Link) : Bool := (ability? r x.card x.ability).any (·.sure)

/-- What one step of a text knows: its link, the zones of its targets and of its card, and the duel before it. `s` is the player who owns the link, and `all` holds the targets that the step can change. -/
private structure Step where
  r : Rules
  l : Link
  zone : Zone
  from_ : Zone
  d : CardDuel
  s : Side
  all : List Target

namespace Step
/-- Effects of another player do nothing to an immune unit. -/
private def spares (r : Rules) (l : Link) (d : CardDuel) (b : Body) (t : Side) : Bool := (t = l.owner || !b.words.immune) && !d.kept r b.id false l.owner (·.card r l.card) true
private def of (r : Rules) (l : Link) (zone from_ : Zone) (d : CardDuel) : Step :=
  {r,l,zone,from_,d,s := l.owner,all := (l.target.getD .none).all.filter fun | .body id => (d.body? id).all fun (t,b) => spares r l d b t | _ => true}
variable (x : Step)
private def free (b : Body) (t : Side) : Bool := spares x.r x.l x.d b t
/-- One step for each target. -/
private def each (f : CardDuel → Target → CardDuel) : CardDuel := x.all.foldl f x.d
/-- One step for each unit among the targets, or for the source if there is no target. -/
private def own (f : CardDuel → Nat → CardDuel) : CardDuel :=
  if (x.l.target.getD .none) == .none then f x.d x.l.source else x.all.foldl (fun d t => match t with | .body id => f d id | _ => d) x.d
private def units (w : Whose) (f : Body → Body) : CardDuel :=
  (w.sides x.d x.s).foldl (fun d p => d.edit p fun q => {q with field := q.field.map fun b => if !b.traits.gear && x.free b p then f b else b}) x.d
/-- What a lasting effect saves from this effect. -/
private def safe (b : Body) : Bool := x.d.kept x.r b.id false x.s (·.card x.r x.l.card)
private def fell (b : Body) : Body := if x.safe b then b else b.fell
private def wound (r : Rules) (n : Nat) (venom : Bool) (b : Body) : Body := if r.clash && x.safe b then b else CardDuel.wound r n venom b
/-- A unit that loses its last health by an effect is destroyed. -/
private def broken (f : CardDuel) : CardDuel := if !x.r.watch then f else
  x.d.sides.foldl (fun e t => (e.seat t).field.foldl (fun e b => if b.health = 0 && (x.d.body? b.id).any (·.2.health != 0) then e.note x.r .broken t b.card b.id else e) e) f
/-- Units tell which damage they took, and then whether they fall. -/
private def bled (was f : CardDuel) : CardDuel := if !x.r.watch || x.r.clash then f else
  x.d.sides.foldl (fun e t => (e.seat t).field.foldl (fun e b => match was.body? b.id with
    | some (_,y) => if b.health < y.health then e.note x.r .hurt t b.card b.id (y.health-b.health) else e | none => e) e) f
private def burn (d : CardDuel) (t : Side) (n : Nat) : CardDuel := if n = 0 || d.barred x.r t .burns then d else (d.hit t (d.halved x.r t n)).note x.r .burned t 0 0 (d.halved x.r t n)
/-- A cover that an ability can save waits for the decision of its player. -/
private def trash (d : CardDuel) (id : Nat) : CardDuel := (d.cover? id).elim d fun (t,c) =>
  if (d.savers x.r t id fun _ _ _ _ _ => true).isEmpty then (d.scrap x.r id).note x.r .broken t c.card id else (d.touchCover id ({· with doomed := true})).note x.r .broken t c.card id
/-- A search for any card stays secret, and a search for a kind of card shows it. -/
private def shown : Bool := match (ability? x.r x.l.card x.l.ability).map (·.aim) with | some (Aim.card _ f _) => f != {} | _ => false
/-- The changed copy of an attack against another unit. -/
private def turnTo (id : Nat) : CardDuel := let side := (x.d.body? id).map (·.1); {x.d with strike := x.d.strike.map ({· with target := some id,side}),fight := x.d.fight.map ({· with target := some id,side})}
/-- What the design does to damage and healing. -/
private def scaled (n : Nat) : Nat := if n = 0 || !x.r.watch || x.r.customs.isEmpty then n else
  (x.d.auras x.r (·.rule.isSome)).foldl (fun n (t,id,_,y) => if (y.whose.sides x.d t).contains x.s && y.filter.card x.r x.l.card then (y.rule.bind (x.r.customs[·]?)).elim n (·.scale x.d t id n) else n) n
/-- The damage of an effect with the lasting effects that change it. -/
private def power (n : Nat) : Nat := x.scaled <| if n = 0 || !x.r.watch then n else
  ((x.d.auras x.r (·.power != 0)).foldl (fun (n : Int) (t,id,_,y) => if (y.whose.sides x.d t).contains x.s && y.filter.card x.r x.l.card then n + y.power*(y.by_.elim 1 fun k => k.read x.r x.d t id : Nat) else n) n).toNat

/-- Damage, healing and the end of units. -/
private def harm (x : Step) (e : Effect) : CardDuel :=
  let {r,l,d,..} := x
  let s := x.s; let free := x.free; let all := x.all; let each := x.each; let units := x.units; let fell := x.fell; let wound := x.wound
  let broken := x.broken; let bled := x.bled; let burn := x.burn; let trash := x.trash; let scaled := x.scaled; let power := x.power
  match e with
  | .hurt n => let n := power n; broken <| bled d <| each fun d t => match t with
    | .body id => d.touch id (wound r n false)
    | .player p => burn d p n
    | _ => d
  | .hurtAll w n => broken <| bled d (units w (wound r (power n) false))
  | .burn n => burn d (d.foe s) (power n)
  | .burnBy c n => burn d (d.foe s) (power (n*c.of r d l))
  | .heal n => d.heal r s (scaled n)
  | .bleed n => burn d s n
  | .destroy => broken <| each fun d t => match t with
    | .body id => d.touch id fell
    | .cover id => trash d id
    | _ => d
  | .destroyAll w => broken (units w fell)
  | .smite n =>
    let n := power n
    if (l.target.getD .none) == .none then ((d.front? (d.foe s)).elim d fun b => if free b (d.foe s) then d.smite r l.source b.id n else d) else
      all.foldl (fun d t => match t with | .body id => d.smite r l.source id n | _ => d) d
  | .splash w n =>
    let n := power n
    let d' := broken <| bled d (units w fun b => if all.contains (.body b.id) then b else wound r n false b)
    (w.sides d s).foldl (fun d p => if all.contains (.player p) then d else burn d p n) d'
  | .split n w => broken <| (power n).repeat (fun d =>
      let units : List Target := (w.sides d s).flatMap fun p => ((d.seat p).field.filter fun b => 0 < b.health && !b.traits.gear && free b p).map (.body ·.id)
      let l : List Target := units ++ (w.sides d s).map .player
      let (k,dice) := if d.dream.isSome then (((d.expect? l).map l.idxOf).getD 0,d.dice) else d.dice.roll l.length
      let d := {d with dice,news := d.news+1}
      match l[k]? with | some (.body id) => bled d (d.touch id (wound r 1 false)) | some (.player p) => burn d p 1 | _ => d) d
  | .brawl =>
    let ids := (l.target.getD .none).all.filterMap fun | .body id => some id | _ => none
    match (if ids.length = 1 then l.source :: ids else ids) with
    | [x,y] => match d.body? x,d.body? y with
      | some (t,a),some (u,b) =>
        let e := (if free b u then d.touch y (wound r a.force a.words.venom) else d)
        let e := (if free a t then e.touch x (wound r b.force b.words.venom) else e)
        let e := broken (bled d e)
        let e := if a.words.drain then e.heal r t a.force else e
        if b.words.drain then e.heal r u b.force else e
      | _,_ => d
    | _ => d
  | .mend n => let n := scaled n; each fun d t => match t with
    | .body id => (d.body? id).elim d fun (p,b) =>
      let k := if b.health = 0 then 0 else min n (b.most-b.health)
      if k = 0 then d else let d := d.touch id ({· with health := b.health+k}); if r.clash then d else d.note r .mended p b.card id k
    | .player p => d.heal r p n
    | _ => d
  | .armor n => d.edit s fun p => {p with armor := p.armor+n}
  | .halve w => (d.heads r (w.sides d s)).foldl (fun d p => d.edit p fun p => {p with life := p.life - p.life/2}) d
  | .fix w n => (d.heads r (w.sides d s)).foldl (fun d t => d.edit t ({· with life := n})) d
  | _ => d

/-- Cards that change their zone. -/
private def move (x : Step) (e : Effect) : CardDuel :=
  let {r,l,zone,from_,d,..} := x
  let s := x.s; let each := x.each; let own := x.own; let shown := x.shown
  match e with
  | .draw n => if d.barred r s .draw then d else d.draw r s n
  | .drop n => d.discard r (d.foe s) n
  | .bounce => each fun d t => match t with
    | .body _ => back r d s zone t fun d o n => d.home r o n true
    | .cover _ => back r d s zone t fun d o n => d.home r o n
    | _ => d
  | .call => each fun d t => match t with
    | .card n steps => if d.shut r s n then d else (d.pick? (d.past s steps) zone n).elim d (·.land r s n false zone steps)
    | _ => d
  | .enlist => each fun d t => match t with
    | .card n _ => match r.cards[n]? with
      | none => d
      | some c => if c.kind != .unit || zone != .hand || d.outlawed s n || d.crowded r s n || (r.watch && d.barred r s (.play .unit)) then d else
        match (d.payAll? r s .hand n 0 c.pays).bind (·.pick? s .hand n) with
        | none => d
        | some e => match e.free r s with
          | [] => d
          | spot :: _ => ({e with fresh := e.fresh+1,placing := if r.lays then e.placing ++ [({side := s,id := e.fresh,poses := [.attack,.defense]} : Placing)] else e.placing} : CardDuel).enterBody r s c {c.body e.fresh n with place := spot}
    | _ => d
  | .restore => each fun d t => match t with
    | .card n steps => let o := d.past s steps; if d.shut r o n then d else (d.pick? o zone n).elim d (·.land r o n false zone)
    | _ => d
  | .take => each fun d t => match t with
    -- A named card shows itself on its way to the hand.
    | .card .. => if zone == .deck && d.barred r s .search then d else carry r d s zone t fun d o n => (d.home r o n (zone != .deck || shown)).note r .found o n
    | _ => d
  | .bury => each fun d t => match t with | .none | .link _ => d | t => carry r d s zone t fun d o n => (d.inter r o [n] (t matches .body _ | .cover _)).note r .sent o n
  | .banish => each fun d t => (seizeCard? r d s zone t).elim d fun (o,n,d) => d.expel r o [n]
  | .shuffle => each fun d t => back r d s zone t fun d o n => d.refile r o n
  | .arrive => if d.shut r s l.card then d else (d.pick? s from_ l.card).elim d (·.land r s l.card false from_)
  | .give c k => d.edit s fun p => {p with hand := List.replicate (min k (r.full - p.hand.length)) c ++ p.hand}
  | .mill w n => (w.sides d s).foldl (fun d p => d.mill r p n) d
  | .stack up => each fun d t =>
    let dark : List (Side × Nat) := match t with | .card n foe => if zone == .deck then (d.seat (d.past s foe)).dark.filter (·.2 = n) else [] | _ => []
    back r d s zone t fun d o n => match r.cards[n]? with
    | none => d
    | some c => if c.vault then (d.edit o fun p => {p with vault := n :: p.vault}).note r .stored o n else if c.copies = 0 then d else
      d.edit o fun p => if up then {p with deck := n :: p.deck,top := n :: p.top,dark := dark.take 1 ++ p.dark} else {p with deck := n :: p.deck,bottom := p.bottom ++ [n],dark := dark.take 1 ++ p.dark}
  | .peek n secret w => (w.sides d s).foldl (fun d p => d.peek r p n (if secret then some s else none)) d
  | .sink n => d.sink r s n
  | .vanish => each fun d t => (seizeCard? r d s zone t).elim d fun (o,n,d) => d.lose o n
  | .shed => each fun d t => match t with
    | .card n steps => if zone != .hand then d else let o := d.past s steps; (d.pick? o .hand n).elim d fun d => (d.inter r o [n]).note r .discarded o n
    | _ => d
  | .clone to_ => each fun d t =>
    match d.cardOf? t with
    | none => d
    | some n => match to_ with
      | .field => if d.shut r s n then d else d.land r s n true
      | .deck => d.edit s fun p => {p with deck := n :: p.deck}.stir
      | _ => d.edit s fun p => if r.full ≤ p.hand.length then p else {p with hand := n :: p.hand}
  | .claim n => d.claim s n
  | .raise => match (l.target.getD .none).all with
    | [.card n _,.body id] => if !d.raises r id n then d else (d.pick? s .hand n).elim d fun d => d.growInto r s id n
    | _ => d
  | .feed => match (l.target.getD .none).all with
    | [t,.body id] => if (d.body? id).isNone then d else (seizeCard? r d s zone t).elim d fun (o,n,d) =>
      let d := bed r d id o n
      if (r.cards[n]?).any (·.ground) then d.note r .sown ((d.body? id).elim s (·.1)) n id else d
    | _ => d
  | .flow n => match (l.target.getD .none).all with
    | [.body x,.body y] => match d.body? x,d.body? y with
      | some (_,b),some _ =>
        let l := b.wells r
        let places := (l.drop (l.length-n)).map (·.id)
        let (out,rest) := b.below.zipIdx.partition fun (_,i) => places.contains (i+1)
        (d.touch x ({· with below := rest.map (·.1)})).touch y fun b => {b with below := out.map (·.1) ++ b.below}
      | _,_ => d
    | _ => d
  | .unload n => own fun d id => (d.body? id).elim d fun (_,b) => let l := b.wells r; d.unload r id ((l.drop (l.length-n)).map (·.id))
  | .tuck => each fun d t => (seizeCard? r d s zone t).elim d fun (o,n,d) => bed r d l.source o n
  | .mount => if (d.body? l.source).isNone then d else each fun d t => (seizeCard? r d s zone t).elim d fun (o,n,d) =>
    if (r.cards[n]?).all fun c => c.copies = 0 && !c.vault then d else
    d.rack r s o n true d.turn l.source
  | .place => each fun d t => if (d.slotsOf r s).isEmpty then d else carry r d s zone t fun d o n => d.rack r s o n true
  | .plant now => each fun d t => if (d.slotsOf r s).isEmpty || (match t with | .card n _ => (r.cards[n]?).any (d.barred r s <| .set ·.kind) | _ => false) then d else carry r d s zone t fun d o n => d.rack r s o n false (if now then d.turn-1 else d.turn)
  | .visit => let t := d.foe s; if d.shut r s l.card || (d.free r t).isEmpty then d else (d.pick? s from_ l.card).elim d fun d => d.land r t l.card false from_ (d.hops t s) [] s
  | .lay poses => each fun d t => match t with
    | .card n steps => if d.shut r s n then d else (d.pick? (d.past s steps) zone n).elim d (·.land r s n false zone steps poses)
    | _ => d
  | _ => d

/-- Numbers, words, places and owners of what is on the table. -/
private def alter (x : Step) (e : Effect) : CardDuel :=
  let {r,l,d,..} := x
  let s := x.s; let all := x.all; let each := x.each; let own := x.own; let units := x.units; let trash := x.trash
  match e with
  | .grow a h x => own fun d id =>
    d.touch id fun b => {b with attack := (b.attack + a).toNat,health := b.health+h,most := b.most+h,traits := b.traits.join x,ready := b.ready || (x.swift || x.rush) && b.struck = 0}
  | .growAll a h => d.edit s fun p => {p with field := p.field.map fun b => if b.traits.gear then b else {b with attack := (b.attack + a).toNat,health := b.health+h,most := b.most+h}}
  | .seize span => each fun d t => match t with
    | .body id => match d.body? id with
      | none => d
      | some (t,b) => if t = s || b.words.loyal then d else match d.free r s with
        | [] => d
        | spot :: _ => d.shiftTo id s ({· with place := spot,ready := !d.fought,guest := if span == .stay then none else some span})
    | _ => d
  -- A unit with arrows always attacks.
  | .turn p => own fun d id => if (d.body? id).any fun x => (r.cards[x.2.card]?).any (!·.arrows.isEmpty) then d else d.pose r id p
  | .mark key n => d.setMarks l.source key (d.marksOf l.source key + n)
  | .lend attack defense traits facts span => own fun d id => d.touch id fun b => {b.lend span {attack,defense,traits,facts} with ready := b.ready || (traits.swift || traits.rush) && b.struck = 0}
  | .lendAll w f attack defense traits span => units w fun b => if f.body r b then b.lend span {attack,defense,traits} else b
  | .lendBy c attack defense span => let k : Nat := c.of r d l; own fun d id => d.touch id fun b => b.lend span {attack := attack*k,defense := defense*k}
  | .times num den span => own fun d id => d.touch id fun b => b.lend span {attack := ((b.force*num/den : Nat) : Int) - b.force,defense := ((b.wall*num/den : Nat) : Int) - b.wall}
  | .wear => each fun d t => match t with | .body id => d.touchCover l.source fun c => {c with host := id} | _ => d
  | .bind back => match all.head? with
    | some (.body id) => if (d.cover? l.source).isNone then d else (d.touchCover l.source ({· with host := id})).touch id ({· with tie := some (l.source,back)})
    | _ => d
  | .swell a h => own fun d id => d.touch id fun b => if b.health = 0 then b else
      {b.lend .turn {attack := a} with health := (b.health+h).toNat,most := (b.most+h).toNat,swollen := b.swollen+h}
  | .tire => each fun d t => match t with | .body id => d.touch id ({· with rested := true}) | .cover id => d.touchCover id ({· with rested := true}) | _ => d
  | .ail x => each fun d t => match t with | .body id => if d.anySeat (·.front = id) then d.touch id (·.sicken x) else d | _ => d
  | .cure => own fun d id => d.touch id ({· with ails := []})
  | .lead => each fun d t => match t with | .body id => (d.body? id).elim d fun x => d.setFront x.1 id | _ => d
  -- No card has the number after the last one, so the unit has no ability.
  | .blank => own fun d id => d.touch id fun b => let c := (r.cards[b.card]?).getD default
    {b with attack := c.attack,defense := c.defense,most := c.health+b.lent.health,health := min b.health (c.health+b.lent.health),traits := {gear := b.traits.gear},brief := {},loans := [],gained := [],guise := some (r.cards.size,.stay)}
  | .unlearn t => own fun d id => d.touch id (·.unlearn t)
  | .bestow k => own fun d id => d.touch id fun b => {b with gained := b.gained ++ [(l.card,k)]}
  | .invert => own fun d id => d.touch id fun b => if r.clash then b.lend .stay {attack := (b.wall : Int)-b.force,defense := (b.force : Int)-b.wall} else
      {b.lend .stay {attack := (b.health : Int)-b.force} with health := b.force,most := b.force}
  | .mimic => match all.head? with
    | some (.body id) => match d.body? id with
      | some (_,x) => d.touch l.source fun b => {x with id := b.id,place := b.place,pose := b.pose,stolen := b.stolen,below := b.below,since := b.since,struck := b.struck,turned := b.turned,ready := b.ready,met := b.met,guest := b.guest,tie := b.tie,parts := b.parts}
      | none => d
    | _ => d
  | .become sets span => own fun d id => d.touch id (·.lend span {sets})
  | .copy span => match all.head? with
    | some (.body id) => (d.body? id).elim d fun x => d.touch l.source ({· with guise := some (x.2.face,span)})
    | some (.card n _) => d.touch l.source ({· with guise := some (n,span)})
    | _ => d
  | .morph n => each fun d t => match t with
    | .body id => match d.body? id,r.cards[n]? with
      | some (_,b),some c => (d.touch id fun b => {c.body id n with place := b.place,pose := b.pose,stolen := b.stolen,since := b.since,struck := b.struck}).interBelow r b.below
      | _,_ => d
    | _ => d
  | .markOn key n => each fun d t => match t with
    | .body id | .cover id => d.setMarks id key (d.marksOf id key + n)
    | _ => d
  | .ready => own fun d id => d.touch id ({· with ready := true})
  | .equal c health span =>
    let k := c.of r d l
    own fun d id => d.touch id fun b => if health then {b with health := k,most := k} else b.lend span {attack := (k : Int) - b.force}
  | .shift => own fun d id => match d.body? id with
    | none => d
    | some (t,b) => match (d.free r t).filter (· != b.place) with
      | [] => d
      | spot :: _ => if r.spots.isEmpty then d else if r.lays then {d with placing := d.placing ++ [({side := s,id,poses := [b.pose],past := some b.place} : Placing)]} else
        (d.touch id ({· with place := spot})).note r .moved t b.card id
  | .cede => each fun d t => match t with
    | .body id => match d.body? id with
      | none => d
      | some (t,b) => if t != s || b.words.loyal then d else match d.free r (d.foe s) with
        | [] => d
        | spot :: _ => d.shiftTo id (d.foe s) ({· with place := spot,ready := false,guest := none})
    | _ => d
  | .sweep w => ((w.sides d s).flatMap fun p => (d.seat p).covers.map (·.id)).foldl (fun d id => if id = l.source then d else trash d id) d
  | .rise => match d.unset? l.source,r.cards[l.card]? with
    | some (_,x,e),some c => if d.shut r s l.card then d else match e.free r s with
      | [] => d
      | spot :: _ =>
        let e : CardDuel := if r.lays then {e with placing := e.placing ++ [({side := s,id := l.source} : Placing)]} else e
        e.enterBody r s c {c.body l.source l.card with place := spot,stolen := x.stolen}
    | _,_ => d
  | .make c k => if d.shut r s c then d else k.repeat (fun d => d.land r s c true) d
  | .model n c =>
    if d.shut r s n || (d.free r s).isEmpty then d else
    let id := d.fresh
    let k := c.of r d l
    (d.land r s n true).touch id ({· with attack := k,defense := k})
  | _ => d

/-- The chain, the fight and the abilities that go on later. -/
private def link (x : Step) (e : Effect) : CardDuel :=
  let {r,l,d,..} := x
  let s := x.s; let all := x.all; let each := x.each; let turnTo := x.turnTo; let sure := sure r
  match e with
  | .deny => each fun d t => match t with
    | .link k =>
      -- Positions count from the start of the chain, and the chain holds the last link first.
      let at_ := d.chain.length-1-k
      match d.chain[at_]? with
      | none => d
      | some x => if sure x then d else (({d with chain := d.chain.modify at_ ({· with denied := true})}.touch x.source fun b => {b with health := 0}).scrap r x.source)
    | .attempt => {d with attempt := d.attempt.map fun x => {x with denied := !(r.cards[x.body.card]?).any (·.sure)}}
    | _ => d
  | .next k =>
    let x : Link := follower l k
    d.enqueue r x
  | .wait k turns => {d with delayed := d.delayed ++ [(turns,follower l k)]}
  | .roll ks =>
    -- Nobody knows the result before the roll, so a dream stops here.
    if d.dream.isSome || ks.isEmpty then d else
    let (i,dice) := d.dice.roll ks.length
    let x : Link := follower l (ks.getD i 0)
    let d := {d with dice,news := d.news+1}
    d.enqueue r x
  | .toss n k =>
    let (heads,dice) := if n = 0 then (if d.dream.isSome then (1,d.dice) else
        -- More than forty heads in a row do not happen in practice.
        let (k,dice,_) := (40).repeat (fun ((k,dice,more) : Nat × Lab.Dice × Bool) => if !more then (k,dice,more) else let (x,dice) := dice.roll 2; (k+x,dice,x = 1)) (0,d.dice,true)
        (k,dice)) else if d.dream.isSome then (n/2,d.dice) else n.repeat (fun ((k,dice) : Nat × Lab.Dice) => let (x,dice) := dice.roll 2; (k+x,dice)) (0,d.dice)
    let x : Link := {follower l k with paid := heads}
    let d := {d with dice,news := d.news+1}
    d.enqueue r x
  | .quiet => each fun d t => match t with
    | .link k => let at_ := d.chain.length-1-k; if (d.chain[at_]?).any (!sure ·) then {d with chain := d.chain.modify at_ ({· with denied := true})} else d
    | _ => d
  | .twist k => each fun d t => match t with
    | .link n => let at_ := d.chain.length-1-n; if (d.chain[at_]?).any (!sure ·) then {d with chain := d.chain.modify at_ ({· with card := l.card,ability := k,target := none,source := 0,step := 0,column := none,agreed := true})} else d
    | _ => d
  | .halt => {d with strike := none,fight := none,war := none}
  | .cease => ({d with strike := none,fight := none,war := none,late := true,fought := true,stage := if r.stages then .last else d.stage} : CardDuel).note r .truce d.active 0
  | .divert => match all.find? fun | .body id => (d.body? id).any (·.1 != d.active) | _ => false with | some (.body id) => turnTo id | _ => d
  | .chosen =>
    -- Each chosen ability has the targets that follow it. The first one works first, so it comes last on the chain.
    let l' : List (Nat × List Target) := (l.target.getD .none).all.foldl (init := []) fun out t => match t,out with
      | .mode k,_ => (k,[]) :: out | t,(k,ts) :: rest => (k,ts ++ [t]) :: rest | _,[] => []
    let links := l'.map fun (k,ts) => let x : Link := {follower l k with kept := ts ++ l.kept}; if ts.isEmpty then x else {x with target := some (.of ts),agreed := true}
    if r.chain then links.foldl (fun d x => {d with chain := x :: d.chain}) d else {d with waiting := links.reverse ++ d.waiting}
  | .discover count f k own =>
    let pool := match own with
      | some z => (((d.seat s).pile z).eraseDups).filter (f.card r)
      | none => (List.range r.cards.size).filter fun n => f.card r n && (r.cards[n]?).any fun (c : Card) => 0 < c.copies
    if pool.isEmpty then d else
    -- Nobody knows the cards before they come.
    let (picks,dice) := if d.dream.isSome then ([r.cards.size],d.dice) else
      let (l,_,dice) := (min count pool.length).repeat (fun ((l,pool,dice) : List Nat × List Nat × Lab.Dice) => let (i,dice) := dice.roll pool.length; (pool.getD i 0 :: l,pool.eraseIdx i,dice)) ([],pool,d.dice); (l.reverse,dice)
    let x : Link := {follower l k with kept := picks.map (Target.card ·)}
    let d := {d with dice,news := d.news+1}
    d.enqueue r x
  | .lure => match all.head?,d.waiting.findIdx? fun x => x.owner != s && (r.cards[x.card]?).any (·.kind == .spell) && (ability? r x.card x.ability).any (·.moment == .play) && (x.target matches some (.body _)) with
    | some (.body id),some i => {d with waiting := d.waiting.modify i ({· with target := some (.body id)})}
    | _,_ => d
  | .counter => match d.waiting.findIdx? fun x => x.owner != s && (r.cards[x.card]?).any (·.kind == .spell) && (ability? r x.card x.ability).any (·.moment == .play) with
    | some i => if (d.waiting[i]?).any sure then d else {d with waiting := d.waiting.modify i ({· with denied := true})} | none => d
  | .vow k span => d.edit s fun p => {p with vows := p.vows ++ [(span,l.card,k)]}
  | .rule k => (r.customs[k]?).elim d (·.act l d)
  | _ => d

/-- What players have and may do: mana, summons, costs and bans. -/
private def grant (x : Step) (e : Effect) : CardDuel :=
  let {r,l,zone,d,..} := x
  let s := x.s; let all := x.all; let each := x.each
  match e with
  | .mana n => d.edit s fun p => {p with mana := p.mana+n}
  | .summons n => d.edit s fun p => {p with summons := p.summons+n}
  | .build key zones whose => {d with forges := d.forges ++ [{side := s,key,zones,whose}]}
  | .lock w b span => (w.sides d s).foldl (fun d p => d.edit p fun q => q.forbid b span) d
  | .brew colors => d.edit s fun p => {p with pool := p.pool ++ colors}
  | .sow n => d.edit s fun p => {p with sows := p.sows+n}
  | .crystals n => d.edit s fun p => let most := min r.mana (p.most+n).toNat; {p with most,mana := if n < 0 then min p.mana most else p.mana}
  | .gain key n => d.edit s fun p => {p with marks := (key,(p.marks.lookup key).getD 0+n) :: p.marks.filter (·.1 != key)}
  | .price n =>
    -- With several equal targets, each one is another copy.
    let cards := all.filterMap fun | .card c foe => some (d.past s foe,c) | _ => none
    if zone != .hand then d else cards.eraseDups.foldl (init := d) fun d (t,c) => d.edit t fun p =>
      let old := (p.costs.filter (·.1 = c)).map (·.2)
      let old := old ++ List.replicate (p.hand.count c - old.length) 0
      let k := cards.count (t,c)
      {p with costs := ((old.take k).map fun x => (c,x+n)) ++ (((old.drop k).filter (· != 0)).map (c,·)) ++ p.costs.filter (·.1 != c)}
  | .thrift f n => d.edit s fun p => {p with thrift := (f,n) :: p.thrift}
  | .owe n => d.edit s fun p => {p with owed := p.owed+n}
  | .hollow w span => each fun d t =>
    match d.cardOf? t with
    | some n => (w.sides d s).foldl (fun d p => d.edit p fun q => q.forbid (.hollowCard n) span) d
    | none => d
  | .outlaw w span => each fun d t => match t with
    | .card n _ => (w.sides d s).foldl (fun d p => d.edit p fun q => q.forbid (.card n) span) d
    | _ => d
  | .dull span => match l.column.or (d.column? r l.source) with
    | some x => d.mapSeats (·.forbid (.column x) span)
    | none => d
  | .again => d.edit s fun p => {p with extra := p.extra+1}
  | .show => all.foldl (fun d t => match t with
    | .card n steps => d.edit (d.past s steps) fun p => if p.seen.count n < p.hand.count n then {p with seen := n :: p.seen} else p
    | _ => d) d
  | .win => {d with result := d.result.or (some (.won s))}
  | _ => d

end Step

/-- Do one step of a text without `per`, `on`, `flank`, `each` and `theirs`. -/
private def Effect.act (r : Rules) (l : Link) (zone from_ : Zone) (d : CardDuel) (e : Effect) : CardDuel :=
  let e := e.timed fun | .round => .ends (d.waits l.owner) | x => x
  let x := Step.of r l zone from_ d
  match e with
  | .hurt .. | .hurtAll .. | .burn .. | .burnBy .. | .heal .. | .bleed .. | .destroy | .destroyAll .. | .smite .. | .splash .. | .split .. | .brawl | .mend ..
  | .armor .. | .halve .. | .fix .. => x.harm e
  | .draw .. | .drop .. | .bounce | .call | .enlist | .restore | .take | .bury | .banish | .shuffle | .arrive | .give .. | .mill .. | .stack .. | .peek ..
  | .sink .. | .vanish | .shed | .clone .. | .claim .. | .raise | .feed | .flow .. | .unload .. | .tuck | .mount | .place | .plant .. | .visit | .lay .. => x.move e
  | .grow .. | .growAll .. | .seize .. | .turn .. | .mark .. | .lend .. | .lendAll .. | .lendBy .. | .times .. | .wear | .bind .. | .swell .. | .tire | .ail ..
  | .cure | .lead | .blank | .unlearn .. | .bestow .. | .invert | .mimic | .become .. | .copy .. | .morph .. | .markOn .. | .ready | .equal .. | .shift | .cede
  | .sweep .. | .rise | .make .. | .model .. => x.alter e
  | .deny | .next .. | .wait .. | .roll .. | .toss .. | .quiet | .twist .. | .halt | .cease | .divert | .chosen | .discover .. | .lure | .counter | .vow ..
  | .rule .. => x.link e
  | .mana .. | .summons .. | .build .. | .lock .. | .brew .. | .sow .. | .crystals .. | .gain .. | .price .. | .thrift .. | .owe .. | .hollow .. | .outlaw ..
  | .dull .. | .again | .show | .win => x.grant e
  | .per .. | .on .. | .theirs _ | .each _ | .flank _ => d

/-- Do one step of a text. A target that has gone makes the step empty, and the other steps still happen. An effect without a number that grows repeats at most 100 times. -/
def Effect.run (r : Rules) : Link → Zone → Zone → CardDuel → Effect → CardDuel
  | l,zone,from_,d,.per c e =>
    let k := c.of r d l
    match e.scale k with
    | some x => if k = 0 then d else x.act r l zone from_ d
    | none => (min k 100).repeat (fun d => e.run r l zone from_ d) d
  | l,zone,from_,d,.theirs e =>
    -- Effects of the other player still do nothing to an immune unit.
    let ts := (l.target.getD .none).all
    let ts := ts.filter fun | .body id => (d.body? id).all fun (t,b) => Step.spares r l d b t | _ => true
    if ts.isEmpty && !(l.target.getD .none).all.isEmpty then d else
    let t := d.foe l.owner
    d.against t l.owner fun e' => e.run r {l with owner := t,target := some (Target.of (ts.map (·.mirror d l.owner t))),kept := l.kept.map (·.mirror d l.owner t)} zone from_ e'
  | l,zone,from_,d,.each e => (d.foes l.owner).foldl (init := d) fun d t => if d.over || (d.seat t).out then d else d.against l.owner t fun d => e.run r l zone from_ d
  | l,zone,from_,d,.flank e =>
    let ids := (l.target.getD .none).all.filterMap fun | .body id => some id | _ => none
    let ids := if (l.target.getD .none).all.isEmpty then [l.source] else ids
    let l' := ((ids.flatMap (d.beside r)).eraseDups).filter (!ids.contains ·)
    if l'.isEmpty then d else e.run r {l with target := some (Target.of (l'.map .body))} zone from_ d
  | l,zone,from_,d,.on i e => ((l.target.getD .none).all[i]?).elim d fun t => e.run r {l with target := some t} zone from_ d
  | l,zone,from_,d,e => e.act r l zone from_ d

/-- All choices of `n` entries. Entries with an equal value count as one choice. -/
def combos [BEq α] : Nat → List α → List (List α)
  | 0,_ => [[]]
  | _+1,[] => []
  | n+1,x :: l => (combos n l).map (x :: ·) ++ combos (n+1) (l.filter (· != x))
termination_by _ l => l.length
decreasing_by all_goals simp_wf; all_goals first | omega | exact Nat.lt_succ_of_le (List.length_filter_le ..)

end Gamelib.CardDuel
