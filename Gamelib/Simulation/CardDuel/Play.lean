import Gamelib.Simulation.CardDuel.Basic

/-! The course of a duel: legal targets and moves, waiting effects, answers, the chain, attacks and turns. `legal` lists the moves of the player who must decide, and `step` plays one of them.
`legal_pass` proves that a duel without a result always has a legal move. -/

namespace Gamelib.CardDuel

/-- Possible targets of an aim for a player. An aim without a target gives `[.none]`. `came` are the arrivals that the player can answer. -/
def targets (r : Rules) (d : CardDuel) (s : Bool) (aim : Aim) (came : List (Bool × Nat)) (events : List Event) (self : Nat := 0) : List Target :=
  let units (w : Whose) (f : Filter) : List Target :=
    let of_ (p : Bool) := ((d.seat p).field.filter fun b => b.id != self && f.body r b).map (Target.body ·.id)
    match w with | .own => of_ s | .foe => of_ !s | .both => of_ s ++ of_ !s
  match aim with
  | .none => [.none]
  | .unit w f => units w f
  | .any w => units w {} ++ match w with | .own => [.player s] | .foe => [.player !s] | .both => [.player s,.player !s]
  | .card z f =>
    let p := d.seat s
    let all := match z with | .deck => p.deck | .hand => p.hand | .grave => p.grave | .vault => p.vault | _ => []
    ((all.filter (f.card r)).eraseDups).map .card
  | .cover => (d.seat !s).covers.map (.cover ·.id)
  | .event =>
    (if events.contains .arrival then came.filterMap fun (p,id) => if p != s && (d.body? id).isSome then some (.body id) else none else []) ++
    (if events.contains .strike then (match d.strike with | some x => if !x.asked && (d.body? x.attacker).any (·.1 != s) then [.body x.attacker] else [] | none => []) else []) ++
    if events.contains .link then (match d.chain with | l :: rest => if l.owner != s then [.link rest.length] else [] | [] => []) else []

/-- The conditions, the limit for each turn and the costs of an ability allow its use now. -/
def ready? (r : Rules) (d : CardDuel) (s : Bool) (zone : Zone) (id card k : Nat) (a : Ability) : Bool :=
  !(a.once && (d.seat s).used.contains (card,k)) && a.needs.all (·.met r d s) && (a.pays.isEmpty || (d.payAll? r s zone card id a.pays).isSome)

private def abilitiesAt (r : Rules) (card : Nat) (zone : Zone) (ok : Moment → Bool) : List (Ability × Nat) :=
  match r.cards[card]? with
  | none => []
  | some c => c.abilities.zipIdx.filter fun (a,_) => a.source == zone && ok a.moment

/-- Uses of abilities in all zones, for the moments that `ok` accepts. An ability that needs a target and has none cannot be used. -/
def uses (r : Rules) (d : CardDuel) (s : Bool) (ok : Moment → Bool) : List Move :=
  let p := d.seat s
  -- Most cards of a zone have no fitting ability. Leave them out before the search for equal cards.
  let live (zone : Zone) (card : Nat) : Bool := (r.cards[card]?).any fun c => c.abilities.any fun a => a.source == zone && ok a.moment
  let of_ (zone : Zone) (id card : Nat) : List Move :=
    (abilitiesAt r card zone ok).flatMap fun (a,k) =>
      if !ready? r d s zone id card k a then [] else
      let events := match a.moment with | .answer l => l | _ => []
      -- An answer without an aim still needs its event.
      if !events.isEmpty && (targets r d s .event d.came events).isEmpty then [] else
      (targets r d s a.aim d.came events id).map fun t => .use zone (if id = 0 then card else id) card k t
  p.field.flatMap (fun b => if live .field b.card then of_ .field b.id b.card else []) ++
  p.covers.flatMap (fun c => if c.turn < d.turn && live .set c.card then of_ .set c.id c.card else []) ++
  (p.hand.filter (live .hand)).eraseDups.flatMap (of_ .hand 0) ++ (p.grave.filter (live .grave)).eraseDups.flatMap (of_ .grave 0) ++ (p.vault.filter (live .vault)).eraseDups.flatMap (of_ .vault 0)

/-- Legal targets of an attack. `none` is the other player. -/
def prey (r : Rules) (d : CardDuel) (s : Bool) (b : Body) : List (Option Nat) :=
  let foes := (d.seat !s).field
  let guards := foes.filter (·.traits.guard)
  let units := if guards.isEmpty || b.traits.leap then foes else guards
  units.map (some ·.id) ++ if b.traits.leap || (guards.isEmpty && !(r.wall && !foes.isEmpty)) then [none] else []

/-- The rules let units attack now. -/
def mayFight (r : Rules) (d : CardDuel) : Bool := (r.firstAttack || 1 < d.turn) && !(r.phases && d.late)

/-- Cards from the hand that the active player can play or set. -/
def plays (r : Rules) (d : CardDuel) : List Move :=
  let s := d.active
  let p := d.seat s
  p.hand.eraseDups.flatMap fun n =>
    match r.cards[n]? with
    | none => []
    | some c =>
      let room := p.covers.length < r.covers
      if c.kind == .trap then (if room then [.cover n] else []) else
      if !c.plain || (0 < r.mana && p.mana < c.cost) || (c.kind == .unit && 0 < r.summons && p.summons = 0) then [] else
      let paid := if c.pays.isEmpty then some d else d.payAll? r s .hand n 0 c.pays
      match paid with
      | none => []
      | some e =>
        if c.kind == .unit && r.slots ≤ (e.seat s).field.length then [] else
        match c.abilities.zipIdx.find? (·.1.moment == .play) with
        | none => if c.kind == .unit then [.play n] else []
        | some (a,k) =>
          let ok := ready? r d s .hand 0 n k a
          let ts := if ok then targets r d s a.aim [] [] else []
          if c.kind == .unit then (if ts.isEmpty then [.play n] else ts.map (Move.play n ·)) else ts.map (Move.play n ·)

/-- The player who must decide now. -/
def turnOf (d : CardDuel) : Bool := match d.window,d.choosing,d.waiting with
  | some s,_,_ => s
  | none,true,l :: _ => l.owner
  | _,_,_ => d.active

def aims (r : Rules) (d : CardDuel) (l : Link) : List Target :=
  (ability? r l.card l.ability).elim [] fun a => targets r d l.owner a.aim [] [] l.source

/-- All legal moves of the player who must decide. Without a result, the list holds `pass` or the targets of a waiting effect. -/
def legal (r : Rules) (d : CardDuel) : List Move :=
  if d.over then [] else
  match d.window with
  | some s => uses r d s (· matches .answer _) ++ [.pass]
  | none =>
    match d.choosing,d.waiting with
    | true,l :: _ => match aims r d l with | [] => [.pass] | ts => ts.map .aim
    | _,_ =>
      -- A turn with too many moves can only end.
      (if r.moves ≤ d.moves then [] else plays r d ++ uses r d d.active (· == .act) ++
      (if mayFight r d then (d.seat d.active).field.flatMap fun b => if b.ready && 0 < b.attack then (prey r d d.active b).map (.attack b.id) else [] else [])) ++ [.pass]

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
        intro e
        exact ne (List.map_eq_nil_iff.mp e)
    · simp

/-! ## Effects and the chain -/

/-- The zone from which `call`, `take` and `bury` take the target card. -/
def Aim.zone : Aim → Zone | .card z _ => z | _ => .deck

/-- Do the text of a link. A denied link does nothing. Death waits until the whole text is done. -/
def resolve (r : Rules) (d : CardDuel) (l : Link) : CardDuel :=
  if l.denied then d else
  match ability? r l.card l.ability with
  | none => d
  | some a => a.does.foldl (fun d e => if d.over then d else e.run r l a.aim.zone a.source d) d

/-- Both units meet, or a unit meets the player. If one of them has gone, nothing happens. -/
def meet (r : Rules) (d : CardDuel) (x : Strike) : CardDuel :=
  match d.body? x.attacker with
  | none => d
  | some (s,b) =>
    let gain (d : CardDuel) (s : Bool) (b : Body) (n : Nat) : CardDuel := if b.traits.drain then d.edit s fun p => {p with life := if r.clash then p.life+n else min (max r.life p.life) (p.life+n)} else d
    match x.target with
    | none => gain (d.hit (!s) b.attack) s b b.attack
    | some id =>
      match d.body? id with
      | none => d
      | some (_,c) =>
        if r.clash then
          let d := if b.attack < c.attack then d.hit s (c.attack-b.attack) else d.hit (!s) (b.attack-c.attack)
          let d := if c.attack ≤ b.attack || b.traits.venom then d.touch c.id (wound r c.attack true) else d
          if b.attack ≤ c.attack || c.traits.venom then d.touch b.id (wound r b.attack true) else d
        else
          let d := (d.touch c.id (wound r b.attack b.traits.venom)).touch b.id (wound r c.attack c.traits.venom)
          gain (gain d s b b.attack) (!s) c c.attack

def Strike.ask (x : Strike) : Strike := {x with asked := true}

/-- Work until a player must decide. First units without health leave. A chain that resolves goes on to its end. Then waiting effects join the chain, or resolve at once without a
chain. Then the other player can answer the last event. Then an attack happens. `fuel` limits the steps, and a duel that needs more is `endless` and has no winner. -/
def run (r : Rules) : Nat → CardDuel → CardDuel
  | 0,d => {d with endless := true,result := d.result.or (some .tie)}
  | fuel+1,d =>
    let d := d.tidy r
    if d.over then d else
    if d.resolving then
      match d.chain with
      | l :: rest => run r fuel (resolve r {d with chain := rest} l)
      | [] => run r fuel {d with resolving := false}
    else match d.waiting with
    | l :: rest =>
      match ability? r l.card l.ability,l.target with
      | none,_ => run r fuel {d with waiting := rest}
      | some a,none =>
        if !ready? r d l.owner a.source l.source l.card l.ability a then run r fuel {d with waiting := rest} else
        match aims r d l with
        | [] => run r fuel {d with waiting := rest}
        | t :: more =>
          if more.isEmpty || d.dream.any (· != l.owner) then run r fuel {d with waiting := {l with target := some t} :: rest}
          else {d with choosing := true}
      | some a,some _ =>
        let d := {d with waiting := rest}
        -- The costs of an effect that starts by itself.
        let d := if a.moment == .play || a.moment == .act || (a.moment matches .answer _) then d else (d.payAll? r l.owner a.source l.card l.source a.pays).getD d
        let d := if a.once then d.edit l.owner fun p => {p with used := (l.card,l.ability) :: p.used} else d
        if r.chain then run r fuel {d with chain := l :: d.chain} else run r fuel (resolve r d l)
    | [] =>
      let open_ : Option Bool := if !r.chain then none else match d.chain with
        | l :: _ => some !l.owner
        | [] => match d.came with
          | (s,_) :: _ => some !s
          | [] => match d.strike with | some x => if x.asked then none else some !d.active | none => none
      let close (d : CardDuel) : CardDuel := if !d.chain.isEmpty then {d with resolving := true,came := []} else {d with came := [],strike := d.strike.map Strike.ask}
      match open_ with
      | some s =>
        if d.dream.any (· != s) || (uses r d s (· matches .answer _)).isEmpty then run r fuel (close d)
        else {d with window := some s,chances := if s = d.active then d.chances else d.chances+1}
      | none =>
        match d.strike with
        | some x => run r fuel ({d with strike := none,came := []}.meet r x)
        | none => {d with came := []}

/-- The most steps between two decisions. -/
def fuel : Nat := 300

/-! ## Turns -/

/-- Life, units and cards of the first player minus those of the other one. An attack point counts 2, a point of life and of health 1, a card in the hand or a cover 3. -/
def lead (r : Rules) (d : CardDuel) : Int :=
  let of_ (p : Seat) : Int := p.life + ((p.field.map fun b => 2*b.attack + if r.clash then 0 else b.health).sum + 3*(p.hand.length + p.covers.length) : Nat)
  of_ d.a - of_ d.b

/-- Start the turn of the active player. -/
def dawn (r : Rules) (d : CardDuel) : CardDuel :=
  let s := d.active
  let turn := d.turn+1
  let d := {d with turn,moves := 0,answers := 0,chances := 0,fought := false,late := false,came := []}
  let d := d.edit s fun p =>
    let most := min r.mana (p.most+1)
    {p with most,mana := most + (if turn = 2 then r.early else 0),summons := r.summons,used := [],cast := 0,field := p.field.map ({· with ready := true})}
  let d := d.edit (!s) ({· with used := [],cast := 0})
  let d := if 1 < turn || r.firstDraw then d.draw r s 1 else d
  run r fuel (d.listen r s .dawn)

private def record (r : Rules) (d : CardDuel) : CardDuel :=
  {d with log := {side := d.active,moves := d.moves,answers := d.answers,chances := d.chances,life := (d.a.life,d.b.life),lead := d.lead r} :: d.log}

/-- Record a duel that is over. If the turn has ended and nobody must decide, the other player begins. -/
def settle (r : Rules) (d : CardDuel) : CardDuel :=
  if d.over then record r d else
  if !d.ending || d.window.isSome || d.choosing then d else
  let d := record r {d with ending := false}
  if r.turns ≤ d.turn then {d with result := some .tie} else
  let d := dawn r {d with active := !d.active}
  if d.over then record r d else d

/-- Play a card of the active player. The card leaves the hand and the costs are paid before anybody can answer. -/
private def playCard (r : Rules) (d : CardDuel) (n : Nat) (t : Target) : CardDuel :=
  let s := d.active
  match r.cards[n]? with
  | none => d
  | some c =>
    -- A unit without a legal target or without its condition still comes, but its text does nothing.
    let text := (c.abilities.zipIdx.find? (·.1.moment == .play)).filter fun (a,k) => if a.aim == .none then ready? r d s .hand 0 n k a else t != .none
    match d.payAll? r s .hand n 0 (c.pays ++ text.elim [] (·.1.pays)) with
    | none => d
    | some d =>
      let d := {d with late := d.late || d.fought}
      let d := d.edit s fun p => {p with hand := p.hand.erase n,mana := if 0 < r.mana then p.mana-c.cost else p.mana,cast := p.cast+1}
      let speak (d : CardDuel) (source : Nat) : CardDuel := match text with
        | none => d
        | some (_,k) => d.later {owner := s,card := n,ability := k,source,target := some t}
      match c.kind with
      | .unit =>
        let id := d.fresh
        let d := d.edit s fun p => {p with summons := p.summons-1}
        -- The own text comes before the texts of other units.
        speak {d with fresh := id+1} id |> fun d =>
          let body : Body := {id,card := n,attack := c.attack,health := c.health,most := c.health,traits := c.traits,ready := c.traits.swift}
          let d := {d with came := (s,id) :: d.came}.edit s fun p => {p with field := p.field ++ [body]}
          let d := (c.at .enter).foldl (fun d k => d.later {owner := s,card := n,ability := k,source := id}) d
          d.listen r s .ally id
      | _ =>
        let d := d.edit s fun p => {p with grave := if 0 < c.copies then n :: p.grave else p.grave}
        -- A spell acts before the units that listen to it.
        (speak d 0).listen r s .cast

/-- The unit or the cover that pays. In other zones the source is a card number, which can be equal to the number of a unit. -/
private def payer (zone : Zone) (source : Nat) : Nat := if zone == .field || zone == .set then source else 0

/-- Play one move of the player who must decide, without the change of turns. -/
private def advance (r : Rules) (d : CardDuel) (m : Move) : CardDuel :=
  match d.window with
  | some s =>
    let d := {d with window := none}
    match m with
    | .use zone id card k t =>
      match ability? r card k with
      | none => d
      | some a =>
        match d.payAll? r s zone card (payer zone id) a.pays with
        | none => d
        | some d =>
          let set := zone == .set
          let d := d.edit s fun p =>
            let used := if a.once then (card,k) :: p.used else p.used
            if set then {p with used,covers := p.covers.filter (·.id != id),grave := card :: p.grave} else {p with used}
          let mine := s == d.active
          let d := {d with news := d.news+1,answers := (d.answers + if mine then 0 else 1),came := [],strike := d.strike.map Strike.ask}
          run r fuel {d with chain := {owner := s,card,ability := k,source := if zone == .field then id else 0,target := some t} :: d.chain}
    | _ =>
      -- No answer: the chain resolves, or the event happens.
      run r fuel (if !d.chain.isEmpty then {d with resolving := true,came := []} else {d with came := [],strike := d.strike.map Strike.ask})
  | none =>
    if d.choosing then
      let d := {d with choosing := false}
      match m,d.waiting with
      | .aim t,l :: rest => run r fuel {d with waiting := {l with target := some t} :: rest}
      | _,_ :: rest => run r fuel {d with waiting := rest}
      | _,[] => run r fuel d
    else
      let s := d.active
      let count (d : CardDuel) : CardDuel := {d with moves := d.moves+1}
      match m with
      | .play n t => run r fuel (playCard r (count d) n t)
      | .cover n => match d.pick? s .hand n with
        | none => d
        | some d =>
          let id := d.fresh
          let d := count {d with fresh := id+1,late := d.late || d.fought}
          d.edit s fun p => {p with covers := p.covers ++ [{id,card := n,turn := d.turn}],cast := p.cast+1}
      | .use zone id card k t =>
        match ability? r card k with
        | none => d
        | some a =>
          match d.payAll? r s zone card (payer zone id) a.pays with
          | none => d
          | some d =>
            let d := count (if a.once then d.edit s fun p => {p with used := (card,k) :: p.used} else d)
            run r fuel ({d with late := d.late || d.fought}.later {owner := s,card,ability := k,source := if zone == Zone.field then id else 0,target := some t})
      | .attack id t =>
        let d := count {d with fought := true}
        run r fuel {(d.touch id ({· with ready := false})) with strike := some {attacker := id,target := t}}
      | _ => run r fuel ({d with ending := true,endless := d.endless || r.moves ≤ d.moves}.listen r s .dusk)

/-- Play one move of the player who must decide. Give only moves of `legal`. Another move can change the state in a way that the rules do not allow. -/
def step (r : Rules) (d : CardDuel) (m : Move) : CardDuel := if d.over then d else settle r (advance r d m)

/-! ## Start -/

/-- A list of cards with the cards beside it. -/
structure Deck where
  name : String
  cards : List Nat
  vault : List Nat := []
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

/-- Set up a duel. The first deck begins. -/
def start (r : Rules) (x y : Deck) (keepX keepY : Nat → Bool) (dice : Lab.Dice) : CardDuel :=
  let (hx,dx,dice) := open_ r keepX x.cards r.hand dice
  let (hy,dy,dice) := open_ r keepY y.cards r.second dice
  dawn r {a := {life := r.life,hand := hx,deck := dx,vault := x.vault},b := {life := r.life,hand := hy ++ r.gift,deck := dy,vault := y.vault},dice}

end Gamelib.CardDuel
