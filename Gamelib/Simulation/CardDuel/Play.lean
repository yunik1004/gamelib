import Gamelib.Simulation.CardDuel.Chain

/-! The course of a duel: the start, the turns and the moves of the players. `step` plays one legal move and goes on until a player must decide. -/

namespace Gamelib.CardDuel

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

/-- Go on after a move until a player must decide. `old` is the state before the move. -/
private def goOn (r : Rules) (old d : CardDuel) : CardDuel := run r fuel (told r .play old d)

/-- A player answers, or lets the next one answer. -/
private def answerMove (r : Rules) (d : CardDuel) (s : Side) (m : Move) : CardDuel :=
  let old := d
  let d := {d with window := none}
  match m with
  | .use zone id card k t paid =>
    match useBy r d s zone id card k t paid with
    | none => d
    | some (d,l) =>
      let mine := d.acts s
      let d := {d with news := d.news+1,answers := (d.answers + if mine then 0 else 1),came := [],strike := d.strike.map Strike.ask,attempt := d.attempt.map Attempt.ask,passes := 0,
                        fight := d.fight.map fun (f : Fight) => {f with spent := f.spent || f.beat == Beat.count}}
      goOn r old {d with chain := l :: d.chain}
  | .face t => {d.face s t with window := some s}
  | _ => goOn r old (skip r d)

/-- A player saves a card with one of its abilities, or lets it go. -/
private def saveMove (r : Rules) (d : CardDuel) (m : Move) : CardDuel :=
  let old := d
  let d := {d with choosing := false,saving := none}
  match d.rescue? r,m with
  | some (t,id,_),.use zone source card k _ paid =>
    match useBy r d t zone source card k .none paid with
    | none => goOn r old {d with refused := id :: d.refused}
    | some (d,l) => run r fuel (resolve r (told r .play old (d.spare id)) {l with target := some .none})
  | some (_,id,_),_ => goOn r old {d with refused := id :: d.refused}
  | none,_ => goOn r old d

/-- A player names the unit that goes because there are too many. -/
private def cullMove (r : Rules) (d : CardDuel) (m : Move) : CardDuel :=
  let old := d
  let d := {d with choosing := false,culling := none}
  match d.cull? r with
  | none => goOn r old d
  | some (_,l) => goOn r old (d.remove r [match m with | .aim (.body id) => if l.contains id then id else l.getLastD 0 | _ => l.getLastD 0])

/-- A player lays its first units. -/
private def openMove (r : Rules) (d : CardDuel) (s : Side) (rest : List Side) (m : Move) : CardDuel :=
  match m with
  | .play n _ _ => d.layFirst r s n
  | _ =>
    -- A plan ends with the first units.
    if d.dream.isSome then {d with opening := rest} else
    if rest.isEmpty then dawn r {d with opening := [],choosing := false} else {d with opening := rest}

/-- A player names its new front unit. -/
private def leadMove (r : Rules) (d : CardDuel) (s : Side) (m : Move) : CardDuel :=
  let old := d
  let d := {d with choosing := false,leading := none}
  goOn r old (match m with | .aim (.body id) => if (d.seat s).field.any (·.id = id) then d.setFront s id else d | _ => d)

/-- A player blocks, or puts the blocks of an attacker in order. -/
private def warMove (r : Rules) (d : CardDuel) (w : War) (m : Move) : CardDuel :=
  let old := d
  let d := {d with choosing := false}
  match w.stage,m with
  | .block,.block b a => goOn r old {d with war := some {w with blocks := w.blocks ++ [(b,a)],ask := false}}
  | .order,.first k => match w.unsorted? d with
    | none => goOn r old {d with war := some {w with ask := false}}
    | some id =>
      let left := ((w.wall d id).map (·.id)).filter (!w.placed.contains ·)
      let placed := w.placed ++ (left[k]?).toList
      let left := left.eraseIdx k
      if 1 < left.length then goOn r old {d with war := some {w with placed,ask := false}} else
      goOn r old {d with war := some {w with blocks := (placed ++ left).map (·,id) ++ w.blocks.filter (·.2 != id),sorted := id :: w.sorted,placed := [],ask := false}}
  | .block,_ => goOn r old (blocked r d w (w.sound d))
  | _,_ => goOn r old {d with war := some {w with ask := false,sorted := (w.unsorted? d).toList ++ w.sorted}}

/-- A player drops a card at the end of its turn. -/
private def shedMove (r : Rules) (d : CardDuel) (m : Move) : CardDuel :=
  let old := d
  let hand := (d.seat d.active).hand
  let card := match m with | .shed c => if hand.contains c then c else hand.headD 0 | _ => hand.headD 0
  let d := (d.pick? d.active .hand card).elim d fun d => (d.inter r d.active [card]).note r .discarded d.active card
  if r.keep.any (· < (d.seat d.active).hand.length) then d else goOn r old {d with choosing := false,shedding := false}

/-- A player chooses for an effect: a place, a card to build, the next text, a new target of an attack, or a target. -/
private def chooseMove (r : Rules) (d : CardDuel) (m : Move) : CardDuel :=
  let old := d
  let d := {d with choosing := false,swapped := false}
  match d.placing,d.forges with
  | x :: rest,_ =>
    let d := {d with placing := rest}
    goOn r old (match m with | .put place pose => d.lie r x place pose | _ => d)
  | [],x :: rest =>
    let d := {d with forges := rest}
    goOn r old (match m with | .build card recipe parts => d.construct r x.side card recipe parts | _ => d)
  | [],[] =>
    if !(d.ties r).isEmpty then
      let k := match m with | .first k => if k < (d.ties r).length then k else 0 | _ => 0
      goOn r old {d with waiting := (d.waiting[k]?).toList.map ({· with first := true}) ++ d.waiting.eraseIdx k}
    else if d.asking?.isNone && d.strike.any (·.again) then
      goOn r old {d with strike := match m,d.strike with
        | .attack _ t,some x => some {x with target := t,foes := (d.seat (x.foe d)).field.map (·.id),again := false,asked := true}
        | _,_ => none}
    else
    -- An effect that waits for the chain keeps a late target open.
    let set (l : Link) (t : Target) : Link := {l with agreed := true,target := if !d.resolving && r.chain && (ability? r l.card l.ability).any (fun a => a.defers) then none else some t}
    let change (l : List Link) : List Link := match m,l with | .aim t,l :: rest => set l t :: rest | _,_ :: rest => rest | _,[] => []
    goOn r old (if d.resolving then {d with chain := change d.chain} else {d with waiting := change d.waiting})

/-- Count a move of the main phase. -/
private def tallied (d : CardDuel) : CardDuel := {d with moves := d.moves+1}
/-- A move after a fight belongs to the second main phase. -/
private def afterFight (d : CardDuel) : CardDuel := {d with late := d.late || d.fought}

/-- Lay a card face down. -/
private def coverMove (r : Rules) (d : CardDuel) (s : Side) (n : Nat) (paid : List (List Nat)) : CardDuel :=
  let old := d
  let unit := (r.cards[n]?).filter (·.kind == .unit)
  match (d.payAll? r s .hand n 0 (unit.elim [] (·.pays)) paid).bind (·.pick? s .hand n) with
  | none => d
  | some d =>
    let id := d.fresh
    let d := (tallied (afterFight {d with fresh := id+1})).edit s fun p => {p with cast := p.cast+1}
    match unit with
    | none => let d := {d with fresh := id}.rack r s s n false; if r.lanes || !d.heard.isEmpty then goOn r old d else d
    | some c =>
      let body := {c.body id n with pose := .hidden,place := ((d.free r s).head?).getD 0,since := d.turn}
      goOn r old (({d with placing := if r.spots.isEmpty then d.placing else d.placing ++ [({side := s,id,poses := [.hidden]} : Placing)]}.edit s fun p => {p with summons := p.summons-1,field := p.field ++ [body]}).note r .laid s n id)

/-- Use an ability, or strike with a front unit. -/
private def useMove (r : Rules) (d : CardDuel) (s : Side) (zone : Zone) (id card k : Nat) (t : Target) (paid : List (List Nat)) : CardDuel :=
  let old := d
  match useBy r d s zone id card k t paid with
  | none => d
  | some (e,l) =>
    let e := afterFight (tallied e)
    if !(ability? r card k).any (·.strike) then goOn r old (e.later l) else
    let e := {e with final := true}
    -- A unit in a daze can hurt itself in place of the strike.
    if d.dream.isSome || !(d.body? id).any (·.2.ails.contains .daze) then goOn r old (e.later l) else
    let (k,dice) := e.dice.roll 2
    let e := {e with dice,news := e.news+1}
    goOn r old (if k = 0 then e.later l else e.stumble r id)

/-- A unit attacks. With `Rules.ranks` it joins the other attackers. -/
private def attackMove (r : Rules) (d : CardDuel) (s : Side) (id : Nat) (t : Option Nat) : CardDuel :=
  let old := d
  let against := if d.more.isEmpty then [] else [(id,d.foe s)]
  if r.ranks then tallied {d with war := some (match d.war with | some w => {w with attackers := w.attackers ++ [(id,t)],against := w.against ++ against} | none => {attackers := [(id,t)],against})} else
  let d := tallied {d with fought := !r.stages || d.fought}
  let d := (d.body? id).elim d fun (_,b) => d.note r .attacks s b.card id
  goOn r old {(d.touch id fun b => {(if b.words.lurk then b.unlearn {lurk := true} else b) with ready := (b.words.double && b.struck = 0) || b.words.wide,struck := b.struck+1,turned := true,met := t.toList ++ b.met}) with
    strike := some {attacker := id,target := t,side := (against.head?).map (·.2),foes := (d.seat (d.foe s)).field.map (·.id)}}

/-- End the choice of attackers, the battle or the turn. -/
private def passMove (r : Rules) (d : CardDuel) (s : Side) : CardDuel :=
  let old := d
  if let some w := d.war then
    -- The attack begins.
    let d := {d with war := some {w with stage := .block},fought := true,pause := r.both,passes := 0,tick := d.tick+1}
    goOn r old (w.attackers.foldl (init := d) fun d (id,_) => (d.body? id).elim d fun (_,b) =>
      (d.touch id fun b => {(if b.words.lurk then b.unlearn {lurk := true} else b) with rested := !b.words.watchful,struck := b.struck+1,turned := true}).note r .attacks s b.card id)
  else
  if r.stages && d.stage == .battle then goOn r old ({d with stage := .last,fought := true,pause := r.both,passes := 0,tick := d.tick+1}.note r .truce s 0) else
  endTurn r (told r .play old d)

/-- A player plays a move of the main phase. -/
private def mainMove (r : Rules) (d : CardDuel) (m : Move) : CardDuel :=
  let old := d
  let s := d.active
  match m with
  | .play n t paid => goOn r old (tallied (playCard r d n t paid))
  | .reveal id t paid => match d.cover? id with
    | none => d
    | some (_,c) => goOn r old (tallied (playCard r d c.card t paid (some id)))
  | .cover n paid => coverMove r d s n paid
  | .use zone id card k t paid => useMove r d s zone id card k t paid
  | .turn id => goOn r old (match d.body? id with
    | none => d
    | some (_,b) => (tallied (afterFight d)).pose r id (if b.pose == .attack then .defense else .attack) |>.touch id ({· with turned := true}))
  | .build card recipe parts => goOn r old ((afterFight (tallied d)).construct r s card recipe parts)
  | .hang n => match d.pick? s .hand n with
    | none => d
    | some d => goOn r old ((afterFight (tallied d)).rack r s s n true d.turn 0 true)
  | .swing l => goOn r old ((swingBy r ((afterFight (tallied d)).edit s fun p => {p with swung := true}) s l).getD d)
  | .block .. => d
  | .face t => d.face s t
  | .yield t => {d.edit s ({· with faced := true}) with active := t}
  | .retreat to_ => match d.front? s with
    | none => d
    | some b =>
      let l := (b.burns? r (b.toll r) []).getD []
      goOn r old (((afterFight (tallied d)).unload r b.id l).setFront s to_ |>.edit s ({· with retreated := true}))
  | .attack id t => attackMove r d s id t
  | .battle => goOn r old ({d with stage := .battle,pause := r.both,passes := 0,tick := d.tick+1}.note r .battle s 0)
  | .aim _ | .put .. | .first _ | .shed _ | .pass => passMove r d s

/-- Play one move of the player who must decide, without the change of turns. -/
private def advance (r : Rules) (d : CardDuel) (m : Move) : CardDuel :=
  if let some s := d.window then answerMove r d s m
  else if d.saving.isSome then saveMove r d m
  else if d.culling.isSome then cullMove r d m
  else if let s :: rest := d.opening then openMove r d s rest m
  else if let some s := d.leading then leadMove r d s m
  else if let some w := d.war.filter (·.ask) then warMove r d w m
  else if d.shedding then shedMove r d m
  else if d.choosing then chooseMove r d m
  else mainMove r d m

/-- Play one move of the player who must decide. Give only moves of `legal`. Another move can change the state in a way that the rules do not allow. -/
def step (r : Rules) (d : CardDuel) (m : Move) : CardDuel :=
  if d.over then d else
  -- After another move, the player can turn to an opponent again.
  let d := if d.more.isEmpty || m matches .face _ then d else if d.joint && !(m matches .yield _) then d.mapSeats ({· with faced := false}) else if m matches .yield _ then d else d.edit d.turnOf ({· with faced := false})
  settle r (advance r d m)
/-- Play these moves one after the other. -/
def steps (r : Rules) (d : CardDuel) (moves : List Move) : CardDuel := moves.foldl (step r) d

/-- Play these moves as long as each one is legal. The answer is `none` after a move that the player cannot make. -/
def follow? (r : Rules) (d : CardDuel) (moves : List Move) : Option CardDuel := moves.foldlM (fun d m => if (legal r d).contains m then some (step r d m) else none) d
/-- Play the first legal move that fits, for each entry. The answer is `none` if no legal move fits. -/
def followBy? (r : Rules) (d : CardDuel) (moves : List (Move → Bool)) : Option CardDuel := moves.foldlM (fun d fits => ((legal r d).find? fits).map (step r d)) d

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
