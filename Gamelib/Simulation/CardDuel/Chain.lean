import Gamelib.Simulation.CardDuel.Legal

/-! How a duel goes on between two decisions: effects that wait, answers, the chain, the parts of a fight and the ends of units. `run` does all of this until a player must decide. -/

namespace Gamelib.CardDuel

/-! ## Effects and the chain -/

/-- The zone from which `call`, `take`, `bury` and others take the target card. -/
def Aim.zone : Aim → Zone | .card z .. => z | .kept z => z | .every z .. | .rest z .. => z | .offered => .deck | .pair x y => if x matches .card .. | .top .. | .tops _ then x.zone else y.zone | _ => .deck

/-- Tell the units of the opponents that an effect took away: those of the list that are gone. -/
private def evict (r : Rules) (was : List (Side × Nat × Nat)) (d : CardDuel) : CardDuel :=
  was.foldl (fun d (s,id,card) => if (d.body? id).isSome then d else d.note r .ousted s card id) d

/-- The events of the design between two states. -/
def told (r : Rules) (by_ : Cause) (was d : CardDuel) : CardDuel :=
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
def skip (r : Rules) (d : CardDuel) : CardDuel := if d.passes+1 < (askers r d).length then {d with passes := d.passes+1} else d.close r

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
def blocked (r : Rules) (d : CardDuel) (w : War) (l : List (Nat × Nat)) : CardDuel :=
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
      if l.length = 1 || foreign s then run r fuel (d.setFront s ((d.sortBy (fun id => 1000000-((d.body? id).elim 0 (·.2.health))) (l.map (·.id))).headD 0)) else {ask d with leading := some s}
    | none =>
    match d.cull? r with
    | some (s,l) => if foreign s then run r fuel (d.remove r [(d.sortBy (fun id => (d.body? id).elim 0 (·.2.force)) l).headD 0]) else {ask d with culling := some s}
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
            let (k,dice) := if d.dream.isSome then (((d.expect? all).map all.idxOf).getD 0,d.dice) else d.dice.roll all.length
            run r fuel (({go {l with agreed := true,target := some (all.getD k t)} with dice,news := d.news+1}))
          else if foreign (if a.other then d.foe l.owner else l.owner) || (more.isEmpty && !(a.may && !l.agreed)) then run r fuel (go {l with agreed := true,target := if a.defers && r.chain && !d.resolving then none else some ((d.pickOne? (t :: more)).getD t)}) else {ask d with swapped := a.other}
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

end Gamelib.CardDuel
