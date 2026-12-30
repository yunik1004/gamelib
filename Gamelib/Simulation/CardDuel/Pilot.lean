import Gamelib.Simulation.CardDuel.Play

/-! Computer players for duels. A player searches the moves of its turn with a beam and knows only what a person at the table knows: `veil` replaces the hands and the covers of the other
players and each new card by unknown cards. With `guess`, the player also deals random hidden cards to the other player and prefers the plan that does best against their answers. -/

namespace Gamelib.CardDuel
open Lab (Dice)

/-- The taste of a computer player. All numbers are points. -/
structure Style where
  /-- One point of your life and of the life of the other player. -/
  life : Int := 10
  face : Int := 10
  /-- One point of attack and of health on the field. Health does not count in a clash. -/
  attack : Int := 20
  health : Int := 12
  /-- A card in the hand, and a card that waits face down. -/
  hand : Int := 30
  /-- At a table of more than two: how much of the weight of the opponents belongs to the strongest one, in percent. With 0 all of them count alike. With a larger number a player attacks the one in the lead,
  as people often do. -/
  leader : Int := 0
  /-- One card in the own deck. Raise it if duels are so long that an empty deck decides them, as at a table of many players. With 60 a player hardly draws more than necessary. -/
  deck : Int := 0
  cover : Int := 32
  /-- Other values for some cards in the hand and in the grave, such as parts of a combination. -/
  hold : List (Nat × Int) := []
  grave : List (Nat × Int) := []
  /-- More points for these cards face up on the table of their player, such as a unit that can stop effects. They count against you on the other side. -/
  prize : List (Nat × Int) := []
  /-- A card below a unit. -/
  below : Int := 6
  /-- A prize that the other player still has more than you, in rules with `prizes`, and a point of damage that the best strike of a unit does. Without all colors below the unit only a part of it counts. -/
  prizes : Int := 250
  strike : Int := 12
  /-- A card with `Card.ground` on the table. -/
  ground : Int := 45
  /-- The defense that you expect of a unit that lies face down. -/
  fog : Nat := 0
  /-- The points that an answer must gain. A high number keeps the answer for a greater danger. -/
  patience : Int := 0
  /-- More points that an answer with one of these cards must gain, such as a card that works once in a duel. -/
  save : List (Nat × Int) := []
  /-- Plans that the search keeps after each move, and the longest plan. -/
  beam : Nat := 4
  depth : Nat := 12
  /-- Random deals of the hidden cards for each of the best plans. Zero ignores answers. -/
  guess : Nat := 0
  /-- Percent of moves by chance. It stands for mistakes. -/
  slip : Nat := 0
  /-- Keep cards of the first hand up to this cost, and these cards in any case. -/
  keep : Nat := 3
  want : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- A deck with its player. -/
structure Entry where
  deck : Deck
  style : Style := {}
  deriving Repr, DecidableEq, Inhabited

def Style.keeps (y : Style) (r : Rules) (card : Nat) : Bool := y.want.contains card || (r.cards[card]?).any (·.cost ≤ y.keep)

/-- The state as the player `s` knows it. Hidden cards have the number after the last card. Cards of a hand that the other player showed
keep their number, and a place in a deck that only the other player knows is hidden. A unit that lies face down has no attack and the defense `fog`. -/
def veil (r : Rules) (d : CardDuel) (s : Side) (fog : Nat := 0) : CardDuel :=
  let blank := r.cards.size
  let hide (q : Seat) : Seat :=
    let field := if r.poses then q.field.map (fun b => if b.up then b else {b with card := blank,guise := none,attack := 0,defense := fog,traits := {}}) else q.field
    let covers := q.covers.map fun c => if c.up then c else {c with card := blank}
    let hand := if q.seen.isEmpty then q.hand.map fun _ => blank else
      (q.hand.foldl (init := (([] : List Nat),q.seen)) fun (l,seen) c => if seen.contains c then (c :: l,seen.erase c) else (blank :: l,seen)).1.reverse
    {q with hand,covers,field,costs := [],thrift := []}
  -- Mask the known places that only another player knows.
  let mask (p : Seat) : Seat := if p.dark.all (·.1 = s) then p else
    let hide (l : List Nat) := l.map fun c => if p.dark.any (fun x => x.1 != s && x.2 = c) then blank else c
    {p with top := hide p.top,bottom := hide p.bottom}
  let d := (d.after s).foldl (·.edit · hide) d
  let mask (p : Seat) : Seat := let p := mask p; if p.prizes.isEmpty then p else {p with prizes := p.prizes.map fun _ => blank}
  {d.mapSeats mask with dream := some s,log := []}

/-- The damage of the best strike of a unit. Without all colors only the part of the cards below it counts, and a little less. -/
private def might (r : Rules) (b : Body) : Int := ((r.cards[b.card]?).elim [] (·.abilities)).foldl (init := (0 : Int)) fun best a =>
  if !a.strike then best else
  let n : Nat := a.does.foldl (fun n e => match e with | .smite k | .hurt k => n+k | _ => n+1) 0
  let fuel := b.asks a.fuel
  let all := (fuel.map (·.2)).sum
  -- Cards of a wrong color help only where the strike takes any color.
  let l := b.wells r
  let much (l : List Well) : Nat := (l.map (·.much)).sum
  let typed := (fuel.map fun (c,n) => if c = 0 then 0 else min n (much (l.filter (·.hues.contains c)))).sum
  let have_ := if b.fueled r fuel then all else min (all-1) (typed+min ((fuel.lookup 0).getD 0) (much l-typed))
  max best (if all ≤ have_ then 4*n else 3*n*have_/max 1 all : Nat)

/-- What a state is worth for a player. It reads no hidden card. At a table of more than two, the opponents who are left share the weight of one, and each
opponent who is out counts more than all cards on the table. The strongest attack of a single opponent is the danger. -/
def score (r : Rules) (y : Style) (d : CardDuel) (s : Side) : Int :=
  match d.result with
  | some (.won t) => if d.allied t s then 1000000 else -1000000
  | some .tie => -500000
  | none =>
    if (d.seat s).out then -900000 else
    let whole (p : Seat) : Seat := if p.armor = 0 then p else {p with life := p.life+p.armor}
    let p := whole (d.seat s)
    let rivals := (d.foes s).map fun t => (t,whole (d.seat t))
    let prize (c : Nat) : Int := if y.prize.isEmpty then 0 else (y.prize.lookup c).getD 0
    let units (p : Seat) : Int := p.field.foldl (init := if y.prize.isEmpty then 0 else p.covers.foldl (fun n c => if c.up then n+prize c.card else n) 0) fun n b =>
      let t := b.words
      -- A unit that defends still counts most of its attack, because it can turn.
      let power : Nat := if b.pose == .attack then b.force else max (b.force*3/4) b.wall
      let n := n + (if b.speaks then prize b.card else 0) + y.below*b.below.length
      let extra : Int := (if t.guard then 4 else 0) + (if t.shield then y.attack else 0) + (if t.drain then y.attack/2 else 0) + if t.venom then y.attack else 0
      n + y.attack*power + (if r.clash then 0 else y.health*b.health) + extra + if r.lead then y.strike*might r b/4 + (if b.helpless then -20 else 0) - (b.ails.length*6 : Nat) else 0
    let force (p : Seat) : Nat := p.field.foldl (fun n b => if b.pose == .attack then n+b.force else n) 0
    let guards (p : Seat) : Nat := p.field.foldl (fun n b => if r.wall || b.words.guard then n + (if r.clash then b.guards else b.health) else n) 0
    -- Units that rest cannot block, and each other unit stops one attacker.
    let through (p q : Seat) : Nat := (((q.field.filter fun b => !b.words.still && !b.words.post).map (·.force)).mergeSort (fun a b => b ≤ a) |>.drop (p.field.countP fun b => !b.rested && !b.words.meek && !b.words.post)).sum
    let front (t : Side) (q : Seat) : Int := if !r.lead then 0 else y.prizes*((q.prizes.length : Int)-p.prizes.length) + ((d.front? s).elim 0 (might r)-(d.front? t).elim 0 (might r))*y.strike/8
    let grown (p : Seat) : Nat := if r.sources then p.covers.countP fun c => (r.cards[c.card]?).any (·.ground) else 0
    let cards : Int := if !r.lead then p.hand.foldl (fun n c => n + (y.hold.lookup c).getD y.hand) 0 else
      -- A card that gives color belongs below a unit, and many cards in the hand help little.
      let (grounds,others) := p.hand.partition fun c => (y.hold.lookup c).isNone && (r.cards[c]?).any (·.ground)
      let full := (others.take 8).foldl (fun n c => n + (y.hold.lookup c).getD y.hand) 0
      let below := (p.field.map fun b => min 4 b.below.length).sum
      -- An empty deck loses.
      full + (others.length-8 : Nat) + 6*(min 5 grounds.length : Nat) + 10*(below : Nat) - if r.dry then 25*(10-p.deck.length : Nat) else 0
    let rest : Int := if y.grave.isEmpty then 0 else p.grave.foldl (fun n c => n + (y.grave.lookup c).getD 0) 0
    -- A spell that lies face down is worth a little less than in the hand, because it can be destroyed there.
    let waits : Int := y.ground*(grown p : Int) + if r.poses then p.covers.foldl (fun n c => n + if !c.up && (r.cards[c.card]?).any (·.kind == .spell) then y.hand-5 else y.cover) 0 else y.cover*((p.covers.length-grown p : Nat) : Int)
    -- The next attack can end the duel. Half of a normal loss counts for a threat.
    let danger := (rivals.map fun (_,q) => if r.lead then 0 else if r.ranks then through p q else force q).foldl max 0
    let risk : Int := if p.life + guards p ≤ danger then 40*y.life else if p.life ≤ 2*(danger - guards p) then 8*y.life else 0
    let press : Int := if r.lead then 0 else if rivals.any fun (_,q) => q.life + guards q ≤ (if r.ranks then through q p else force p) then 15*y.face else 0
    let values : List Int := rivals.map fun (t,q) =>
      y.face*q.life + units q + y.hand*(if r.lead then min 8 q.hand.length else q.hand.length : Nat) + y.ground*(grown q : Int) + y.cover*((q.covers.length-grown q : Nat) : Int) - front t q
    let theirs : Int := values.sum
    -- An opponent who is out is worth more than one who is in reach. Without this, a player spares the last life of an opponent.
    let gone : Int := if d.more.isEmpty then 0 else ((List.range d.width).countP fun t => (d.seat ⟨t⟩).out && !d.allied ⟨t⟩ s : Nat)*10000
    let stock : Int := if y.deck = 0 then 0 else y.deck*((p.deck.length : Int)-p.tired)
    y.life*p.life + units p + cards + waits + rest - risk + press + gone + stock - if d.more.isEmpty then theirs else
      let mean := theirs/(max 1 rivals.length : Nat)
      if y.leader = 0 then mean else mean + y.leader*(values.foldl max (values.headD 0)-mean)/100

/-- The best answer, target or pass of a player who must decide outside the main phase. An answer must gain `patience` points, and the points that `save` names for its card. -/
def reply (r : Rules) (y : Style) (d : CardDuel) : Move :=
  let s := d.turnOf
  let v := d.veil r s y.fog
  let kept (m : Move) : Int := if d.window.isSome && !y.save.isEmpty then match m with | .use _ _ card .. => (y.save.lookup card).getD 0 | _ => 0 else 0
  -- A block or an order of blockers counts when the fight is over.
  let war := d.war.any (·.ask)
  let after (v : CardDuel) (m : Move) : Int := (if war then (v.step r m).step r .pass else v.step r m).score r y s - kept m
  -- To face another opponent is worth what the best answer against this one is worth.
  let value (m : Move) : Int := match m with
    | .face _ => let v := v.step r m; ((v.legal r).filter (!· matches .pass)).foldl (fun n m => max n (after v m)) (-3000000)
    | m => after v m
  match d.legal r with
  | [] => .pass
  | [m] => m
  | l =>
    let base := if d.window.isSome then value .pass + y.patience else if war && l.contains .pass then (v.step r .pass).score r y s else -2000000
    (l.foldl (init := ((.pass : Move),base)) fun best m => if m == .pass then best else let n := value m; if best.2 < n then (m,n) else best).1

/-- Whole attacks for rules with `ranks`: all units, all but one, the strongest ones and each unit alone. Each attack ends with the move that starts it. -/
private def charges (d : CardDuel) (l : List Move) : List (List Move) :=
  let force (m : Move) : Nat := match m with | .attack id _ => (d.body? id).elim 0 (·.2.force) | _ => 0
  let face := (l.filter (· matches .attack _ none)).mergeSort fun a b => force b ≤ force a
  let posts := (l.filterMap fun | .attack _ (some t) => some t | _ => none).eraseDups
  let sets := (List.range face.length).flatMap (fun k => [face.take (k+1),[face.getD k .pass]] ++ if 2 < face.length then [face.eraseIdx k] else [])
  -- Against another target: units until its health is used up.
  let hunts := posts.map fun t =>
    let l := (l.filter fun | .attack _ (some x) => x = t | _ => false).mergeSort fun a b => force b ≤ force a
    (l.foldl (fun ((out,left) : List Move × Nat) m => if left = 0 then (out,left) else (out ++ [m],left-force m)) ([],(d.body? t).elim 0 (·.2.health))).1
  ((sets ++ hunts).filter (!·.isEmpty)).eraseDups.map (· ++ [.pass])

/-- What the active player can try next, each time as a list of moves: whole attacks and single moves, against the opponent whom the player faces and after a turn to each other one. -/
private def tries (r : Rules) (g : CardDuel) : List (List Move) :=
  let of_ (g : CardDuel) : List (List Move) :=
    let all := (g.legal r).filter (!· matches .face _ | .yield _)
    let (joins,others) := if r.ranks && !g.choosing && g.window.isNone then all.partition (· matches .attack ..) else ([],all)
    charges g joins ++ others.map ([·])
  if g.more.isEmpty then of_ g else of_ g ++ ((g.legal r).filter (· matches .face _)).flatMap fun f => ((of_ (g.step r f)).filter (· != [.pass])).map (f :: ·)

/-- Plans of the active player with their points, the best first. A state counts as if the turn ends there. -/
def plans (r : Rules) (y : Style) (d : CardDuel) : List (Int × List Move) := Id.run do
  let s := d.active
  let v := d.veil r s y.fog
  let mut found : List (Int × List Move) := [(v.score r y s,[])]
  let mut layer : List (CardDuel × List Move) := [(v,[])]
  -- A battle without a unit that can attack is no plan.
  let armed (g : CardDuel) : Bool := (g.seat s).field.any fun b => b.ready && 0 < b.force && b.pose == .attack && !b.words.still
  for _ in [0:y.depth] do
    let mut next : List (Int × CardDuel × List Move) := []
    for (g,path) in layer do
      for l in tries r g do
        let m := (l.find? (!· matches .face _)).getD .pass
        -- An own answer in the own turn is part of the plan if both players can answer. Otherwise the plan ends its account there, and `reply` decides later.
        -- The end of the battle is part of the plan too, because cards can follow it.
        if m == .pass && !g.choosing && !(r.both && g.window.isSome) && !(r.stages && g.stage == .battle && g.window.isNone) then continue
        if m == .battle && !armed g then continue
        -- A spell that was set in this turn could have come from the hand at once.
        if let .reveal id .. := m then if (g.cover? id).any (·.2.turn = g.turn) then continue
        let h := l.foldl (·.step r ·) g
        let n := h.score r y s
        let same := next.any fun (k,x,_) => k = n && x.choosing = h.choosing && x.stage == h.stage && (!r.both || x.window = h.window) &&
          let a := x.seat s; let b := h.seat s
          x.war == h.war && x.leading == h.leading && a.front = b.front && a.sown = b.sown && a.mana = b.mana && a.hand.length = b.hand.length && a.field.length = b.field.length && a.summons = b.summons && (x.more.isEmpty || (x.sides.map fun t => (x.seat t).life) == h.sides.map fun t => (h.seat t).life)
        if same then continue
        let path := l.reverse ++ path
        if !h.choosing && !(r.both && h.window.isSome) then found := (n,path) :: found
        -- A strike ends the turn, and the plan ends with it.
        if !h.over && (!r.lead || h.turn = g.turn) then next := (n,h,path) :: next
    if next.isEmpty then break
    layer := ((next.mergeSort fun a b => b.1 ≤ a.1).take y.beam).map (·.2)
  return ((found.mergeSort fun a b => b.1 ≤ a.1).take 6).map fun (n,l) => (n,l.reverse)

/-- Deal the hidden cards of the player `t` by chance. `pool` is the whole deck of this player, as experience or a list of popular decks tells it. Cards that both players see are not dealt again. -/
def imagine (r : Rules) (d : CardDuel) (s : Side) (pool : List Nat) (dice : Dice) (t : Side := d.foe s) : CardDuel :=
  let q := d.seat t
  let left := (q.grave ++ q.exile ++ (q.field.filter (·.up)).map (·.card) ++ (q.covers.filter (·.up)).map (·.card)).foldl (·.erase ·) pool
  -- Both players know the cards of these places, so they are not in the hand.
  let known := ((q.top ++ q.bottom).filter fun c => c < r.cards.size && !q.dark.any fun x => x.1 != s && x.2 = c)
  let left := known.foldl (·.erase ·) left
  -- Cards that the other player showed are in the hand.
  let shown := (q.hand.foldl (init := (([] : List Nat),q.seen)) fun (l,seen) c => if seen.contains c then (c :: l,seen.erase c) else (l,seen)).1
  let left := shown.foldl (·.erase ·) left
  let (hand,left,dice) := deal (q.hand.length-shown.length) left dice
  let hand := shown ++ hand
  let down := q.covers.filter (!·.up)
  let (covers,_,dice) := deal down.length (left.filter fun c => (r.cards[c]?).any fun x => x.kind == .trap || (r.poses && x.kind == .spell)) dice
  let left := covers.foldl (·.erase ·) left
  let dark := q.field.filter (!·.up)
  let (units,_,dice) := if dark.isEmpty then ([],[],dice) else deal dark.length (left.filter fun c => (r.cards[c]?).any fun x => x.kind == .unit && !x.vault) dice
  let left := units.foldl (·.erase ·) left
  let (prizes,left,dice) := deal q.prizes.length left dice
  let prizes := prizes ++ List.replicate (q.prizes.length-prizes.length) r.cards.size
  -- Without enough fitting cards in the pool, the other hidden cards stay unknown.
  let covers := (down.map (·.id)).zip (covers ++ List.replicate down.length r.cards.size)
  let units := (dark.map (·.id)).zip units
  let covers := q.covers.map fun x => if x.up then x else {x with card := (covers.lookup x.id).getD r.cards.size}
  let field := if units.isEmpty then q.field else q.field.map fun b => match units.lookup b.id with
    | some c => {(r.cards.getD c default).body b.id c with pose := .hidden,place := b.place,since := b.since}
    | none => b
  {d.edit t fun p => {p with hand,prizes,deck := known ++ left,top := p.top.filter known.contains,bottom := p.bottom.filter known.contains,covers,field} with dream := none,dice,log := []}

/-- Follow a plan in a known world. The other players answer with their styles `z`, and the plan stops when it is no longer legal. -/
def follow (r : Rules) (y : Style) (z : Side → Style) (d : CardDuel) (plan : List Move) : CardDuel := Id.run do
  let s := d.active
  let mut d := d
  let mut plan := plan
  for _ in [0:60] do
    if d.over then break
    if d.window.isSome || (d.choosing && d.turnOf != s) then d := d.step r (reply r (if d.turnOf = s then y else z d.turnOf) d)
    else match plan with
      | [] => break
      | m :: rest => if (d.legal r).contains m then d := d.step r m
                     plan := rest
  return d

/-- The next moves of the active player. With `guess`, the first plans are played against random hidden cards, and the plan with the best mean wins. -/
def think (r : Rules) (y : Style) (others : Side → Entry) (d : CardDuel) (dice : Dice) : List Move × Dice :=
  let all := plans r y d
  if y.guess = 0 || all.length < 2 then ((all.head?).elim [] (·.2),dice) else
  let s := d.active
  let worlds := (List.range y.guess).map fun k => (d.after s).foldl (fun e t => e.imagine r s (others t).deck.cards e.dice t) {d with dice := Dice.ofSeed ((dice.state.toNat + k) % 1000000007)}
  let rows := all.map fun (_,l) => ((worlds.map fun w => (follow r y (fun t => (others t).style) w l).score r y s).sum,l)
  ((rows.foldl (fun best x => if best.1 < x.1 then x else best) (rows.headD (0,[]))).2,(dice.roll 2).2)

/-- Play a whole duel of all these players and keep all moves in their order. Give the moves to `step`, after the same `startTable`, to see each state again. The first entry begins. -/
def playTableMoves (r : Rules) (l : List Entry) (dice : Dice) : CardDuel × List Move := Id.run do
  let who := l.toArray
  let entry (s : Side) : Entry := who.getD s.place default
  let mut d := startTable r (l.map fun x => (x.deck,x.style.keeps r)) dice
  let mut done : List Move := []
  let mut mind := Dice.ofSeed (dice.state.toNat % 1000000007 + 77)
  let mut plan : List Move := []
  let mut fresh := true
  let mut made := 0
  -- In a common turn, the partners who have made their moves.
  let mut ready : Nat × List Side := (0,[])
  for _ in [0:r.turns*(r.moves+4)*4*(l.length-1)] do
    if d.over then break
    let s := d.turnOf
    let me := entry s
    let mut move : Move := .pass
    if d.window.isSome || d.shedding || s != d.active || !d.opening.isEmpty then move := reply r me.style d
    else
      let (slip,mind') := if me.style.slip = 0 then (false,mind) else mind.chance me.style.slip
      mind := mind'
      if slip then
        let l := d.legal r
        let (k,mind') := mind.roll l.length
        mind := mind'
        move := l.getD k .pass
        fresh := true
      else
        if fresh then
          let (l,mind') := think r me.style entry d mind
          mind := mind'
          plan := l
          made := 0
          fresh := false
        match plan with
        | [] => fresh := true
        | m :: rest =>
          if (d.legal r).contains m then
            move := m
            plan := rest
            made := made+1
            if rest.isEmpty && me.style.depth ≤ made then fresh := true
          else
            -- An event changed the state. Think again before the next move.
            fresh := true
            if made = 0 then move := reply r {me.style with patience := 0} d else continue
    -- A unit that must attack leaves no way to end the battle.
    if move == .pass && d.window.isNone && (d.seat s).field.any (·.words.eager) then
      let l := d.legal r
      if !l.contains .pass then move := l.headD .pass
    if d.joint && move == .pass && d.window.isNone && !d.choosing then
      if ready.1 != d.turn then ready := (d.turn,[])
      ready := (d.turn,s :: ready.2)
      let l := d.legal r
      if let some t := d.crew.find? fun t => !ready.2.contains t && l.contains (.yield t) then
        move := .yield t
        fresh := true
        plan := []
    let news := d.news
    d := d.step r move
    done := move :: done
    -- New cards and answers change the plan.
    if d.news != news then fresh := true
  return (d,done.reverse)

def playTable (r : Rules) (l : List Entry) (dice : Dice) : CardDuel := (playTableMoves r l dice).1

/-- `playTableMoves` for two players, after `start`. -/
def playMoves (r : Rules) (x y : Entry) (dice : Dice) : CardDuel × List Move := playTableMoves r [x,y] dice

/-- Play a whole duel. The first entry begins. -/
def play (r : Rules) (x y : Entry) (dice : Dice) : CardDuel := (playMoves r x y dice).1

end Gamelib.CardDuel
