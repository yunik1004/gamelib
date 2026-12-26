import Gamelib.Simulation.CardDuel.Play

/-! Computer players for duels. A player searches the moves of its turn with a beam and knows only what a person at the table knows: `veil` replaces the hand and the covers of the other
player and each new card by unknown cards. With `guess`, the player also deals random hidden cards to the other player and prefers the plan that does best against their answers. -/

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
  cover : Int := 32
  /-- Other values for some cards in the hand and in the grave, such as parts of a combination. -/
  hold : List (Nat × Int) := []
  grave : List (Nat × Int) := []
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

/-- The state as the player `s` knows it. Hidden cards have the number after the last card. -/
def veil (r : Rules) (d : CardDuel) (s : Bool) : CardDuel :=
  let blank := r.cards.size
  {d.edit (!s) fun p => {p with hand := p.hand.map fun _ => blank,covers := p.covers.map ({· with card := blank})} with dream := some s,log := []}

/-- What a state is worth for a player. It reads no hidden card. -/
def score (r : Rules) (y : Style) (d : CardDuel) (s : Bool) : Int :=
  match d.result with
  | some (.won t) => if t = s then 1000000 else -1000000
  | some .tie => -500000
  | none =>
    let p := d.seat s
    let q := d.seat !s
    let units (p : Seat) : Int := p.field.foldl (init := 0) fun n b =>
      let t := b.traits
      let extra : Int := (if t.guard then 4 else 0) + (if t.shield then y.attack else 0) + (if t.drain then y.attack/2 else 0) + if t.venom then y.attack else 0
      n + y.attack*b.attack + (if r.clash then 0 else y.health*b.health) + extra
    let force (p : Seat) : Nat := p.field.foldl (fun n b => n+b.attack) 0
    let guards (p : Seat) : Nat := p.field.foldl (fun n b => if r.wall || b.traits.guard then n + (if r.clash then b.attack else b.health) else n) 0
    let cards : Int := p.hand.foldl (fun n c => n + (y.hold.lookup c).getD y.hand) 0
    let rest : Int := if y.grave.isEmpty then 0 else p.grave.foldl (fun n c => n + (y.grave.lookup c).getD 0) 0
    -- The next attack can end the duel. Half of a normal loss counts for a threat.
    let danger := force q
    let risk : Int := if p.life + guards p ≤ danger then 40*y.life else if p.life ≤ 2*(danger - guards p) then 8*y.life else 0
    let press : Int := if q.life + guards q ≤ force p then 15*y.face else 0
    y.life*p.life - y.face*q.life + units p - units q + cards - y.hand*q.hand.length + y.cover*(p.covers.length : Int) - y.cover*(q.covers.length : Int) + rest - risk + press

/-- The best answer, target or pass of a player who must decide outside the main phase. An answer must gain `patience` points, and the points that `save` names for its card. -/
def reply (r : Rules) (y : Style) (d : CardDuel) : Move :=
  let s := d.turnOf
  let v := d.veil r s
  let kept (m : Move) : Int := if d.window.isSome && !y.save.isEmpty then match m with | .use _ _ card _ _ => (y.save.lookup card).getD 0 | _ => 0 else 0
  let value (m : Move) : Int := (v.step r m).score r y s - kept m
  match d.legal r with
  | [] => .pass
  | [m] => m
  | l =>
    let base := if d.window.isSome then value .pass + y.patience else -2000000
    (l.foldl (init := ((.pass : Move),base)) fun best m => if m == .pass then best else let n := value m; if best.2 < n then (m,n) else best).1

/-- Plans of the active player with their points, the best first. A state counts as if the turn ends there. -/
def plans (r : Rules) (y : Style) (d : CardDuel) : List (Int × List Move) := Id.run do
  let s := d.active
  let v := d.veil r s
  let mut found : List (Int × List Move) := [(v.score r y s,[])]
  let mut layer : List (CardDuel × List Move) := [(v,[])]
  for _ in [0:y.depth] do
    let mut next : List (Int × CardDuel × List Move) := []
    for (g,path) in layer do
      for m in g.legal r do
        if m == .pass && !g.choosing then continue
        let h := g.step r m
        let n := h.score r y s
        let same := next.any fun (k,x,_) => k = n && x.choosing = h.choosing &&
          let a := x.seat s; let b := h.seat s
          a.mana = b.mana && a.hand.length = b.hand.length && a.field.length = b.field.length && a.summons = b.summons
        if same then continue
        if !h.choosing then found := (n,m :: path) :: found
        if !h.over then next := (n,h,m :: path) :: next
    if next.isEmpty then break
    layer := ((next.mergeSort fun a b => b.1 ≤ a.1).take y.beam).map (·.2)
  return ((found.mergeSort fun a b => b.1 ≤ a.1).take 6).map fun (n,l) => (n,l.reverse)

/-- Deal the hidden cards by chance. `pool` is the whole deck of the other player, as experience or a list of popular decks tells it. Cards that both players see are not dealt again. -/
def imagine (r : Rules) (d : CardDuel) (s : Bool) (pool : List Nat) (dice : Dice) : CardDuel :=
  let q := d.seat !s
  let left := (q.grave ++ q.field.map (·.card)).foldl (·.erase ·) pool
  let (hand,left,dice) := deal q.hand.length left dice
  let (covers,_,dice) := deal q.covers.length (left.filter fun c => (r.cards[c]?).any (·.kind == .trap)) dice
  let left := covers.foldl (·.erase ·) left
  -- Without enough traps in the pool, the other covers stay unknown.
  let covers := covers ++ List.replicate q.covers.length r.cards.size
  {d.edit (!s) fun p => {p with hand,deck := left,covers := (p.covers.zip covers).map fun (x,c) => {x with card := c}} with dream := none,dice,log := []}

/-- Follow a plan in a known world. The other player answers, and the plan stops when it is no longer legal. -/
def follow (r : Rules) (y z : Style) (d : CardDuel) (plan : List Move) : CardDuel := Id.run do
  let s := d.active
  let mut d := d
  let mut plan := plan
  for _ in [0:60] do
    if d.over then break
    if d.window.isSome || (d.choosing && d.turnOf != s) then d := d.step r (reply r (if d.turnOf = s then y else z) d)
    else match plan with
      | [] => break
      | m :: rest => if (d.legal r).contains m then d := d.step r m
                     plan := rest
  return d

/-- The next moves of the active player. With `guess`, the first plans are played against random hidden cards, and the plan with the best mean wins. -/
def think (r : Rules) (y : Style) (other : Entry) (d : CardDuel) (dice : Dice) : List Move × Dice :=
  let all := plans r y d
  if y.guess = 0 || all.length < 2 then ((all.head?).elim [] (·.2),dice) else
  let s := d.active
  let worlds := (List.range y.guess).map fun k => (d.imagine r s other.deck.cards (Dice.ofSeed ((dice.state.toNat + k) % 1000000007)))
  let rows := all.map fun (_,l) => ((worlds.map fun w => (follow r y other.style w l).score r y s).sum,l)
  ((rows.foldl (fun best x => if best.1 < x.1 then x else best) (rows.headD (0,[]))).2,(dice.roll 2).2)

/-- Play a whole duel and keep all moves in their order. Give the moves to `step`, after the same `start`, to see each state again. The first entry begins. -/
def playMoves (r : Rules) (x y : Entry) (dice : Dice) : CardDuel × List Move := Id.run do
  let mut d := start r x.deck y.deck (x.style.keeps r) (y.style.keeps r) dice
  let mut done : List Move := []
  let mut mind := Dice.ofSeed (dice.state.toNat % 1000000007 + 77)
  let mut plan : List Move := []
  let mut fresh := true
  let mut made := 0
  for _ in [0:r.turns*(r.moves+4)*4] do
    if d.over then break
    let s := d.turnOf
    let me := if s then y else x
    let mut move : Move := .pass
    if d.window.isSome || s != d.active then move := reply r me.style d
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
          let (l,mind') := think r me.style (if s then x else y) d mind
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
    let news := d.news
    d := d.step r move
    done := move :: done
    -- New cards and answers change the plan.
    if d.news != news then fresh := true
  return (d,done.reverse)

/-- Play a whole duel. The first entry begins. -/
def play (r : Rules) (x y : Entry) (dice : Dice) : CardDuel := (playMoves r x y dice).1

end Gamelib.CardDuel
