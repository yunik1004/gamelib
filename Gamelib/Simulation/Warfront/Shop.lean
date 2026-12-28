import Gamelib.Simulation.Warfront.Battle
import Gamelib.Verification.Balance.Field
import Gamelib.Verification.Balance.Sample

/-! Rounds of armies from a shop: random offers from a shared stock, a bench, a board that grows with the level, equal pieces that join, traits, places, interest, streaks and health loss.
Any number of players buy at the same moment, and then the battle of `Warfront` decides each pair. No player acts in a fight. -/

namespace Gamelib.Warfront
open Lab (Dice)

/-- A piece in the shop. `kind` is its body in the battle, and the tags of that kind are its traits. `stock` is the number of copies for all players together. -/
structure Piece where
  kind : String
  tier : Nat := 0
  price : Nat
  stock : Nat
  deriving Repr, DecidableEq, Inhabited

/-- A trait counts different pieces on one board. The last step that the count reaches gives its boost, to the pieces with the tag or to `all` pieces of the board. -/
structure Trait where
  tag : String
  steps : List (Nat × Boost)
  all : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- The rules of a shop game.
* `odds` holds for each level the weights of the tiers, from level one on. A level lets the player place this many pieces. `learn` is the price of `gain` experience, `free` the experience of each round, and `needs` the experience for each next level.
* `merge` equal pieces become one with the next star. `stars` are the boosts of the stars after the first one, so its length limits them.
* A round pays `wage`, one coin for each `per` saved coins up to `interest`, `prize` for a win, and the entry of `streaks` for a row of equal results.
* The loser of a fight loses the entry of `blows` for this round, and `each` for each body that is left on the other side.
* `rows` and `columns` are the places of one half of the field, `step` centimeters apart. The front row is zero. -/
structure Shop where
  pieces : Array Piece
  traits : List Trait := []
  slots : Nat := 5
  reroll : Nat := 2
  odds : Array (List Nat)
  learn : Nat := 4
  gain : Nat := 4
  free : Nat := 2
  needs : List Nat
  merge : Nat := 3
  stars : Array Boost
  bench : Nat := 8
  start : Nat := 5
  wage : Nat := 5
  per : Nat := 10
  interest : Nat := 5
  prize : Nat := 1
  streaks : List Nat := [0,0,1,1,2,3]
  health : Nat := 60
  blows : List Nat := [2,3,5,8,12]
  each : Nat := 1
  columns : Nat := 7
  rows : Nat := 3
  step : Nat := 110
  gap : Nat := 250
  fight : Nat := 600
  rounds : Nat := 40
  deriving Repr, DecidableEq, Inhabited

namespace Shop

/-- An own piece with its stars. `cell` is its place on the board, and a piece without one sits on the bench. -/
structure Own where
  piece : Nat
  star : Nat := 0
  cell : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- One player in the game. `streak` is positive after wins and negative after losses. `out` is the round in which the health was gone. -/
structure Seat where
  health : Nat
  gold : Nat
  level : Nat := 1
  exp : Nat := 0
  streak : Int := 0
  offers : Array (Option Nat) := #[]
  own : Array Own := #[]
  out : Option Nat := none
  rolls : Nat := 0
  won : Nat := 0
  fought : Nat := 0
  deriving Repr, DecidableEq, Inhabited

structure State where
  round : Nat := 0
  seats : Array Seat
  stock : Array Nat
  dice : Dice
  deriving Repr, Inhabited, DecidableEq

/-- What a player does in the shop. Numbers are positions of offers and of own pieces. An act that is not possible changes nothing. -/
inductive Move where
  | buy (offer : Nat) | sell (own : Nat) | roll | learn | place (own cell : Nat) | bench (own : Nat)
  deriving Repr, DecidableEq, Inhabited

variable (s : Shop)

def piece (i : Nat) : Piece := s.pieces.getD i default
/-- The copies that are in a piece with stars. -/
def copies (o : Own) : Nat := s.merge^o.star
/-- The money for a sold piece: the price of all its copies. -/
def refund (o : Own) : Nat := (s.piece o.piece).price*s.copies o
def Seat.board (p : Seat) : Array Own := p.own.filter (·.cell.isSome)

/-- The boosts of the traits on a board, for each tag with its count. -/
def traitsOf (r : Rules) (board : Array Own) : List (Trait × Nat × Boost) :=
  let kinds := (board.map (·.piece)).toList.eraseDups.map fun i => r.kinds.getD (r.kind (s.piece i).kind) default
  s.traits.filterMap fun t =>
    let n := kinds.countP (·.tags.contains t.tag)
    ((t.steps.filter (·.1 ≤ n)).getLast?).map fun (_,b) => (t,n,b)
/-- The boost of one piece on this board. -/
def boost (r : Rules) (traits : List (Trait × Nat × Boost)) (o : Own) : Boost :=
  let tags := (r.kinds.getD (r.kind (s.piece o.piece).kind) default).tags
  let star := if o.star = 0 then {} else s.stars.getD (o.star-1) {}
  traits.foldl (fun b (t,_,x) => if t.all || tags.contains t.tag then b.also x else b) star

/-- Join equal pieces as long as there are enough of them. The new piece keeps the first place on the board. -/
def join (own : Array Own) : Array Own := Id.run do
  let mut own := own
  for _ in [0:own.size] do
    let some o := own.find? fun o => o.star < s.stars.size && s.merge ≤ own.countP (fun x => x.piece = o.piece && x.star = o.star) | return own
    -- Pieces on the board go in first, so that the place stays.
    let same := own.filter fun x => x.piece = o.piece && x.star = o.star
    let same := same.filter (·.cell.isSome) ++ same.filter (·.cell.isNone)
    let mut left := s.merge
    let mut out := #[]
    let mut keep := (same[0]?).bind (·.cell)
    let mut benched := s.merge-(same.filter (·.cell.isSome)).size
    for x in own do
      if x.piece = o.piece && x.star = o.star && 0 < left && (x.cell.isSome || 0 < benched) then
        if x.cell.isNone then benched := benched-1
        left := left-1
      else out := out.push x
    own := out.push {piece := o.piece,star := o.star+1,cell := keep}
  return own

/-- New offers from the stock. Offers that nobody bought go back first. -/
def deal (g : State) (seat : Nat) : State := Id.run do
  let some p := g.seats[seat]? | return g
  let mut stock := p.offers.foldl (fun st o => o.elim st fun i => st.modify i (·+1)) g.stock
  let mut dice := g.dice
  let weights := s.odds.getD (min p.level s.odds.size-1) []
  let mut offers := #[]
  for _ in [0:s.slots] do
    let (k,d) := dice.roll weights.sum
    dice := d
    let tier := (weights.foldl (fun ((i,left,got) : Nat × Nat × Option Nat) w => if got.isNone && left < w then (i+1,left,some i) else (i+1,left-w,got)) (0,k,none)).2.2.getD 0
    let l := (List.range s.pieces.size).filter fun i => (s.piece i).tier = tier
    let (k,d) := dice.roll (l.map fun i => stock.getD i 0).sum
    dice := d
    let pick := (l.foldl (fun ((left,got) : Nat × Option Nat) i => let n := stock.getD i 0; if got.isNone && left < n then (left,some i) else (left-n,got)) (k,none)).2
    if let some i := pick then stock := stock.modify i (·-1)
    offers := offers.push pick
  return {g with stock,dice,seats := g.seats.setIfInBounds seat {p with offers}}

def begin_ (players : Nat) (dice : Dice) : State := {seats := .replicate players {health := s.health,gold := s.start},stock := s.pieces.map (·.stock),dice}

private def grow : Nat → Seat → Seat
  | 0,p => p
  | n+1,p => match s.needs[p.level-1]? with | some k => if k ≤ p.exp then grow n {p with level := p.level+1,exp := p.exp-k} else p | none => {p with exp := 0}

/-- Follow one act of a player. -/
def obey (g : State) (seat : Nat) (m : Move) : State :=
  match g.seats[seat]? with
  | none => g
  | some p =>
    let put (p : Seat) : State := {g with seats := g.seats.setIfInBounds seat p}
    match m with
    | .buy i => match (p.offers.getD i none) with
      | none => g
      | some k =>
        let price := (s.piece k).price
        -- A full bench takes a piece only if it joins others at once.
        let own := s.join (p.own.push {piece := k})
        if p.gold < price || s.bench < own.countP (·.cell.isNone) then g else put {p with gold := p.gold-price,own,offers := p.offers.setIfInBounds i none}
    | .sell i => match p.own[i]? with
      | none => g
      | some o => {put {p with gold := p.gold+s.refund o,own := p.own.eraseIdxIfInBounds i} with stock := g.stock.modify o.piece (·+s.copies o)}
    | .roll => if p.gold < s.reroll then g else s.deal (put {p with gold := p.gold-s.reroll,rolls := p.rolls+1}) seat
    | .learn => if p.gold < s.learn || s.needs.length < p.level then g else put (s.grow s.needs.length {p with gold := p.gold-s.learn,exp := p.exp+s.gain})
    | .place i cell => match p.own[i]? with
      | none => g
      | some o =>
        let there := p.own.findIdx? (·.cell = some cell)
        if s.rows*s.columns ≤ cell || (o.cell.isNone && there.isNone && p.level ≤ p.board.size) then g else
        -- A piece at this place changes places with the new one.
        let own := match there with | some j => p.own.modify j ({· with cell := o.cell}) | none => p.own
        put {p with own := own.modify i ({· with cell := some cell})}
    | .bench i => if p.own.countP (·.cell.isNone) < s.bench then put {p with own := p.own.modify i ({· with cell := none})} else g

/-- The place of a cell for the first side, whose front looks to the right. -/
def spot (g : Ground) (cell : Nat) : Spot :=
  let (c,r) := (cell%(max 1 s.columns),cell/(max 1 s.columns))
  ((g.wide/2 : Nat)-(s.gap/2+r*s.step : Nat),(g.deep/2 : Nat)+(2*(c : Int)-(s.columns-1 : Nat))*s.step/2)

/-- The battle of two boards. The answer holds the numbers of bodies that are left. -/
def battle (war : War) (a b : Array Own) (dice : Dice) : Nat × Nat × World := Id.run do
  let mut w := war.empty 2 dice
  for (side,l) in [(0,a),(1,b)] do
    let traits := s.traitsOf war.rules l
    for o in l do
      let p := s.spot war.ground (o.cell.getD 0)
      let foe : Spot := (if side = 0 then war.ground.wide else 0,war.ground.deep/2)
      w := (war.add w (war.rules.kind (s.piece o.piece).kind) side (if side = 0 then p else war.ground.turned p) (.push foe) (s.boost war.rules traits o)).1
  let left (w : World) (i : Nat) := w.bodies.countP (·.side = i)
  for _ in [0:s.fight] do
    if left w 0 = 0 || left w 1 = 0 then break
    w := war.tick w
  return (left w 0,left w 1,w)

/-- Pairs of the players who are still in the game, by chance. With an odd number, the last one meets a copy of the board of another player, and the flag tells that this player loses no health. -/
def pairs (live : Array Nat) (dice : Dice) : List (Nat × Nat × Bool) × Dice :=
  let (l,dice) := dice.shuffle live
  let two := (List.range (l.size/2)).map fun i => (l.getD (2*i) 0,l.getD (2*i+1) 0,false)
  (if l.size%2 = 1 && 1 < l.size then two ++ [(l.getD (l.size-1) 0,l.getD 0 0,true)] else two,dice)

/-- One player meets the shop: the number of the seat, the state and the dice for the own thoughts. The answer lists acts, which the game follows in their order. -/
structure Buyer where
  name : String
  choose : Shop → Rules → Nat → State → Dice → List Move
instance : Inhabited Buyer := ⟨{name := "",choose := fun _ _ _ _ _ => []}⟩

/-- One round: wages and offers, all shops, all fights. Each player thinks up to `thinks` times, because a new roll shows new offers. -/
def play1 (war : War) (players : Array Buyer) (g : State) (thinks : Nat := 6) : State := Id.run do
  let round := g.round+1
  let mut g := {g with round}
  let live := (Array.range g.seats.size).filter fun i => (g.seats[i]?).any (·.out.isNone)
  for i in live do
    let some p := g.seats[i]? | continue
    let pay := if round = 1 then 0 else s.wage+min s.interest (p.gold/max 1 s.per)+s.streaks.getD (min p.streak.natAbs (s.streaks.length-1)) 0
    g := s.deal {g with seats := g.seats.setIfInBounds i (s.grow s.needs.length {p with gold := p.gold+pay,exp := if round = 1 then p.exp else p.exp+s.free})} i
  for i in live do
    for k in [0:thinks] do
      let thought : Dice := ⟨Lab.scramble (g.dice.state+(1000*i+k+1).toUInt64)⟩
      let l := (players.getD i default).choose s war.rules i g thought
      if l.isEmpty then break
      g := l.foldl (fun g m => s.obey g i m) g
  let (rows,dice) := pairs live g.dice
  g := {g with dice}
  for (a,b,copy) in rows do
    let (some p,some q) := (g.seats[a]?,g.seats[b]?) | continue
    let (d,dice) := g.dice.roll (2^53)
    g := {g with dice}
    let (x,y,_) := s.battle war p.board q.board (.ofSeed d)
    let blow (n : Nat) := s.blows.getD (min (round-1) (s.blows.length-1)) 0+s.each*n
    let after (p : Seat) (mine other : Nat) : Seat :=
      let won := other = 0 && 0 < mine
      let p := {p with fought := p.fought+1,streak := if won then max 1 (p.streak+1) else min (-1) (p.streak-1)}
      if won then {p with gold := p.gold+s.prize,won := p.won+1}
      else let health := p.health-blow other; {p with health,out := if health = 0 then some round else none}
    g := {g with seats := g.seats.setIfInBounds a (after p x y)}
    if !copy then g := {g with seats := g.seats.setIfInBounds b (after q y x)}
  -- The pieces of a player who is out go back to the stock.
  for i in live do
    let some p := g.seats[i]? | continue
    if p.out.isSome then
      let back := p.own.foldl (fun st o => st.modify o.piece (·+s.copies o)) (p.offers.foldl (fun st o => o.elim st fun k => st.modify k (·+1)) g.stock)
      g := {g with stock := back,seats := g.seats.setIfInBounds i {p with offers := #[]}}
  return g

/-- Play until at most one player is left or for `rounds` rounds. -/
def play (war : War) (players : Array Buyer) (seed : Dice) : State := Id.run do
  let mut g := s.begin_ players.size seed
  for _ in [0:s.rounds] do
    if (g.seats.countP (·.out.isNone)) ≤ 1 then return g
    g := s.play1 war players g
  return g

/-- The number of players who did better. A player who stays longer does better, and then the health counts. -/
def places (g : State) : Array Nat :=
  let rank (p : Seat) : Nat := (p.out.getD (s.rounds+1))*100000+p.health
  g.seats.map fun p => g.seats.countP fun q => rank p < rank q
/-- One round of everybody for `Lab.outlast` and `Lab.uneven`, with the names of the players. -/
def table (players : Array Buyer) (g : State) : Lab.Table String := players.toList.zipIdx.map fun (p,i) => (p.name,(s.places g).getD i 0)
/-- The place and the presence of a piece on the last board of each player: how often it was there, and the sum of the places. -/
def record (g : State) (piece : Nat) : Nat × Nat := (g.seats.zip (s.places g)).foldl (fun (n,sum) (p,k) => if p.board.any (·.piece = piece) then (n+1,sum+k) else (n,sum)) (0,0)

/-- All copies of a piece: the stock, the offers and the pieces of the players who are still in the game. No act of a player changes this sum. The board of a player who is out stays in the state for the record and does not count. -/
def total (g : State) (piece : Nat) : Nat :=
  g.stock.getD piece 0+(g.seats.map fun p => p.offers.countP (· = some piece)+(((if p.out.isSome then #[] else p.own).filter (·.piece = piece)).map s.copies).sum).sum

/-! ## Players -/

/-- A computer player of a shop game.
* `save` is the money that it keeps for interest. Below the health `alarm` it spends everything.
* `loves` are traits that it wants, and each one adds to the rating of a piece. `pairs` is the worth of an own copy.
* `levels` is the round for each level from the second on. The player pays for experience to reach it.
* `noise` is the greatest random part of a rating. `order` tells if the player puts short attacks in the front. -/
structure Style where
  name : String
  save : Nat := 0
  alarm : Nat := 20
  loves : List String := []
  pairs : Nat := 40
  levels : List Nat := []
  noise : Nat := 0
  order : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- The strength of a piece as one number: the root of its health and its damage in 100 ticks. -/
def _root_.Gamelib.Warfront.Piece.strength (r : Rules) (p : Piece) (b : Boost := {}) : Nat :=
  let k := r.kinds.getD (r.kind p.kind) default
  let hit := (k.attacks.map fun a => a.damage*a.count*(if 0 < a.splash then 2 else 1)*100*b.pace/100/max 1 a.every).foldl max 0
  let cast := (k.powers.toList.map fun q => (q.acts.map fun | .hurt d _ (.foes _) | .hurt d _ (.burst _) => 2*d | .hurt d _ _ => d | .heal n _ => n | _ => 60).sum).sum
  ((hit*b.deals/100+cast/2)*(k.health*b.health/100+40*(k.plate+b.plate))).sqrt

/-- The best board of a player: pieces one after the other, each time the one that adds the most strength with its traits. -/
def best (r : Rules) (own : Array Own) (size : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  let value (l : Array Nat) : Nat :=
    let board := l.map fun i => own.getD i default
    let t := s.traitsOf r board
    (board.map fun o => (s.piece o.piece).strength r (s.boost r t o)).sum
  for _ in [0:size] do
    let l := (List.range own.size).filter (!out.contains ·)
    match l.foldl (fun (b : Option (Nat × Nat)) i => let v := value (out.push i); if b.all (·.2 < v) then some (i,v) else b) none with
    | some (i,_) => out := out.push i
    | none => return out
  return out

/-- The acts of a style: buy good offers, learn, roll, and then set the best board. -/
def Style.buyer (st : Style) : Buyer := {name := st.name,choose := fun s r seat g dice => Id.run do
  let some p := g.seats[seat]? | return []
  let mut dice := dice
  let floor := if p.health ≤ st.alarm then 0 else st.save
  let kindOf (i : Nat) := r.kinds.getD (r.kind (s.piece i).kind) default
  let owned := (p.own.map (·.piece)).toList
  let mut out : Array Move := #[]
  let mut gold := p.gold
  let full := p.own.countP (·.cell.isNone)
  let mut space := s.bench-full
  let needs := p.own.size < p.level+2
  -- Offers with their ratings.
  let mut rated : List (Nat × Int) := []
  for i in [0:p.offers.size] do
    if let some k := p.offers.getD i none then
      let (n,d) := dice.roll (max 1 st.noise)
      dice := d
      let tags := (kindOf k).tags
      let mates := owned.eraseDups.countP fun o => o != k && (kindOf o).tags.any tags.contains
      let v : Int := ((s.piece k).strength r : Int)/10+st.pairs*owned.count k+15*mates+(if tags.any st.loves.contains then 60 else 0)+n
      rated := (i,v) :: rated
  let mean : Int := ((s.pieces.toList.map fun q => (q.strength r : Int)/10).sum)/(max 1 s.pieces.size : Nat)
  for (i,v) in rated.mergeSort fun a b => b.2 ≤ a.2 do
    if let some k := p.offers.getD i none then
      let price := (s.piece k).price
      let pair := owned.contains k
      if price ≤ gold && 0 < space && (needs || pair || mean+40 ≤ v && (floor+price ≤ gold)) && (needs || floor+price ≤ gold || pair) then
        out := out.push (.buy i)
        gold := gold-price
        space := space-1
  if !out.isEmpty then return out.toList
  -- Sell what the bench cannot use: the weakest single piece of a full bench.
  if space = 0 then
    let l := p.own.toList.zipIdx.filter fun (o,_) => o.cell.isNone && o.star = 0 && owned.count o.piece = 1
    if let some (_,i) := l.foldl (fun (b : Option (Nat × Nat)) (o,i) => let v := (s.piece o.piece).strength r; if b.all (v < ·.1) then some (v,i) else b) none then return [.sell i]
  let wanted := 1+st.levels.countP (· ≤ g.round)
  if p.level < wanted && s.learn+floor/2 ≤ gold && p.level ≤ s.needs.length then return [.learn]
  if s.reroll+floor+3 ≤ gold && 3 ≤ g.round then return [.roll]
  -- The board.
  let l := s.best r p.own p.level
  let now := (List.range p.own.size).filter fun i => (p.own[i]?).any (·.cell.isSome)
  if now.length = l.size && l.all now.contains then return []
  let front (i : Nat) := ((kindOf (p.own.getD i default).piece).attacks.map (·.range)).foldl max 0
  let sorted := if st.order then l.toList.mergeSort fun a b => front a ≤ front b else l.toList
  let cells (n : Nat) (row : Nat) := (List.range n).map fun i => row*s.columns+(s.columns/2+(if i%2 = 0 then i/2 else s.columns-(i+1)/2))%s.columns
  let near := sorted.countP fun i => front i ≤ 150
  let places := if st.order then cells (min near s.columns) 0 ++ cells (near-s.columns) 1 ++ cells (sorted.length-near) (s.rows-1) else (List.range sorted.length).map fun i => i*(s.rows*s.columns)/(max 1 sorted.length)
  let clear := now.filter fun i => !l.contains i
  -- Take pieces off the board first. If the bench is full, a new piece takes the place of an old one.
  return clear.map .bench ++ (sorted.zip places).map fun (i,c) => .place i c}

/-! ## Mistakes in the data -/

inductive Issue where
  | battle (issue : Warfront.Issue)
  | unknown (at_ word : String)
  | twice (piece : String)
  /-- No level offers the tier of this piece, or nothing of it is in the stock. -/
  | hidden (piece : String)
  /-- No player can put enough different pieces of the trait on a board. -/
  | trait (tag : String) (step : Nat)
  /-- A piece without a trait of the list. -/
  | plain (piece : String)
  /-- The highest level needs more places than the board has. -/
  | board
  /-- A fight can end without a loss of health, so a game can stay open: no blow, or no health. -/
  | endless
  /-- The offers of a level are empty. -/
  | odds (level : Nat)
  /-- No player can get `merge` to the power of the stars from the stock. -/
  | stars (piece : String)
  deriving Repr, DecidableEq

def issues (r : Rules) : List Issue :=
  let kinds := r.kinds.toList.map (·.name)
  let pieces := s.pieces.toList
  let names := pieces.map (·.kind)
  let tags (p : Piece) := (r.kinds.getD (r.kind p.kind) default).tags
  let top := s.needs.length+1
  r.issues.map .battle ++ (names.filter (!kinds.contains ·)).map (.unknown "pieces") ++ (names.filter fun n => 1 < names.count n).eraseDups.map .twice ++
  (pieces.filter fun p => p.stock = 0 || !(s.odds.any fun l => 0 < l.getD p.tier 0)).map (.hidden ·.kind) ++
  (s.traits.flatMap fun t => (t.steps.filter fun (n,_) => top < n || pieces.countP (fun p => (tags p).contains t.tag) < n).map fun (n,_) => .trait t.tag n) ++
  (if s.traits.isEmpty then [] else (pieces.filter fun p => !(tags p).any fun x => s.traits.any (·.tag == x)).map (.plain ·.kind)) ++
  (if s.rows*s.columns < top then [.board] else []) ++ (if s.health = 0 || s.blows.isEmpty || (s.each = 0 && s.blows.all (· = 0)) then [.endless] else []) ++
  (s.odds.toList.zipIdx.filter fun (l,_) => l.sum = 0 || l.zipIdx.any fun (w,t) => 0 < w && !pieces.any (·.tier = t)).map (.odds <| ·.2+1) ++
  (if s.odds.isEmpty then [.odds 1] else []) ++ (pieces.filter fun p => p.stock < s.merge^s.stars.size).map (.stars ·.kind)

end Shop
end Gamelib.Warfront
