import Gamelib.Core.Deck.Reveal
import Gamelib.Verification.Balance.Players

/-! Two decks fight, and damage comes from the top of the deck of the player who takes it. A climax card among the revealed cards cancels the whole attack. Damage that counts lies in the clock.
Seven cards there give a level, and the fourth level loses. The deck is also the source of the hand, so the climax cards that are left decide how safe a player is.
All cards are data of the design. The computer players receive a `View` without hidden cards. -/

namespace Gamelib.ClockDuel

/-! ## Data -/

inductive Kind where
  | unit | event | climax
  deriving Repr, DecidableEq, Inhabited

/-- What the card gives when an attack turns it up on the way to the stock. `soul` adds one to the damage of this attack, and `drag` takes one away. `salvage` takes a unit from the used cards. -/
inductive Trigger where
  | soul | drag | draw | salvage | stock
  deriving Repr, DecidableEq, Inhabited

/-- One step of a text. Power and soul count to the end of the turn. -/
inductive Act where
  | draw (n : Nat)
  /-- Take the best units from the used cards to the hand. -/
  | salvage (n : Nat)
  /-- Show the top cards, take the best one and put the others to the used cards. -/
  | search (n : Nat)
  /-- Move the newest cards of the clock to the used cards. -/
  | heal (n : Nat)
  /-- Damage for the other side that can be cancelled. -/
  | burn (n : Nat)
  | stock (n : Nat)
  | power (n : Nat)
  | soul (n : Nat)
  /-- Put the used climax cards and as many other used cards back into the deck and shuffle it. -/
  | recycle (others : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- `enter` happens when the card is played and `strike` when the unit attacks. `combo` happens at an attack of the unit while the climax card with this name lies on the table.
For a climax card `power` and `soul` go to each unit of the front row. -/
structure Card where
  name : String
  kind : Kind := .unit
  color : Nat := 0
  level : Nat := 0
  cost : Nat := 0
  power : Nat := 0
  soul : Nat := 0
  trigger : List Trigger := []
  enter : List Act := []
  strike : List Act := []
  combo : Option (String × List Act) := none
  /-- Power for the front row while the unit stands in the back row. -/
  assist : Nat := 0
  deriving Repr, DecidableEq, Inhabited

structure Rules where
  cards : Array Card
  size : Nat := 50
  /-- The most climax cards and the most copies of one card in a deck. -/
  climaxes : Nat := 8
  copies : Nat := 4
  hand : Nat := 5
  keep : Nat := 7
  /-- Cards in the clock for one level, and the level that loses. -/
  clock : Nat := 7
  last : Nat := 4
  /-- Cards that a player draws after putting one hand card into the clock. -/
  swap : Nat := 2
  /-- Damage without a check for a new deck. -/
  penalty : Nat := 1
  front : Nat := 3
  back : Nat := 2
  /-- Attacks of the first player in the first turn. -/
  opening : Nat := 1
  /-- An attacker can attack steadily: the attack has half its points, rounded down, and no climax card stops it. The choice comes after the turned-up card. -/
  steady : Bool := false
  /-- A battle stops after this many turns of both sides together. -/
  turns : Nat := 60
  deriving Repr, DecidableEq, Inhabited

def Rules.card (r : Rules) (c : Nat) : Card := r.cards.getD c default
def Rules.isClimax (r : Rules) (c : Nat) : Bool := (r.card c).kind = .climax

/-- A deck as numbers of cards with the number of copies. -/
abbrev Deck := List (Nat × Nat)
def Deck.list (d : Deck) : List Nat := d.flatMap fun (c,n) => List.replicate n c

inductive Issue where
  | size (deck : String) (cards : Nat)
  | climaxes (deck : String) (cards : Nat)
  | copies (deck card : String) (n : Nat)
  | unknown (deck : String) (card : Nat)
  /-- A combo names a climax card that the deck does not have. -/
  | lonely (deck card : String)
  | badCard (name : String)
  deriving Repr, DecidableEq

/-- Broken cards and decks. -/
def Rules.issues (r : Rules) (decks : List (String × Deck)) : List Issue :=
  ((r.cards.toList.filter fun c => c.name == "" || r.last ≤ c.level || (c.kind = .unit && (c.power = 0 || c.soul = 0)) || (c.kind = .climax && c.combo.isSome)).map fun c => .badCard c.name) ++
  decks.flatMap fun (name,d) =>
    let l := Deck.list d
    let climax := l.countP r.isClimax
    (if l.length = r.size then [] else [.size name l.length]) ++ (if climax ≤ r.climaxes then [] else [.climaxes name climax]) ++
    (l.eraseDups.filterMap fun c => if r.cards.size ≤ c then some (.unknown name c) else if r.copies < l.count c then some (.copies name (r.card c).name (l.count c)) else none) ++
    (l.eraseDups.filterMap fun c => (r.card c).combo.bind fun (k,_) => if l.any fun x => (r.card x).name == k then none else some (.lonely name (r.card c).name))

/-- The deck for `Reveal`: cards that count as damage and climax cards. -/
def Rules.pile (r : Rules) (l : List Nat) : Reveal.Pile := let c := l.countP r.isClimax; ⟨l.length-c,c⟩

/-! ## State -/

structure Body where
  card : Nat
  /-- Power and soul to the end of the turn. -/
  power : Nat := 0
  soul : Nat := 0
  down : Bool := false
  deriving Repr, DecidableEq, Inhabited

structure Side where
  /-- The top card is the last one. -/
  deck : Array Nat
  hand : Array Nat := #[]
  stock : List Nat := []
  used : Array Nat := #[]
  /-- The newest card is the last one. -/
  clock : Array Nat := #[]
  levels : List Nat := []
  front : Array (Option Body)
  back : Array (Option Nat)
  climax : Option Nat := none
  /-- New decks so far. -/
  renewed : Nat := 0
  /-- The share of climax cards in each new deck, as a number of climax cards and of all cards. -/
  shares : List (Nat × Nat) := []
  /-- What everybody knows about the deck: the climax cards and all cards of the last new deck without those that lay open since then. The cards that the player has drawn still count. -/
  dealt : Nat × Nat := (0,0)
  /-- The side has no card in the deck and none among the used cards. -/
  empty : Bool := false
  deriving Repr, DecidableEq, Inhabited

def Side.level (s : Side) : Nat := s.levels.length
/-- All damage of the battle. -/
def Side.damage (r : Rules) (s : Side) : Nat := r.clock*s.level + s.clock.size
def Side.dead (r : Rules) (s : Side) : Bool := r.last ≤ s.level || s.empty

/-- What everybody can see of a side. `deck`, `hand` and `stock` are numbers of cards. -/
structure Open where
  deck : Nat
  hand : Nat
  stock : Nat
  used : Array Nat
  clock : Array Nat
  levels : List Nat
  front : Array (Option Body)
  back : Array (Option Nat)
  /-- The climax cards and all cards of the last new deck without those that lay open since then. -/
  dealt : Nat × Nat
  deriving Repr, DecidableEq, Inhabited

/-- What a player knows: the own open cards and the hand, and the open cards of the other side. The two decks, the stock cards and the other hand are not here. -/
structure View where
  hand : Array Nat
  mine : Open
  theirs : Open
  deriving Repr, DecidableEq, Inhabited

def Side.shown (s : Side) : Open :=
  ⟨s.deck.size,s.hand.size,s.stock.length,s.used,s.clock,s.levels,s.front,s.back,s.dealt⟩

def view (a b : Side) : View := ⟨a.hand,a.shown,b.shown⟩

/-- Other decks of the same size, another hand of the other side and other cards in its stock give the same view. So no choice of a player can depend on them. -/
theorem view_hidden (a b : Side) (mine theirs hand : Array Nat) (stock : List Nat) (h1 : mine.size = a.deck.size) (h2 : theirs.size = b.deck.size)
    (h3 : hand.size = b.hand.size) (h4 : stock.length = b.stock.length) :
    view {a with deck := mine} {b with deck := theirs,hand,stock} = view a b := by simp [view,Side.shown,h1,h2,h3,h4]

/-- What a player believes about the chance of a cancel. `blind` ignores it and wants the greatest number. `usual` takes the share of climax cards in the whole deck. `seen` counts the open cards since the last new deck. -/
inductive Odds where
  | blind | usual | seen
  deriving Repr, DecidableEq, Inhabited

/-- * `slip` is the chance of a choice by chance, in percent.
* `odds` is the knowledge for the choice of an attack.
* `steady` fixes the choice of a steady attack: never or always. With `none` the player compares both attacks.
* `patient` is the least number of attackers for a climax card.
* `swap` lets the player put cards into the clock to draw. -/
structure Pilot where
  slip : Nat := 0
  odds : Odds := .seen
  steady : Option Bool := none
  patient : Nat := 2
  swap : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- Why a hand has no unit for an empty place in the front row. -/
inductive Block where
  | level | color | stock | none
  deriving Repr, DecidableEq, Inhabited

/-- One attack. `soul` is the number of points, `pile` holds the cards of the deck and the used cards of the other side before the attack, and `done` is the damage that counted. -/
structure Blow where
  first : Bool
  turn : Nat
  level : Nat
  soul : Nat
  state : Reveal.State
  done : Nat
  /-- A steady attack. No climax card stops it. -/
  sure : Bool := false
  deriving Repr, DecidableEq, Inhabited

structure Record where
  won : Option Bool
  turns : Nat
  course : Lab.Course
  blows : List Blow
  /-- The side, its level and the reason, for each turn in which the hand has units but none of them can enter an empty place in the front row. -/
  blocks : List (Bool × Nat × Block)
  /-- Each use of a combo: the side and the name of the unit. -/
  combos : List (Bool × String)
  /-- Each card that a player has played, with the side. -/
  played : List (Bool × Nat)
  /-- Steady attacks and all attacks for which the rules allow a choice, of both sides. -/
  steady : (Nat × Nat) × (Nat × Nat)
  /-- The turn at which each side has reached each level. -/
  rises : List (Bool × Nat × Nat)
  renewed : Nat × Nat
  shares : List (Nat × Nat)
  damage : Nat × Nat
  /-- The first hands before the exchange of cards. -/
  hands : List Nat × List Nat
  deriving Repr, Inhabited

/-! ## Choices -/

section Choices
variable (r : Rules) (p : Pilot)

/-- A rough worth of a card in the hand at a level. -/
def worth (level : Nat) (c : Nat) : Int :=
  let x := r.card c
  let sum (l : List Act) : Nat := (l.map fun
    | .draw n => 12*n | .salvage n => 12*n | .search _ => 12 | .heal n => 14*n | .burn n => 8*n | .stock n => 5*n | .power n => n/200 | .soul n => 8*n | .recycle _ => 15).sum
  -- A combo needs its climax card at the right time, so it counts for less.
  let acts := sum (x.enter ++ x.strike) + sum ((x.combo.map (·.2)).getD [])/3
  let base : Int := match x.kind with
    | .climax => 25
    | .event => 20 + acts
    | .unit => (x.power/200 : Nat) + 5*x.soul + acts + x.assist/50
  if level + 1 < x.level then base - 40 else if level < x.level then base - 10 else base - 6*(level - x.level)

def colorOk (clock : Array Nat) (levels : List Nat) (c : Nat) : Bool :=
  let x := r.card c
  (x.level = 0 && x.kind != .climax) || clock.any (fun y => (r.card y).color = x.color) || levels.any (fun y => (r.card y).color = x.color)

/-- The reason why a card cannot be played now. -/
def blocked (o : Open) (c : Nat) : Block :=
  let x := r.card c
  if o.levels.length < x.level then .level else if !colorOk r o.clock o.levels c then .color else if o.stock < x.cost then .stock else .none

private def least (l : List Nat) (f : Nat → Int) : Option Nat := (l.foldl (init := (none : Option (Nat × Int))) fun best i => let v := f i; if best.all (v < ·.2) then some (i,v) else best).map (·.1)

/-- The card for the clock. A player at the edge of defeat keeps the cards. -/
def chooseClock (v : View) : Option Nat :=
  let o := v.mine
  if !p.swap || v.hand.size = 0 || (o.levels.length + 1 = r.last && r.clock ≤ o.clock.size + 2) then none else
  (least (List.range v.hand.size) fun i =>
    -- A new color in the clock opens cards of the hand.
    let c := v.hand[i]!
    let opens := v.hand.countP fun x => !colorOk r o.clock o.levels x && (r.card x).color = (r.card c).color
    worth r o.levels.length c - (if colorOk r o.clock o.levels c then 0 else 6*(opens : Int))).bind fun i =>
      if v.hand.size ≤ 6 || worth r o.levels.length v.hand[i]! < 10 then some i else none

inductive Play where
  | front (hand slot : Nat)
  | back (hand slot : Nat)
  | event (hand : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- All plays that the rules allow now. A unit can replace a weaker one. -/
def plays (v : View) : List Play :=
  let o := v.mine
  (List.range v.hand.size).flatMap fun i =>
    let c := v.hand[i]!
    if blocked r o c != .none then [] else
    match (r.card c).kind with
    | .climax => []
    | .event => [.event i]
    | .unit => ((List.range o.front.size).filterMap fun k => match o.front.getD k none with
        | none => some (.front i k)
        | some b => if (r.card b.card).power + 1500 ≤ (r.card c).power then some (.front i k) else none) ++
      if (r.card c).assist = 0 then [] else (List.range o.back.size).filterMap fun k => if (o.back.getD k none).isNone then some (.back i k) else none

/-- The rough worth of a play. A play below zero is worse than no play. -/
def playValue (v : View) (x : Play) : Int :=
  let o := v.mine
  match x with
    | .event i => let c := r.card v.hand[i]!; if c.enter.any fun | .heal _ => o.clock.isEmpty | .recycle _ => o.used.countP r.isClimax < 3 | _ => false then -1 else worth r o.levels.length v.hand[i]!
    | .back i _ => if (o.front.any (·.isSome)) then 30 + worth r o.levels.length v.hand[i]! else 1
    | .front i k =>
      let c := r.card v.hand[i]!
      -- An empty place needs a unit first. A unit that is stronger than the one on the other side stays longer.
      let foe := ((v.theirs.front.getD k none).map fun b => (r.card b.card).power).getD 0
      if (r.card v.hand[i]!).assist != 0 && (o.back.any (·.isNone)) then 0 else
      (if (o.front.getD k none).isNone then 40 else 0) + worth r o.levels.length v.hand[i]! + (if foe < c.power then 6 else 0) + (if (v.theirs.front.getD k none).isNone then 3 else 0)

def choosePlay (v : View) : Option Play := Lab.best? (plays r v).toArray (playValue r v) (some 0)

/-- A climax card needs enough attackers. A card with a combo on the table goes first. -/
def chooseClimax (v : View) : Option Nat :=
  let o := v.mine
  let bodies := o.front.toList.filterMap id
  let l := (List.range v.hand.size).filter fun i => r.isClimax v.hand[i]! && colorOk r o.clock o.levels v.hand[i]!
  let score (i : Nat) : Nat := bodies.countP fun b => (r.card b.card).combo.any (·.1 == (r.card v.hand[i]!).name)
  if p.patient ≤ bodies.length then least l fun i => -(score i : Int) else none

/-- The guess of a player. The cards that the other side has drawn from its deck were an even sample, so the open cards alone change the chance. A player with `usual` odds believes in a full deck. The answer is the chance that `n` points count, in thousandths. -/
def guess (total : Nat) (o : Open) (n : Nat) : Nat :=
  let (left,all) := if p.odds = .seen then o.dealt else (total,r.size)
  (List.range n).foldl (init := 1000) fun x k => if all ≤ k then x else x*(all - left - k)/(all - k)

/-- Attack from the side? Then the soul is lower by the level of the unit in front, and no battle follows. -/
def chooseSide (total : Nat) (v : View) (soul mine theirs level : Nat) : Bool :=
  let n := soul - level
  if n = 0 then false else
  if p.odds != .blind then
    -- One card on the table is worth about half a point of damage.
    let value (n : Nat) := n*guess r p total v.theirs n
    let front := value soul + (if mine ≤ theirs then 0 else 500)
    front < value n + (if theirs < mine then 0 else 500)
  else mine < theirs && 2 ≤ n

/-- The points of a steady attack. -/
def half (soul : Nat) : Nat := soul/2

/-- Attack with half the points that nobody can stop? A blind player wants the greatest number. -/
def chooseSteady (total : Nat) (v : View) (soul : Nat) : Bool :=
  r.steady && 1 < soul && p.steady.getD (p.odds != .blind && soul*guess r p total v.theirs soul < 1000*half soul)
end Choices

/-! ## The battle -/

/-- Take the used cards as a new deck. -/
def Side.renew (r : Rules) (s : Side) (d : Lab.Dice) : Side × Lab.Dice :=
  if !s.deck.isEmpty then (s,d) else if s.used.isEmpty then ({s with empty := true},d) else
  let (deck,d) := d.shuffle s.used
  ({s with deck,used := #[],renewed := s.renewed+1,shares := (deck.countP r.isClimax,deck.size) :: s.shares,dealt := (deck.countP r.isClimax,deck.size)},d)

/-- A battle in progress. `sides` holds the first and the second player. -/
structure State where
  one : Side
  two : Side
  dice : Lab.Dice
  /-- Points without a check that each side still has to take for a new deck. -/
  owed : Nat × Nat := (0,0)
  deriving Repr, Inhabited

namespace State
variable (r : Rules)

def side (s : State) (first : Bool) : Side := if first then s.one else s.two
def edit (s : State) (first : Bool) (f : Side → Side) : State := if first then {s with one := f s.one} else {s with two := f s.two}

/-- Take the top card. A deck that is empty after it becomes a new deck at once. With `shown`, everybody sees the card. -/
def top (s : State) (first : Bool) (shown : Bool := false) : Option Nat × State :=
  let x := s.side first
  match x.deck.back? with
  | none => (none,s.edit first ({· with empty := true}))
  | some c =>
    let x := {x with deck := x.deck.pop,dealt := if shown then (x.dealt.1 - (r.isClimax c).toNat,x.dealt.2-1) else x.dealt}
    let (y,dice) := x.renew r s.dice
    let s := {s with dice}.edit first fun _ => y
    (some c,if x.renewed < y.renewed then {s with owed := if first then (s.owed.1+r.penalty,s.owed.2) else (s.owed.1,s.owed.2+r.penalty)} else s)

def draw (s : State) (first : Bool) : Nat → State
  | 0 => s
  | n+1 => match s.top r first with
    | (none,s) => s
    | (some c,s) => draw (s.edit first fun x => {x with hand := x.hand.push c}) first n

/-- Seven cards in the clock give a level. The player keeps the card with a new color, or else the least useful one, as the level card. -/
def rise (s : State) (first : Bool) : State := (List.range 2).foldl (init := s) fun s _ =>
  let x := s.side first
  if x.clock.size < r.clock then s else
  let l := x.clock.extract 0 r.clock
  let score (i : Nat) : Int := worth r (x.level+1) l[i]! + (if r.isClimax l[i]! then 60 else 0) - (if x.levels.any fun y => (r.card y).color = (r.card l[i]!).color then 0 else 40)
  let i := (least (List.range l.size) score).getD 0
  s.edit first fun x => {x with levels := l[i]! :: x.levels,used := x.used ++ l.eraseIdxIfInBounds i,clock := x.clock.extract r.clock x.clock.size}

/-- Take the points for new decks. They cannot be cancelled. -/
def pay (s : State) (first : Bool) : Nat → State
  | 0 => s
  | fuel+1 =>
    let n := if first then s.owed.1 else s.owed.2
    if n = 0 || (s.side first).dead r then s else
    let s := {s with owed := if first then (n-1,s.owed.2) else (s.owed.1,n-1)}
    match s.top r first true with
    | (none,s) => s
    | (some c,s) => pay ((s.edit first fun x => {x with clock := x.clock.push c}).rise r first) first fuel

/-- Reveal damage for a side. The answer holds the points that counted. With `sure`, no climax card stops the damage, and the climax cards count as points too. -/
def hurt (s : State) (first : Bool) (n : Nat) (sure : Bool := false) : Nat × State := Id.run do
  let mut s := s
  let mut open_ : Array Nat := #[]
  for _ in [0:n] do
    let (c,t) := s.top r first true
    s := t
    let some c := c | break
    open_ := open_.push c
    if !sure && r.isClimax c then
      return (0,(s.edit first fun x => {x with used := x.used ++ open_}).pay r first 8)
  s := (s.edit first fun x => {x with clock := x.clock ++ open_}).rise r first
  return (open_.size,s.pay r first 8)

/-- Take the best unit from the used cards. -/
def salvage (s : State) (first : Bool) : State :=
  let x := s.side first
  match least ((List.range x.used.size).filter fun i => (r.card x.used[i]!).kind = .unit) fun i => -(worth r x.level x.used[i]!) with
  | none => s
  | some i => s.edit first fun x => {x with hand := x.hand.push x.used[i]!,used := x.used.eraseIdxIfInBounds i}

/-- One step of a text of `first`. `slot` is the place of the unit in the front row. -/
def act (s : State) (first : Bool) (slot : Option Nat) : Act → State
  | .draw n => (s.draw r first n).pay r first 8
  | .salvage n => (List.range n).foldl (fun s _ => s.salvage r first) s
  | .search n => Id.run do
    let mut s := s
    let mut l := #[]
    for _ in [0:n] do
      let (c,t) := s.top r first true
      s := t
      if let some c := c then l := l.push c
    let i := (least (List.range l.size) fun i => -(worth r (s.side first).level l[i]!)).getD 0
    if h : i < l.size then s := s.edit first fun x => {x with hand := x.hand.push l[i],used := x.used ++ l.eraseIdx i}
    return s.pay r first 8
  | .heal n => s.edit first fun x => {x with clock := x.clock.extract 0 (x.clock.size-n),used := x.used ++ x.clock.extract (x.clock.size-n) x.clock.size}
  | .burn n => (s.hurt r (!first) n).2
  | .stock n => ((List.range n).foldl (init := s) fun s _ => match s.top r first with | (some c,s) => s.edit first fun x => {x with stock := c :: x.stock} | (none,s) => s).pay r first 8
  | .power n => match slot with | some k => s.edit first fun x => {x with front := x.front.modify k (·.map fun b => {b with power := b.power+n})} | none => s
  | .soul n => match slot with | some k => s.edit first fun x => {x with front := x.front.modify k (·.map fun b => {b with soul := b.soul+n})} | none => s
  | .recycle n =>
    let x := s.side first
    let climax := x.used.filter r.isClimax
    let rest := x.used.filter (!r.isClimax ·)
    let (deck,dice) := s.dice.shuffle (x.deck ++ climax ++ rest.extract 0 n)
    {s with dice}.edit first fun x => {x with deck,used := rest.extract n rest.size,dealt := (x.dealt.1+climax.size,x.dealt.2+climax.size+min n rest.size)}

/-- Pay from the stock. The newest cards go first. -/
def spend (s : State) (first : Bool) (n : Nat) : State := s.edit first fun x => {x with stock := x.stock.drop n,used := x.used ++ (x.stock.take n).toArray}

/-- The power of a unit in the front row now. -/
def powerAt (x : Side) (k : Nat) : Nat := match x.front.getD k none with
  | none => 0
  | some b => (r.card b.card).power + b.power + (x.climax.elim 0 fun c => (r.card c).power) + (x.back.toList.map fun c => (c.map fun c => (r.card c).assist).getD 0).sum
end State

/-- Make one play: pay for the card, lay it down and follow its text. -/
def State.enact (r : Rules) (s : State) (first : Bool) (a : Play) : State := Id.run do
  let mut s := s
  let i := match a with | .front i _ | .back i _ | .event i => i
  let c := (s.side first).hand[i]!
  s := (s.spend first (r.card c).cost).edit first fun x => {x with hand := x.hand.eraseIdxIfInBounds i}
  let slot ← match a with
    | .front _ k =>
      s := s.edit first fun x => {x with used := x.used ++ ((x.front.getD k none).map (·.card)).toArray,front := x.front.setIfInBounds k (some {card := c})}
      pure (some k)
    | .back _ k => s := s.edit first fun x => {x with back := x.back.setIfInBounds k (some c)}; pure none
    | .event _ => s := s.edit first fun x => {x with used := x.used.push c}; pure none
  for e in (r.card c).enter do s := s.act r first slot e
  return s

/-- Play one battle. The first player has one attack in the first turn. -/
def play (r : Rules) (one two : Deck) (pilots : Pilot × Pilot) (seed : Lab.Dice) : Record := Id.run do
  let start (l : Deck) (d : Lab.Dice) := let (deck,d) := d.shuffle (Deck.list l).toArray; (({deck,dealt := (deck.countP r.isClimax,deck.size),front := .replicate r.front none,back := .replicate r.back none} : Side),d)
  let total (first : Bool) := (Deck.list (if first then one else two)).countP r.isClimax
  let (x,d) := start one seed
  let (y,d) := start two d
  let mut s : State := {one := x,two := y,dice := d}
  let mut blows := #[]
  let mut blocks := #[]
  let mut combos := #[]
  let mut played := #[]
  let mut rises := #[]
  let mut steady := ((0,0),(0,0))
  let mut lead : Array Int := #[]
  let pilot (first : Bool) := if first then pilots.1 else pilots.2
  s := (s.draw r true r.hand).draw r false r.hand
  let hands := (s.one.hand.toList,s.two.hand.toList)
  -- Exchange climax cards and cards that need a high level.
  for first in [true,false] do
    let bad (c : Nat) := r.isClimax c || 2 ≤ (r.card c).level
    let n := (s.side first).hand.countP bad
    s := (s.edit first fun x => {x with used := x.used ++ x.hand.filter bad,hand := x.hand.filter (!bad ·)}).draw r first n
  let mut turn := 0
  let mut known := (0,0)
  for t in [0:r.turns] do
    if s.one.dead r || s.two.dead r then break
    turn := t+1
    let first := t%2 == 0
    let me := pilot first
    s := (s.draw r first 1).pay r first 8
    -- A random player makes a random choice of the clock card, the play or the attack.
    let (x,d) := s.dice.roll 100
    s := {s with dice := d}
    let v := view (s.side first) (s.side !first)
    let (swap,d) : Option Nat × Lab.Dice := if x < me.slip then let (i,d) := s.dice.roll (v.hand.size+1); (if i < v.hand.size then some i else none,d) else (chooseClock r me v,s.dice)
    s := {s with dice := d}
    if let some i := swap then
      s := (s.edit first fun x => {x with clock := x.clock.push x.hand[i]!,hand := x.hand.eraseIdxIfInBounds i}).rise r first
      if !(s.side first).dead r then s := (s.draw r first r.swap).pay r first 8
    if (s.side first).dead r then break
    let v := view (s.side first) (s.side !first)
    let units := v.hand.toList.filter fun c => (r.card c).kind = .unit
    if v.mine.front.any (·.isNone) && !units.isEmpty && units.all fun c => blocked r v.mine c != .none then
      let reasons := units.map (blocked r v.mine)
      blocks := blocks.push (first,v.mine.levels.length,if reasons.contains .stock then .stock else if reasons.contains .color then .color else .level)
    -- Plays.
    for _ in [0:12] do
      if (s.side first).dead r || (s.side !first).dead r then break
      let v := view (s.side first) (s.side !first)
      let (x,d) := s.dice.roll 100
      let l := plays r v
      let (j,d) := d.roll l.length
      s := {s with dice := d}
      let some a := (if x < me.slip then l[j]? else choosePlay r v) | break
      let i := match a with | .front i _ | .back i _ | .event i => i
      played := played.push (first,v.hand[i]!)
      s := s.enact r first a
    if (s.side first).dead r || (s.side !first).dead r then break
    -- The climax card.
    let v := view (s.side first) (s.side !first)
    if let some i := chooseClimax r me v then
      let c := v.hand[i]!
      played := played.push (first,c)
      s := s.edit first fun x => {x with hand := x.hand.eraseIdxIfInBounds i,climax := some c}
      for e in (r.card c).enter do s := s.act r first none e
    -- Attacks.
    let count := if t = 0 then r.opening else r.front
    let mut done := 0
    for k in [0:r.front] do
      if done = count || (s.side first).dead r || (s.side !first).dead r then break
      let some b := (s.side first).front.getD k none | continue
      done := done+1
      let card := r.card b.card
      for e in card.strike do s := s.act r first (some k) e
      if let some (name,acts) := card.combo then
        if (s.side first).climax.any fun c => (r.card c).name == name then
          combos := combos.push (first,card.name)
          for e in acts do s := s.act r first (some k) e
      if (s.side first).dead r || (s.side !first).dead r then break
      let some b := (s.side first).front.getD k none | continue
      let foe := (s.side !first).front.getD k none
      let soul := card.soul + b.soul + ((s.side first).climax.elim 0 fun c => (r.card c).soul)
      let (mine,theirs) := (State.powerAt r (s.side first) k,State.powerAt r (s.side !first) k)
      let level := (foe.map fun b => (r.card b.card).level).getD 0
      let v := view (s.side first) (s.side !first)
      let (x,d) := s.dice.roll 100
      let (coin,d) := d.roll 2
      s := {s with dice := d}
      let aside := foe.isSome && if x < me.slip then coin = 0 && level < soul else chooseSide r me (total !first) v soul mine theirs level
      let soul := if foe.isNone then soul+1 else if aside then soul-level else soul
      -- Turn up the top card and put it into the stock.
      let mut soul := soul
      let (c,s') := s.top r first true
      s := s'
      if let some c := c then
        for x in (r.card c).trigger do
          match x with
          | .soul => soul := soul+1
          | .drag => soul := soul-1
          | .draw => s := s.draw r first 1
          | .salvage => s := s.salvage r first
          | .stock => match s.top r first with
            | (some c,s') => s := s'.edit first fun x => {x with stock := c :: x.stock}
            | (none,s') => s := s'
        s := (s.edit first fun x => {x with stock := c :: x.stock}).pay r first 8
      if (s.side first).dead r then break
      let mut sure := false
      if r.steady && 1 < soul then
        let v := view (s.side first) (s.side !first)
        let (x,d) := s.dice.roll 100
        let (coin,d) := d.roll 2
        s := {s with dice := d}
        let rest : Bool := if x < me.slip then coin = 0 else chooseSteady r me (total !first) v soul
        steady := if first then ((steady.1.1 + rest.toNat,steady.1.2+1),steady.2) else (steady.1,(steady.2.1 + rest.toNat,steady.2.2+1))
        if rest then
          soul := half soul
          sure := true
      let y := s.side !first
      let state : Reveal.State := ⟨r.pile y.deck.toList,r.pile y.used.toList⟩
      let (n,s') := s.hurt r (!first) soul sure
      s := s'
      blows := blows.push ⟨first,t,y.level,soul,state,n,sure⟩
      if (s.side !first).dead r then break
      if foe.isSome && !aside then
        if mine ≤ theirs then s := s.edit first fun x => {x with front := x.front.modify k (·.map ({· with down := true}))}
        if theirs ≤ mine then s := s.edit (!first) fun x => {x with front := x.front.modify k (·.map ({· with down := true}))}
    -- End of the turn: units that lost a battle and the climax card leave.
    for who in [true,false] do
      s := s.edit who fun x => {x with
        used := x.used ++ (x.front.toList.filterMap fun b => b.bind fun b => if b.down then some b.card else none).toArray ++ x.climax.toArray
        front := x.front.map fun b => b.bind fun b => if b.down then none else some {card := b.card}
        climax := none}
    let hand := (s.side first).hand
    if r.keep < hand.size then
      let order := (List.range hand.size).mergeSort fun a b => worth r (s.side first).level hand[a]! ≤ worth r (s.side first).level hand[b]!
      let gone := order.take (hand.size - r.keep)
      s := s.edit first fun x => {x with used := x.used ++ (gone.map (hand[·]!)).toArray,hand := (((List.range hand.size).filter (!gone.contains ·)).map (hand[·]!)).toArray}
    lead := lead.push ((s.two.damage r : Int) - s.one.damage r)
    for (who,x,before) in [(true,s.one,known.1),(false,s.two,known.2)] do
      for l in [before+1:x.level+1] do rises := rises.push (who,l,t)
    known := (s.one.level,s.two.level)
  let won := if s.one.dead r then (if s.two.dead r then none else some false) else if s.two.dead r then some true else none
  return ⟨won,turn,⟨lead.toList,won⟩,blows.toList,blocks.toList,combos.toList,played.toList,steady,rises.toList,(s.one.renewed,s.two.renewed),s.one.shares ++ s.two.shares,(s.one.damage r,s.two.damage r),hands⟩

/-! ## Questions about many battles -/

/-- Play `count` battles from the seed `from_` on, in several tasks. -/
def many (r : Rules) (one two : Deck) (pilots : Pilot × Pilot := ({},{})) (count : Nat) (from_ : Nat := 0) : List Record :=
  Lab.plays count (play r one two pilots) from_

/-- `Lab.rate`, `Lab.openers`, `Lab.Pairs` and `Lab.courses` read these records. The first side always has the first turn. -/
instance : Lab.Match Record := {won := (·.won),course := (·.course)}

/-- The exact chance that an attack counts, for the cards that lay in the deck before it. A steady attack always counts. -/
def Blow.chance (b : Blow) : Rat := if b.sure then 1 else if b.soul ≤ b.state.deck.size then Reveal.through b.state.deck b.soul else 1 - Reveal.cancelled b.state b.soul

/-- Compare each attack with its exact chance. An attack without a point and a steady attack are left out. -/
def forecasts (l : List Record) : List Lab.Forecast := (l.flatMap (·.blows)).filterMap fun b => if b.soul = 0 || b.sure then none else some (.event b.chance (0 < b.done))

/-- The share of attacks that a climax card stops. Steady attacks are left out. -/
def cancelRate (l : List Record) : Rat := let b := (l.flatMap (·.blows)).filter fun b => 0 < b.soul && !b.sure; (b.countP (·.done = 0) : Nat)/(b.length : Rat)

/-- The share of turns in which the hand has units but no unit can enter an empty place, for a reason. -/
def blockRate (l : List Record) (why : Block) : Rat := ((l.map fun x => x.blocks.countP (·.2.2 = why)).sum : Nat)/((l.map (·.turns)).sum : Rat)

end Gamelib.ClockDuel
