import Gamelib.Core.Deck.Mix
import Gamelib.Core.Probability.Pool
import Gamelib.Verification.Balance.Players

/-! Two teams of characters fight with shared cards and dice. In each round both sides lay cards face down for the way to go, and then for one attack each way. The distance decides which
cards and which skills count. The computer players receive a `View`, which has no hidden card, so they cannot cheat. All tables are data of the design. -/

namespace Gamelib.RangeDuel

/-! ## Data -/

/-- What one end of a card says. `blade` attacks at the near distance and `gun` at the other ones. `star` counts for skills only. -/
inductive Suit where
  | blade | gun | shield | step | star
  deriving Repr, DecidableEq, Inhabited

inductive Range where
  | near | middle | far
  deriving Repr, DecidableEq, Inhabited, Hashable

def Range.all : List Range := [.near,.middle,.far]
def Range.toNat : Range → Nat | .near => 0 | .middle => 1 | .far => 2
/-- Zero or less is near, and two or more is far. -/
def Range.ofInt (n : Int) : Range := if n ≤ 0 then .near else if n = 1 then .middle else .far
/-- The suit of a plain attack at this distance. -/
def Range.suit : Range → Suit | .near => .blade | _ => .gun

inductive Phase where
  | move | attack | defend
  deriving Repr, DecidableEq, Inhabited

/-- A player lays a card with one of its two ends up. -/
structure Card where
  a : Suit × Nat
  b : Suit × Nat
  deriving Repr, DecidableEq, Inhabited

def Card.face (c : Card) (flip : Bool) : Suit × Nat := if flip then c.b else c.a
/-- The value of an end for a suit. -/
def Card.value (c : Card) (flip : Bool) (s : Suit) : Nat := let (t,n) := c.face flip; if t = s then n else 0

/-- A lasting state. Each one counts rounds and loses one at the end of a round.
* `bleed` takes one health at the end of the round.
* `bind` makes the steps of the side worthless.
* `strong` and `weak` change the attack dice, and `firm` and `open_` change the defense dice, by `Rules.shift`.
* `silent` stops all skills. -/
inductive Mark where
  | bleed | bind | strong | weak | firm | open_ | silent
  deriving Repr, DecidableEq, Inhabited

def Mark.all : List Mark := [.bleed,.bind,.strong,.weak,.firm,.open_,.silent]
def Mark.toNat : Mark → Nat | .bleed => 0 | .bind => 1 | .strong => 2 | .weak => 3 | .firm => 4 | .open_ => 5 | .silent => 6
def Mark.good : Mark → Bool | .strong | .firm => true | _ => false

inductive Effect where
  /-- More dice for the pool of this phase. -/
  | dice (n : Nat)
  /-- One more die for each point of a suit that the player has laid. -/
  | diceBy (s : Suit)
  /-- Health that the other character loses without a roll. -/
  | wound (n : Nat)
  /-- Health that the next character of the other team loses without a roll. -/
  | splash (n : Nat)
  | heal (n : Nat)
  /-- A state for the own character if the state is good, and for the other character if it is bad. It lasts to the end of this round and for `rounds` more rounds. -/
  | mark (m : Mark) (rounds : Nat)
  /-- A bad state for the own character. -/
  | price (m : Mark) (rounds : Nat)
  /-- Change the distance. A number below zero pulls the other one near. -/
  | shove (n : Int)
  | draw (n : Nat)
  /-- The other side loses cards from the hand by chance. -/
  | burn (n : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A skill works by itself if the cards of its phase reach all needs at one of its distances. The distance of a skill for the move is the distance before the move. -/
structure Skill where
  name : String
  phase : Phase
  ranges : List Range
  /-- The least sum for each suit. Write each suit once. -/
  needs : List (Suit × Nat)
  effects : List Effect
  deriving Repr, DecidableEq, Inhabited

structure Fighter where
  name : String
  health : Nat
  attack : Nat
  defense : Nat
  skills : List Skill := []
  deriving Repr, DecidableEq, Inhabited

/-- `gifts` are the event cards of the team. Each round brings the next one, in a random order. After the last one there are no more. -/
structure Team where
  name : String
  fighters : Array Fighter
  gifts : Array (String × List Effect) := #[]
  deriving Repr, DecidableEq, Inhabited

structure Rules where
  cards : Array Card
  /-- Faces of a die that count as a success, and the other faces. -/
  good : Nat := 2
  bad : Nat := 4
  /-- Cards for each side in each round. -/
  deal : Nat := 5
  /-- The most cards that stay in a hand at the end of a round. -/
  keep : Nat := 7
  /-- The battle stops after this many rounds. Then the greater share of health wins. -/
  rounds : Nat := 18
  /-- Dice for `strong`, `weak`, `firm` and `open_`. -/
  shift : Nat := 3
  /-- The most dice in one pool. -/
  most : Nat := 30
  start : Range := .middle
  deriving Repr, DecidableEq, Inhabited

/-! ## Exact numbers of the rules -/

def Rules.die (r : Rules) : Distribution Nat := if h : 0 < r.bad + r.good then Pool.die r.good r.bad h else .certain 0
/-- The deck as groups of equal cards. -/
def Rules.groups (r : Rules) : Deck.Mix.Groups Card := Deck.Mix.regroup id (r.cards.toList.map (·,1))
/-- The chance that `n` cards from the full deck pay for a skill. It says nothing about the distance. -/
def Rules.ready (r : Rules) (k : Skill) (n : Nat) : Rat :=
  Deck.Mix.ready r.groups n (fun c => [k.needs.map fun (s,_) => c.value false s,k.needs.map fun (s,_) => c.value true s]) (k.needs.map (·.2))
/-- The damage of a roll with these pools, as a distribution. -/
def Rules.damage (r : Rules) (attack defense : Nat) : Distribution Nat := Pool.damage r.die (min r.most attack) (min r.most defense)

inductive Issue where
  | noCards | noDie
  | hand (deal keep : Nat)
  | emptyTeam (team : String)
  | badFighter (name : String)
  /-- The skill has no distance, no effect or a suit twice. -/
  | badSkill (name : String)
  /-- No hand of `deal + keep` cards from the full deck can pay for the skill. -/
  | neverReady (name : String)
  deriving Repr, DecidableEq

/-- Broken tables. The exact chance of each skill is part of the check, so call this once for a team and not in a simulation. -/
def Rules.issues (r : Rules) (teams : List Team) : List Issue :=
  let fighters := (teams.flatMap (·.fighters.toList)).eraseDups
  let skills := (fighters.flatMap (·.skills)).eraseDups
  (if r.cards.size < 4*(r.deal + r.keep) then [.noCards] else []) ++ (if r.good = 0 || r.bad = 0 then [.noDie] else []) ++
  (if r.deal = 0 then [.hand r.deal r.keep] else []) ++
  ((teams.filter (·.fighters.isEmpty)).map fun t => .emptyTeam t.name) ++
  ((fighters.filter fun f => f.health = 0 || f.name == "").map fun f => .badFighter f.name) ++
  skills.flatMap fun k =>
    if k.ranges.isEmpty || k.effects.isEmpty || !(k.needs.map (·.1)).Nodup then [.badSkill k.name]
    else
      let most := k.needs.map fun (s,n) => (n,((r.cards.toList.map fun (c : Card) => max (c.value false s) (c.value true s)).mergeSort (· ≥ ·)).take (r.deal + r.keep))
      if most.any fun (n,l) => l.sum < n then [.neverReady k.name] else []

/-! ## State -/

structure Body where
  health : Nat
  marks : Array Nat := Array.replicate 7 0
  deriving Repr, DecidableEq, Inhabited

def Body.has (b : Body) (m : Mark) : Bool := 0 < b.marks.getD m.toNat 0

structure Side where
  bodies : Array Body
  active : Nat := 0
  hand : Array Nat := #[]
  gifts : List Nat := []
  deriving Repr, DecidableEq, Inhabited

def Side.body (s : Side) : Body := s.bodies.getD s.active default
def Side.alive (s : Side) : Bool := s.bodies.any (0 < ·.health)
def Side.setBody (s : Side) (f : Body → Body) : Side := {s with bodies := s.bodies.modify s.active f}

structure State where
  one : Side
  two : Side
  range : Range
  pile : Array Nat
  used : Array Nat := #[]
  round : Nat := 0
  dice : Lab.Dice
  deriving Repr, DecidableEq, Inhabited

/-- What everybody can see of a side. -/
structure Open where
  bodies : Array Body
  active : Nat
  cards : Nat
  deriving Repr, DecidableEq, Inhabited

/-- What a player knows: the own side and the open part of the other side. The hand of the other side, its next event card and the order of the pile are not here. -/
structure View where
  mine : Side
  theirs : Open
  range : Range
  round : Nat
  deriving Repr, DecidableEq, Inhabited

def Side.shown (s : Side) : Open := ⟨s.bodies,s.active,s.hand.size⟩
def State.view (s : State) (first : Bool) : View :=
  let (a,b) := if first then (s.one,s.two) else (s.two,s.one)
  -- The player knows the number of event cards but not their order.
  ⟨{a with gifts := a.gifts.map fun _ => 0},b.shown,s.range,s.round⟩

/-- Another hand of the same size, other event cards, another pile and other dice give the first player the same view. So its choice cannot depend on them. -/
theorem view_hidden (s : State) (hand pile used : Array Nat) (gifts : List Nat) (dice : Lab.Dice) (same : hand.size = s.two.hand.size) :
    ({s with two := {s.two with hand,gifts},pile,used,dice} : State).view true = s.view true := by simp [State.view,Side.shown,same]

/-- Cards that a player lays: positions in the hand and the end that is up. Only the first entry of a position counts. -/
abbrev Lay := List (Nat × Bool)

/-- The choice for the move. `goal` is the distance that the side wants. With `switch` the character changes and the steps count for nothing. -/
structure Way where
  lay : Lay := []
  goal : Range := .middle
  switch : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

def points (r : Rules) (hand : Array Nat) (lay : Lay) (s : Suit) : Nat :=
  lay.foldl (fun n (i,flip) => n + ((hand[i]?).bind (r.cards[·]?)).elim 0 (·.value flip s)) 0

/-- The new distance. The side with more steps decides. The distance goes toward its goal by at most the difference of the steps, and by at most the sum if both sides want the same direction. Equal
steps in opposite directions change nothing. -/
def walk (here : Range) (stepsA stepsB : Nat) (goalA goalB : Range) : Range :=
  let way (g : Range) : Int := (g.toNat : Int) - here.toNat
  let (g,h) := if stepsB ≤ stepsA then (way goalA,way goalB) else (way goalB,way goalA)
  let force := if g.sign = h.sign then stepsA + stepsB else (max stepsA stepsB) - min stepsA stepsB
  .ofInt (here.toNat + g.sign*(min force g.natAbs : Nat))

/-- Without a step the distance stays. -/
theorem walk_none (here goalA goalB : Range) : walk here 0 0 goalA goalB = here := by cases here <;> cases goalA <;> cases goalB <;> rfl

/-- The order of the two sides does not matter. -/
theorem walk_comm (here : Range) (a b : Nat) (goalA goalB : Range) (other : a ≠ b) : walk here a b goalA goalB = walk here b a goalB goalA := by
  unfold walk
  rcases Nat.lt_or_gt_of_ne other with h | h
  · simp only [show ¬ b ≤ a by omega,show a ≤ b by omega,ite_true,ite_false,Nat.add_comm,Nat.max_comm,Nat.min_comm]
  · simp only [show b ≤ a by omega,show ¬ a ≤ b by omega,ite_true,ite_false,Nat.add_comm,Nat.max_comm,Nat.min_comm]

/-- The skills that work with these cards. -/
def fired (r : Rules) (f : Fighter) (b : Body) (phase : Phase) (range : Range) (hand : Array Nat) (lay : Lay) : List Skill :=
  if b.has .silent then [] else
  f.skills.filter fun k => k.phase = phase && k.ranges.contains range && k.needs.all fun (s,n) => n ≤ points r hand lay s

/-- The dice of an attack. Without a card of the right suit there is no attack roll. -/
def attackDice (r : Rules) (f : Fighter) (b : Body) (range : Range) (hand : Array Nat) (lay : Lay) (skills : List Skill) : Nat :=
  let base := points r hand lay range.suit
  if base = 0 then 0 else
  let more := (skills.flatMap (·.effects)).foldl (fun n e => match e with | .dice k => n+k | .diceBy s => n + points r hand lay s | _ => n) 0
  min r.most (f.attack + base + more + (if b.has .strong then r.shift else 0) - (if b.has .weak then r.shift else 0))

def defenseDice (r : Rules) (f : Fighter) (b : Body) (hand : Array Nat) (lay : Lay) (skills : List Skill) : Nat :=
  let more := (skills.flatMap (·.effects)).foldl (fun n e => match e with | .dice k => n+k | .diceBy s => n + points r hand lay s | _ => n) 0
  min r.most (f.defense + points r hand lay .shield + more + (if b.has .firm then r.shift else 0) - (if b.has .open_ then r.shift else 0))

/-! ## Computer players. They follow simple rules and are no model of real people. -/

/-- * `thrift` is the worth of a card that stays in the hand, in thousandths of a point of damage.
* `slip` is the chance of a lay by chance, in percent.
* `skills` lets the player look for the cards of a skill. Without it a skill works only by accident.
* `space` lets the player choose a distance. Without it the character stays.
* `hide` is a player who always goes away and never attacks. Use it to test a stall. -/
structure Pilot where
  thrift : Nat := 300
  slip : Nat := 0
  skills : Bool := true
  space : Bool := true
  hide : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Numbers that all games of a design share. Build them once with `prepare` and pass them as an argument. `threat` holds the usual attack dice of each fighter at each distance. -/
structure Prep where
  rules : Rules
  table : Array (Array (Rat × Rat))
  /-- The mean damage in thousandths. -/
  means : Array (Array Nat)
  threat : List (Fighter × Array Nat)

/-- A usual attack has three more points on the cards and the dice of each skill times its chance with a hand of `deal` cards. -/
def threats (r : Rules) (f : Fighter) : Array Nat :=
  let rows := f.skills.filterMap fun k => if k.phase = .attack then
      let dice := (k.effects.map fun | .dice n => n | .diceBy _ => 3 | .wound n => 3*n | .splash n => n | .mark .. => 2 | _ => 0).sum
      some (k.ranges,dice*r.ready k r.deal)
    else none
  (Range.all.map fun d => f.attack + 3 + ((rows.map fun ((l,x) : List Range × Rat) => if l.contains d then x else 0).sum + 1/2).floor.toNat).toArray

def prepare (r : Rules) (fighters : List Fighter) : Prep :=
  let table := Pool.table r.die r.most r.most
  ⟨r,table,table.map (·.map fun x => (x.1*1000).floor.toNat),fighters.map fun f => (f,threats r f)⟩

namespace Prep
variable (p : Prep)

def mean (a d : Nat) : Nat := ((p.means[min p.rules.most a]?).bind (·[min p.rules.most d]?)).getD 0
def threatOf (f : Fighter) (d : Range) : Nat := (((p.threat.find? (·.1.name == f.name)).map (·.2)).bind (·[d.toNat]?)).getD (f.attack+3)

/-- The worth of the effects without dice, in thousandths of a point of damage. -/
def worth (pilot : Pilot) (mine theirs : Body) (full : Nat) (l : List Effect) : Nat := (l.map fun
  | .wound n => 1000*min n theirs.health
  | .splash n => 800*n
  | .heal n => 900*min n (full - mine.health)
  | .mark m n => if (if m.good then mine else theirs).has m then 200 else if m = .bleed then 900*(n+1) else 700*(n+1)
  | .draw n => pilot.thrift*n
  | .burn n => 350*n
  | _ => 0).sum

/-- Take the fewest good cards for the needs. The answer is `none` if the hand does not suffice. -/
def gather (hand : Array Nat) (needs : List (Suit × Nat)) : Option Lay := Id.run do
  let mut lay : Lay := []
  for (s,n) in needs do
    let mut left := n - points p.rules hand lay s
    while 0 < left do
      let mut best : Option (Nat × Bool × Nat) := none
      for i in [0:hand.size] do
        if lay.any (·.1 = i) then continue
        let some c := p.rules.cards[hand[i]!]? | continue
        for flip in [false,true] do
          let v := c.value flip s
          -- The nearest value to the need wins. A value above the need is a loss.
          let score := if v = 0 then 0 else if v ≤ left then 20+2*v else 20+2*left-v
          if 0 < score && best.all (·.2.2 < score) then best := some (i,flip,score)
      let some (i,flip,_) := best | return none
      let some c := p.rules.cards[hand[i]!]? | return none
      lay := (i,flip) :: lay
      left := left - c.value flip s
  return some lay

/-- Find a good lay: try each set of skills, add the cards of the main suit one by one, and take the greatest worth. -/
def search (pilot : Pilot) (hand : Array Nat) (skills : List Skill) (main : Suit) (value : Lay → Int) : Lay := Id.run do
  let sets := if pilot.skills then skills.foldr (fun k out => out ++ out.map (k :: ·)) [[]] else [[]]
  let order := ((List.range hand.size).flatMap fun i => [false,true].map fun flip => (i,flip,((p.rules.cards[hand[i]!]?).map (·.value flip main)).getD 0)).filter (0 < ·.2.2)
  let order := order.mergeSort fun a b => b.2.2 ≤ a.2.2
  let mut best : Lay := []
  let mut top := value []
  for set in sets do
    let some lay := p.gather hand (set.flatMap (·.needs)) | continue
    let mut lay := lay
    let v := value lay - lay.length*pilot.thrift
    if top < v then best := lay; top := v
    for (i,flip,_) in order do
      if lay.any (·.1 = i) then continue
      lay := (i,flip) :: lay
      let v := value lay - lay.length*pilot.thrift
      if top < v then best := lay; top := v
  return best

def chanceLay (hand : Array Nat) (d : Lab.Dice) : Lay × Lab.Dice :=
  (List.range hand.size).foldl (init := ([],d)) fun (l,d) i => let (n,d) := d.roll 4; (if n = 0 then (i,false) :: l else if n = 1 then (i,true) :: l else l,d)

def chooseAttack (pilot : Pilot) (mine theirs : Team) (v : View) (d : Lab.Dice) : Lay × Lab.Dice :=
  let f := mine.fighters.getD v.mine.active default
  let g := theirs.fighters.getD v.theirs.active default
  let b := v.mine.body
  let foe := v.theirs.bodies.getD v.theirs.active default
  let (slip,d) := d.roll 100
  if pilot.hide then ([],d) else
  if slip < pilot.slip then chanceLay v.mine.hand d else
  let skills := if b.has .silent then [] else f.skills.filter fun k => k.phase = .attack && k.ranges.contains v.range
  -- The other side usually has some cards for the defense.
  let guard_ := g.defense + min 3 v.theirs.cards + (if foe.has .firm then p.rules.shift else 0) - (if foe.has .open_ then p.rules.shift else 0)
  (p.search pilot v.mine.hand skills v.range.suit fun lay =>
    let on := fired p.rules f b .attack v.range v.mine.hand lay
    let hit := p.mean (attackDice p.rules f b v.range v.mine.hand lay on) guard_
    -- Damage above the health of the other one is worth nothing.
    (min hit (1000*foe.health) : Int) + worth pilot b foe f.health (on.flatMap (·.effects)),d)

def chooseDefense (pilot : Pilot) (mine theirs : Team) (v : View) (d : Lab.Dice) : Lay × Lab.Dice :=
  let f := mine.fighters.getD v.mine.active default
  let g := theirs.fighters.getD v.theirs.active default
  let b := v.mine.body
  let foe := v.theirs.bodies.getD v.theirs.active default
  let (slip,d) := d.roll 100
  if slip < pilot.slip then chanceLay v.mine.hand d else
  let skills := if b.has .silent then [] else f.skills.filter fun k => k.phase = .defend && k.ranges.contains v.range
  let threat := if v.theirs.cards = 0 then 0 else p.threatOf g v.range + (if foe.has .strong then p.rules.shift else 0) - (if foe.has .weak then p.rules.shift else 0)
  (p.search pilot v.mine.hand skills .shield fun lay =>
    let on := fired p.rules f b .defend v.range v.mine.hand lay
    let hit := p.mean threat (defenseDice p.rules f b v.mine.hand lay on)
    (worth pilot b foe f.health (on.flatMap (·.effects)) : Int) - hit,d)

/-- How good a distance is for a fighter against another one, in thousandths of a point of damage. The hand counts for the own attack. -/
def liking (f g : Fighter) (hand : Array Nat) (d : Range) : Int :=
  let own := (List.range hand.size).foldl (fun n i => n + ((p.rules.cards[hand[i]!]?).map fun c => max (c.value false d.suit) (c.value true d.suit)).getD 0) 0
  let ready := f.skills.filter fun k => k.phase = .attack && k.ranges.contains d && k.needs.all fun (s,n) =>
    n ≤ (List.range hand.size).foldl (fun n i => n + ((p.rules.cards[hand[i]!]?).map fun c => max (c.value false s) (c.value true s)).getD 0) 0
  let more := (ready.map fun k => (k.effects.map fun | .dice n => n | .diceBy _ => 3 | .wound n => 3*n | .splash n => n | .mark .. => 2 | _ => 0).sum).foldl max 0
  (p.mean (if own = 0 then 0 else f.attack + min own 6 + more) (g.defense+3) : Int) - p.mean (p.threatOf g d) (f.defense+2)

/-- The best fighter to stand in front, or `none` without a living one. -/
def leader (mine theirs : Team) (s : Side) (foe : Nat) (range : Range) : Option Nat :=
  let g := theirs.fighters.getD foe default
  let up := (Array.range s.bodies.size).filter fun i => 0 < (s.bodies.getD i default).health
  Lab.best? up fun i => p.liking (mine.fighters.getD i default) g s.hand range + 150*(s.bodies.getD i default).health

def chooseWay (pilot : Pilot) (mine theirs : Team) (v : View) (d : Lab.Dice) : Way × Lab.Dice :=
  let f := mine.fighters.getD v.mine.active default
  let g := theirs.fighters.getD v.theirs.active default
  let b := v.mine.body
  let foe := v.theirs.bodies.getD v.theirs.active default
  let (slip,d) := d.roll 100
  if slip < pilot.slip then
    let (lay,d) := chanceLay v.mine.hand d
    let (t,d) := d.roll 3
    ({lay,goal := .ofInt t},d)
  else if pilot.hide then ({lay := p.search {pilot with thrift := 0} v.mine.hand [] .step fun l => points p.rules v.mine.hand l .step,goal := .far},d) else
  let skills := if b.has .silent then [] else f.skills.filter fun k => k.phase = .move && k.ranges.contains v.range
  let here := p.liking f g v.mine.hand v.range
  let best := Range.all.foldl (init := (v.range,here)) fun (r,x) t => let y := p.liking f g v.mine.hand t; if x < y then (t,y) else (r,x)
  let far : Int := (best.1.toNat : Int) - v.range.toNat
  let gain : Int := if pilot.space then best.2 - here else 0
  -- Change a weak character that has a healthy friend, if the friend likes the fight more.
  let friend := if pilot.space && 4*b.health < f.health then p.leader mine theirs v.mine v.theirs.active v.range else none
  match friend.filter (· != v.mine.active) with
  | some i => ({switch := some i},d)
  | none =>
    -- A few steps also win the first attack.
    let lay := p.search pilot v.mine.hand skills .step fun lay =>
      let n := points p.rules v.mine.hand lay .step
      let on := fired p.rules f b .move v.range v.mine.hand lay
      (if far.natAbs = 0 || b.has .bind then 0 else gain*(min n far.natAbs)/far.natAbs) + (if 0 < n then 200 else 0) + worth pilot b foe f.health (on.flatMap (·.effects))
    ({lay,goal := if pilot.space then best.1 else v.range},d)
end Prep

/-! ## The battle -/

/-- What happened in one attack. `front` and `target` are the numbers of the characters. -/
structure Blow where
  first : Bool
  round : Nat
  range : Range
  front : Nat
  target : Nat
  attack : Nat
  defense : Nat
  damage : Nat
  deriving Repr, DecidableEq, Inhabited

structure Record where
  won : Option Bool
  rounds : Nat
  /-- The battle ended by the limit of rounds. -/
  timed : Bool
  course : Lab.Course
  blows : List Blow
  forecasts : List Lab.Forecast
  /-- Each use of a skill: the first side, the number of the character and the name. -/
  uses : List (Bool × Nat × String)
  /-- The distance of each round. -/
  ranges : List Range
  /-- The first side attacked first in the first round. -/
  opened : Bool
  /-- The first hands, before the event cards. -/
  hands : List Nat × List Nat
  /-- The cards that both sides laid, with the end that was up. -/
  laid : List (Nat × Bool)
  health : List Nat × List Nat
  deriving Repr, Inhabited

namespace State

def side (s : State) (first : Bool) : Side := if first then s.one else s.two
def edit (s : State) (first : Bool) (f : Side → Side) : State := if first then {s with one := f s.one} else {s with two := f s.two}

/-- Draw cards. The used cards become a new pile if the pile runs out. -/
def deal (s : State) (first : Bool) : Nat → State
  | 0 => s
  | n+1 =>
    let s := if s.pile.isEmpty then let (pile,dice) := s.dice.shuffle s.used; {s with pile,used := #[],dice} else s
    match s.pile.back? with
    | none => s
    | some c => deal (({s with pile := s.pile.pop} : State).edit first fun x => {x with hand := x.hand.push c}) first n

/-- Move the cards of a lay from the hand to the used cards. -/
def discard (s : State) (first : Bool) (lay : Lay) : State :=
  let hand := (s.side first).hand
  let gone := lay.map (·.1)
  let keep := (List.range hand.size).filter (!gone.contains ·)
  let used := (List.range hand.size).filter (gone.contains ·)
  {s with used := s.used ++ (used.map (hand[·]!)).toArray}.edit first fun x => {x with hand := (keep.map (hand[·]!)).toArray}

def burn (s : State) (first : Bool) : Nat → State
  | 0 => s
  | n+1 =>
    let (i,dice) := s.dice.roll (s.side first).hand.size
    burn (({s with dice} : State).discard first [(i,false)]) first n

def hurt (b : Body) (n : Nat) : Body := {b with health := b.health - n}

/-- Effects of `first` that are no dice. -/
def apply (teams : Bool → Team) (first : Bool) (s : State) : Effect → State
  | .dice _ | .diceBy _ => s
  | .wound n => s.edit (!first) (·.setBody (hurt · n))
  | .splash n =>
    let x := s.side (!first)
    match (List.range x.bodies.size).find? fun i => i != x.active && 0 < (x.bodies.getD i default).health with
    | some i => s.edit (!first) fun x => {x with bodies := x.bodies.modify i (hurt · n)}
    | none => s
  | .heal n =>
    let full := ((teams first).fighters.getD (s.side first).active default).health
    s.edit first (·.setBody fun b => if b.health = 0 then b else {b with health := min full (b.health+n)})
  | .mark m n => s.edit (if m.good then first else !first) (·.setBody fun b => {b with marks := b.marks.modify m.toNat (max · (n+1))})
  | .price m n => s.edit first (·.setBody fun b => {b with marks := b.marks.modify m.toNat (max · (n+1))})
  | .shove n => {s with range := .ofInt ((s.range.toNat : Int) + n)}
  | .draw n => s.deal first n
  | .burn n => s.burn (!first) n
end State

/-- Count the successes of `n` dice. -/
def throw_ (r : Rules) (n : Nat) (d : Lab.Dice) : Nat × Lab.Dice :=
  (List.range n).foldl (init := (0,d)) fun (k,d) _ => let (x,d) := d.roll (r.good+r.bad); (if x < r.good then k+1 else k,d)

private def shownCards (hand : Array Nat) (lay : Lay) : Array (Nat × Bool) := (lay.filterMap fun (i,flip) => (hand[i]?).map (·,flip)).toArray

/-- The share of health that a side has left, in thousandths of the full health of the team. -/
def Side.left (s : Side) (t : Team) : Nat := 1000*(s.bodies.map (·.health)).sum/max 1 (t.fighters.map (·.health)).sum

/-- Play one battle. The first side has no advantage by the rules: equal steps give the first attack by a coin. -/
def Prep.play (p : Prep) (one two : Team) (pilots : Pilot × Pilot) (seed : Lab.Dice) : Record := Id.run do
  let r := p.rules
  let teams (first : Bool) := if first then one else two
  let pilot (first : Bool) := if first then pilots.1 else pilots.2
  let start (t : Team) (d : Lab.Dice) := let (g,d) := d.shuffle (Array.range t.gifts.size); (({bodies := t.fighters.map fun (f : Fighter) => {health := f.health},gifts := g.toList} : Side),d)
  let (pile,d) := seed.shuffle (Array.range r.cards.size)
  let (x,d) := start one d
  let (y,d) := start two d
  let mut s : State := {one := x,two := y,range := r.start,pile,dice := d}
  let mut lead : Array Int := #[]
  let mut blows := #[]
  let mut casts := #[]
  let mut uses := #[]
  let mut ranges := #[]
  let mut opened := true
  let mut hands := ([],[])
  let mut laid : Array (Nat × Bool) := #[]
  for k in [0:r.rounds] do
    if !(s.one.alive && s.two.alive) then break
    s := ({s with round := k} : State).deal true r.deal
    s := s.deal false r.deal
    if k = 0 then hands := (s.one.hand.toList,s.two.hand.toList)
    for first in [true,false] do
      match (s.side first).gifts with
      | [] => pure ()
      | g :: rest =>
        s := s.edit first fun x => {x with gifts := rest}
        for e in ((teams first).gifts[g]?).elim [] Prod.snd do s := s.apply teams first e
    -- Move. Both choices come from the views before any card is open.
    let (a,d) := p.chooseWay pilots.1 one two (s.view true) s.dice
    let (b,d) := p.chooseWay pilots.2 two one (s.view false) d
    s := {s with dice := d}
    let ways (first : Bool) := if first then a else b
    let steps (first : Bool) := let x := s.side first; if x.body.has .bind || (ways first).switch.isSome then 0 else points r x.hand (ways first).lay .step
    let (sa,sb) := (steps true,steps false)
    let before := s
    s := {s with range := walk s.range sa sb a.goal b.goal}
    let (coin,d) := s.dice.roll 2
    s := {s with dice := d}
    let starts : Bool := if sa = sb then coin = 0 else sb < sa
    if k = 0 then opened := starts
    for first in [true,false] do
      let x := before.side first
      let w := ways first
      laid := laid ++ shownCards x.hand w.lay
      let on := fired r ((teams first).fighters.getD x.active default) x.body .move before.range x.hand w.lay
      s := s.discard first w.lay
      match w.switch with
      | some i => if 0 < (x.bodies.getD i default).health then s := s.edit first fun x => {x with active := i}
      | none =>
        for skill in on do
          uses := uses.push (first,x.active,skill.name)
          for e in skill.effects do s := s.apply teams first e
    ranges := ranges.push s.range
    -- Two attacks. The round of attacks ends when a character falls.
    for first in [starts,!starts] do
      if s.one.body.health = 0 || s.two.body.health = 0 then break
      let (la,d) := p.chooseAttack (pilot first) (teams first) (teams !first) (s.view first) s.dice
      let (ld,d) := p.chooseDefense (pilot !first) (teams !first) (teams first) (s.view !first) d
      s := {s with dice := d}
      let x := s.side first
      let y := s.side !first
      laid := laid ++ shownCards x.hand la ++ shownCards y.hand ld
      let f := (teams first).fighters.getD x.active default
      let g := (teams !first).fighters.getD y.active default
      let onA := fired r f x.body .attack s.range x.hand la
      let onD := fired r g y.body .defend s.range y.hand ld
      let na := attackDice r f x.body s.range x.hand la onA
      let nd := defenseDice r g y.body y.hand ld onD
      s := (s.discard first la).discard (!first) ld
      if 0 < na then
        let (ha,d) := throw_ r na s.dice
        let (hd,d) := throw_ r nd d
        s := {s with dice := d}
        let (m,v) := ((p.table[na]?).bind (·[nd]?)).getD (0,0)
        casts := casts.push ⟨m,v,(ha-hd : Nat)⟩
        blows := blows.push ⟨first,k,s.range,x.active,y.active,na,nd,ha-hd⟩
        s := s.edit (!first) (·.setBody (State.hurt · (ha-hd)))
      for (who,on,i) in [(first,onA,x.active),(!first,onD,y.active)] do
        for skill in on do
          uses := uses.push (who,i,skill.name)
          for e in skill.effects do s := s.apply teams who e
    -- End of the round.
    for first in [true,false] do
      s := s.edit first (·.setBody fun b => if b.has .bleed then State.hurt b 1 else b)
      s := s.edit first fun x => {x with bodies := x.bodies.map fun b => {b with marks := b.marks.map (· - 1)}}
    for first in [true,false] do
      let x := s.side first
      if x.body.health = 0 then
        match p.leader (teams first) (teams !first) x (s.side !first).active s.range with
        | some i => s := s.edit first fun x => {x with active := i}
        | none => pure ()
      let extra := (s.side first).hand.size - r.keep
      s := s.burn first extra
    lead := lead.push ((s.one.left one : Int) - s.two.left two)
  let over := !(s.one.alive && s.two.alive)
  let (x,y) := (s.one.left one,s.two.left two)
  let won := if x = y then none else some (decide (y < x))
  return ⟨won,lead.size,!over,⟨lead.toList,won⟩,blows.toList,casts.toList,uses.toList,ranges.toList,opened,hands,laid.toList,
    (s.one.bodies.toList.map (·.health),s.two.bodies.toList.map (·.health))⟩

/-! ## Questions about many battles -/

/-- Play `count` battles from the seed `from_` on, in several tasks. -/
def Prep.many (p : Prep) (one two : Team) (pilots : Pilot × Pilot := ({},{})) (count : Nat) (from_ : Nat := 0) : List Record :=
  Lab.plays count (p.play one two pilots) from_

/-- `Lab.rate`, `Lab.openers`, `Lab.Pairs` and `Lab.courses` read these records. -/
instance : Lab.Match Record := {won := (·.won),began := (·.opened),course := (·.course)}

/-- The mean number of uses of a skill in one battle, for the first side. -/
def usesOf (l : List Record) (front : Nat) (skill : String) : Rat := ((l.map fun x => x.uses.countP (· == (true,front,skill))).sum : Nat)/(l.length : Rat)

/-- The share of rounds at each distance. -/
def spread (l : List Record) : List (Range × Rat) :=
  let all := l.flatMap (·.ranges)
  Range.all.map fun d => (d,(all.countP (· == d) : Nat)/(all.length : Rat))

/-- Compare the first hands of both sides with the exact chance `p` that a hand pays for the skill. -/
def opening (r : Rules) (k : Skill) (p : Rat) (l : List Record) : List Lab.Forecast :=
  l.flatMap fun x => [x.hands.1,x.hands.2].map fun h => .event p <|
    Deck.Mix.covers (fun c : Card => [k.needs.map fun (s,_) => c.value false s,k.needs.map fun (s,_) => c.value true s]) (h.map fun i => (r.cards.getD i default,1)) (k.needs.map (·.2))

end Gamelib.RangeDuel
