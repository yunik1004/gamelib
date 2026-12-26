import Gamelib.Core.Deck.Mix
import Gamelib.Core.Probability.Pool
import Gamelib.Verification.Balance.Lab

/-! Cards, characters and the state of a `RangeDuel`, the `View` of a player without hidden cards, the exact chances of the rules, and what a lay of cards gives: steps, skills and dice. -/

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
end Gamelib.RangeDuel
