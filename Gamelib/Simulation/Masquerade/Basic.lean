import Gamelib.Core.Decimal
import Gamelib.Simulation.Turns
import Gamelib.AI.Belief
import Gamelib.Verification.Balance.Players

/-! The parts of a game with secret roles: teams, roles, facts about hidden cards, claims, the beliefs of each seat and the table.

A role is data. Names join roles, so a wrong name is a mistake that `Masquerade.issues` finds. A rule that data cannot express is a small function: the effect of a night action, a goal or a phase.
Seats count from zero. Cards in the middle of the table have the numbers after the seats. A `Group` is a set of roles as the bits of a number.

A computer player gets a `View` and never the `State`. A view holds public events, the own card and the own belief, so a decision cannot read a hidden card. Talk is a list of structured claims.
The engine cannot judge a real conversation, a voice, a face or the fun of a game. -/

namespace Gamelib.Masquerade
open Lab

abbrev Group := Nat

/-! ## Facts and worlds -/

/-- A statement about hidden cards. -/
inductive Fact where
  /-- Between `least` and `most` of these seats hold a card of the group. The start of the game counts, or the present cards with `late`. -/
  | count (seats : List Nat) (group : Group) (least : Nat := 1) (most : Nat := 1) (late : Bool := false)
  /-- The cards of these two places changed places. -/
  | moved (a b : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- One possible truth: the first cards, the present cards, all exchanges between them, and the card that each seat believes to have. A player whose card another one took does not know it. -/
structure World where
  start : Array Nat
  now : Array Nat
  thinks : Array Nat
  moves : List (Nat × Nat) := []
  deriving Repr, DecidableEq, Inhabited

def World.of (cards : Array Nat) : World := {start := cards, now := cards, thinks := cards}
def World.first (w : World) (i : Nat) : Nat := w.start.getD i 0
def World.card (w : World) (i : Nat) : Nat := w.now.getD i 0

/-- The card that the seat believes to have. It decides what the player wants. -/
def World.self (w : World) (i : Nat) : Nat := w.thinks.getD i 0

def Fact.holds (w : World) : Fact → Bool
  | .count seats g least most late =>
    let cards := if late then w.now else w.start
    let n := seats.foldl (fun n i => if g.testBit (cards.getD i 0) then n+1 else n) 0
    least ≤ n && n ≤ most
  | .moved a b => w.moves.any fun (x,y) => (x == a && y == b) || (x == b && y == a)

/-- A fact about one seat: it holds a card of the group, or it does not. -/
def Fact.one (seat : Nat) (g : Group) (yes : Bool := true) : Fact := if yes then .count [seat] g else .count [seat] g 0 0

/-- A public statement. `sure` counts from zero to 1000. A speaker with a doubt gives a smaller number. -/
structure Claim where
  by_ : Nat
  fact : Fact
  sure : Nat := 1000
  deriving Repr, DecidableEq, Inhabited

/-- Something that one seat knows or thinks. -/
structure Note where
  fact : Fact
  sure : Nat := 1000
  deriving Repr, DecidableEq, Inhabited

/-! ## Beliefs -/

/-- How a computer player plays. All numbers are percent, except `worlds`, the greatest number of possible worlds that the player keeps in mind. -/
structure Skill where
  name : String := ""
  worlds : Nat := 300
  /-- How strongly claims and votes change the belief. With zero, only hard facts count. -/
  listens : Nat := 100
  /-- Choices by chance. -/
  slips : Nat := 0
  /-- How often a liar gives a false role in a round of talk. -/
  lies : Nat := 50
  /-- How often a player with a plain role tells it. -/
  open_ : Nat := 60
  /-- Votes, approvals and results of teams are evidence, and a liar protects itself before its partners. -/
  reads : Bool := true
  /-- Strong roles hide until they know something or are in danger. -/
  hides : Bool := true
  /-- If `hides` holds, a liar chooses the target of its harmful action by chance in this percent of the nights. Otherwise it takes the seat that looks clean and strong, where a guard waits. -/
  mixes : Nat := 50
  /-- In a bluffing game, how often a player thinks about a claim that is false. -/
  bluffs : Nat := 15
  /-- In a bluffing game, challenge a claim with a smaller chance to be true. -/
  doubts : Nat := 12
  deriving Repr, DecidableEq, Inhabited

namespace Skill
/-- Talks and votes by chance, and uses only what the own role shows. -/
def novice : Skill := {name := "novice", worlds := 120, listens := 0, slips := 35, lies := 20, reads := false, hides := false, bluffs := 45, doubts := 45}
/-- Listens with some doubt and makes some mistakes. -/
def regular : Skill := {name := "regular", worlds := 240, listens := 60, slips := 12, lies := 40, reads := false, bluffs := 35, doubts := 28}
/-- Uses each public event as evidence. -/
def expert : Skill := {name := "expert", worlds := 400, lies := 55}
def all : List Skill := [novice,regular,expert]
end Skill

/-- The belief of one seat: possible worlds with weights. A weight of zero excludes the world. -/
structure Memory where
  skill : Skill := {}
  worlds : Array World := #[]
  weights : Array Nat := #[]
  notes : Array Note := #[]
  /-- The worlds are a sample and not all that are possible. -/
  sampled : Bool := false
  /-- Evidence that no world explained. The mind ignored it. -/
  lost : Nat := 0
  /-- Thousandths of a bit from the own role at the start and from private results. -/
  known : Nat := 0
  learned : Nat := 0
  deriving Inhabited

namespace Memory

/-- The greatest weight. A product of two weights and a likelihood stays small enough for a machine word. -/
def full : Nat := 2^24

/-- The weight for a product `x` of the old weight and the likelihood, if `top` is the greatest product. A possible world keeps a weight above zero. -/
def scale (top x : Nat) : Nat := if x = 0 then 0 else max 1 (x*full/top)

theorem scale_pos (top k l : Nat) : 0 < scale top (k*l) ↔ 0 < k ∧ 0 < l := by
  unfold scale
  split
  · rename_i h; rcases Nat.mul_eq_zero.mp h with h | h <;> simp [h]
  · rename_i h
    have hk : k ≠ 0 := fun e => h (by simp [e])
    have hl : l ≠ 0 := fun e => h (by simp [e])
    omega

/-- Forget excluded worlds if they are more than half of all. This changes no chance. -/
def prune (m : Memory) : Memory :=
  if m.weights.size < 2*m.weights.countP (· = 0) then
    let rows := (m.worlds.zip m.weights).filter (0 < ·.2)
    {m with worlds := rows.map (·.1), weights := rows.map (·.2)}
  else m

/-- Multiply each weight by the likelihood of an observation. If no world explains it, keep the old weights and count it in `lost`. -/
@[specialize] def learn (m : Memory) (like : World → Nat) : Memory :=
  let raw := m.worlds.zipWith (fun w k => if k = 0 then 0 else k*like w) m.weights
  let top := raw.foldl max 0
  if top = 0 then {m with lost := m.lost+1} else prune {m with weights := raw.map (scale top)}

/-- The part of the weight, in thousandths, of the worlds with this property. -/
def share (m : Memory) (p : World → Bool) : Nat :=
  let (yes,all) := (Array.range m.worlds.size).foldl (init := (0,0)) fun (yes,all) i =>
    let k := m.weights.getD i 0
    if k = 0 then (yes,all) else (if p (m.worlds.getD i default) then yes+k else yes,all+k)
  if all = 0 then 0 else 1000*yes/all

/-- Add the weight `k` for each of the last `n` seats whose card is in the group. This loop runs for each world, so it makes no object. -/
private def tally (g : @& Nat) (cards : @& Array Nat) (k : @& Nat) : Nat → Array Nat → Array Nat
  | 0,sums => sums
  | n+1,sums => tally g cards k n (if (g >>> cards.getD n 0) &&& 1 = 0 then sums else sums.modify n (·+k))

/-- For each of the first `n` seats, the chance in thousandths that its card is in the group. -/
def chances (m : Memory) (n : Nat) (g : Group) (late : Bool := false) : Array Nat := Id.run do
  let mut sums := Array.replicate n 0
  let mut all := 0
  for i in [0:m.worlds.size] do
    let k := m.weights.getD i 0
    if k != 0 then
      all := all+k
      let w := m.worlds.getD i default
      let cards := if late then w.now else w.start
      sums := tally g cards k n sums
  return if all = 0 then sums else sums.map (1000*·/all)

/-- The worlds that are still possible, for the tools of `Belief`. -/
def belief (m : Memory) : Belief World := ⟨((m.worlds.zip m.weights).filter (0 < ·.2)).toList.map (·.1)⟩

/-- Keep a private fact. `learned` grows by its surprise: a fact with the chance one half gives one bit. -/
def hear (m : Memory) (note : Note) : Memory :=
  let p := m.share note.fact.holds
  let bits := if note.sure < 1000 || p = 0 || 1000 ≤ p then 0 else (1000*Float.log2 (1000/p.real)).toUInt64.toNat
  let m := m.learn fun w => if note.fact.holds w then 1000 else 1000-min 1000 note.sure
  {m with notes := m.notes.push note, learned := m.learned+bits}

/-- Weaken a likelihood by the skill of the listener. -/
def damp (percent like : Nat) : Nat := if percent ≥ 100 then like else 1000-(1000-min 1000 like)*percent/100
end Memory

/-! ## Night actions -/

/-- What the actor wants. The computer players choose a target with it. -/
inductive Want where
  | harm | help | learn | hinder | mix
  deriving Repr, DecidableEq, Inhabited

/-- One night. An effect changes it. -/
structure Night where
  day : Nat
  alive : Array Bool
  cards : Array Nat
  /-- The card that each seat believes to have. An effect that shows a new card to its owner changes it. -/
  thinks : Array Nat
  marks : Array Int
  moves : List (Nat × Nat) := []
  hits : Array Nat
  saves : Array Nat
  blocked : Array Bool
  /-- Private results with the seat that gets them. -/
  notes : Array (Nat × Fact) := #[]
  deriving Repr, DecidableEq, Inhabited

/-- A night action. Actions with a smaller `order` come first, so a block must come before the actions that it stops. `shows` holds groups of roles for the effect, for example the groups that an
investigation can tell apart. -/
structure Act where
  name : String
  order : Nat
  want : Want
  picks : Nat := 1
  /-- The actor can choose itself. -/
  self : Bool := false
  /-- The targets are cards in the middle and not seats. -/
  middle : Bool := false
  /-- All seats with this action choose together. The first one who is not blocked acts. -/
  joint : Bool := false
  /-- The same target is allowed in two nights in a row. -/
  again : Bool := true
  /-- The actor can choose nobody. -/
  may : Bool := false
  from_ : Nat := 1
  uses : Option Nat := none
  /-- The action moves or changes cards. -/
  moves : Bool := false
  shows : List (List String) := []
  effect : Array Group → Night → Nat → List Nat → Night

namespace Act
/-- The number of the first group with this card, counted from one, or zero. -/
def label (groups : Array Group) (card : Nat) : Nat := match groups.findIdx? (·.testBit card) with | some k => k+1 | none => 0

/-- The fact that shows the group of one place. -/
def reading (groups : Array Group) (place card : Nat) : Fact := match label groups card with
  | 0 => .count [place] (groups.foldl (· ||| ·) 0) 0 0
  | k+1 => .one place (groups.getD k 0)

def strike (name : String := "strike") (order : Nat := 50) (joint : Bool := true) : Act :=
  {name, order, want := .harm, joint, effect := fun _ n _ l => {n with hits := l.foldl (fun h i => h.modify i (·+1)) n.hits}}
def guard (name : String := "guard") (order : Nat := 20) (self again : Bool := false) : Act :=
  {name, order, want := .help, self, again, effect := fun _ n _ l => {n with saves := l.foldl (fun h i => h.modify i (·+1)) n.saves}}
def block (name : String := "block") (order : Nat := 10) : Act :=
  {name, order, want := .hinder, effect := fun _ n _ l => {n with blocked := l.foldl (fun h i => h.setIfInBounds i true) n.blocked}}
/-- Learn which of the groups holds the card of each target. A card outside of all groups shows only that. -/
def look (shows : List (List String)) (name : String := "look") (order : Nat := 30) (picks : Nat := 1) (middle : Bool := false) : Act :=
  {name, order, want := .learn, picks, middle, shows, effect := fun g n me l => {n with notes := l.foldl (fun out i => out.push (me,reading g i (n.cards.getD i 0))) n.notes}}
private def exchange (n : Night) (a b : Nat) : Night :=
  {n with cards := (n.cards.setIfInBounds a (n.cards.getD b 0)).setIfInBounds b (n.cards.getD a 0), moves := (a,b) :: n.moves}
/-- Take the card of the target, give the own one and look at the new card. -/
def rob (name : String := "rob") (order : Nat := 40) : Act :=
  {name, order, want := .learn, moves := true, effect := fun _ n me l => l.foldl (init := n) fun n i =>
    {exchange n me i with thinks := n.thinks.setIfInBounds me (n.cards.getD i 0), notes := (n.notes.push (me,.moved me i)).push (me,.one i (1 <<< n.cards.getD i 0))}}
/-- Exchange the cards of two others and look at none. -/
def mingle (name : String := "mingle") (order : Nat := 45) : Act :=
  {name, order, want := .mix, picks := 2, moves := true, effect := fun _ n me l => match l with | [a,b] => {exchange n a b with notes := n.notes.push (me,.moved a b)} | _ => n}
/-- Exchange the own card for one in the middle and look at none. -/
def dip (name : String := "dip") (order : Nat := 47) : Act :=
  {name, order, want := .mix, middle := true, moves := true, effect := fun _ n me l => l.foldl (init := n) fun n i => {exchange n me i with notes := n.notes.push (me,.moved me i)}}
end Act

/-! ## Roles -/

structure Team where
  name : String
  /-- Players of this team tell the truth about roles and results. -/
  honest : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- `sees` holds groups of roles. At the start, the role learns for each other seat which group holds its card, or that none does. So two roles in one group look the same. -/
structure Role where
  name : String
  team : Nat
  sees : List (List String) := []
  acts : List Act := []
  /-- The role tells the truth. Without a value, the team decides. -/
  honest : Option Bool := none
  /-- The role wants the vote against itself. -/
  courts : Bool := false
  /-- The role can spoil a mission or a decree. Without a value, liars can. -/
  spoils : Option Bool := none
  /-- The number of votes of this role. -/
  ballots : Nat := 1

instance : Inhabited Role := ⟨{name := "", team := 0}⟩

/-- How likely a listener finds the statements of a liar, in thousandths. These numbers belong to the computer players and not to the rules. -/
structure Reading where
  /-- An honest player says something wrong. -/
  error : Nat := 20
  /-- A liar claims some role without a power. All these roles share the number. -/
  plain : Nat := 500
  /-- A liar claims some role with a power. All these roles share the number. -/
  strong : Nat := 400
  /-- A liar accuses its partner, and a liar vouches for a stranger. -/
  betray : Nat := 200
  /-- A liar accuses an honest player or vouches for a partner. -/
  smear : Nat := 550
  /-- A player with a plain role, and a liar, tells no role in the first round of talk. A strong role usually hides, so it has the number 1000. -/
  quiet : Nat := 450
  deriving Repr, DecidableEq, Inhabited

/-- Teams and roles. `foe a b` says that a player with the role `a` wants to remove the role `b`. -/
structure Cast where
  teams : Array Team
  roles : Array Role
  foe : Option (Nat → Nat → Bool) := none
  reading : Reading := {}

namespace Cast
def role (c : Cast) (i : Nat) : Role := c.roles.getD i default
def find? (c : Cast) (name : String) : Option Nat := c.roles.findIdx? (·.name == name)
def group (c : Cast) (names : List String) : Group := names.foldl (fun g n => match c.find? n with | some i => g ||| (1 <<< i) | none => g) 0
def groupOf (c : Cast) (p : Nat → Role → Bool) : Group := (List.range c.roles.size).foldl (fun g i => if p i (c.role i) then g ||| (1 <<< i) else g) 0
def honest (c : Cast) (i : Nat) : Bool := (c.role i).honest.getD (c.teams.getD (c.role i).team default).honest
def spoils (c : Cast) (i : Nat) : Bool := (c.role i).spoils.getD !(c.honest i)
end Cast

/-- A cast with all names replaced by numbers. -/
structure Book where
  cast : Cast
  /-- `sees[a][b]` is the group in which the role `a` sees the role `b`. -/
  sees : Array (Array Nat)
  /-- The role, the action and its groups, in the order of the night. -/
  acts : Array (Nat × Act × Array Group)
  foes : Array Group
  /-- The roles that a role knows as partners from the start. -/
  pals : Array Group
  teams : Array Group
  honest : Group
  spoils : Group
  /-- Honest roles with an action or with knowledge. -/
  strong : Group
  strongs : Nat
  /-- The number of honest roles without a power. -/
  plains : Nat
  /-- Roles that strike at night. -/
  hunters : Group
  courts : Group
  moves : Bool

def Cast.book (c : Cast) : Book :=
  let n := c.roles.size
  let foe := c.foe.getD fun a b => (c.role a).team != (c.role b).team
  let sees := c.roles.map fun r => let g := (r.sees.map c.group).toArray; (Array.range n).map (Act.label g)
  let acts := ((List.range n).flatMap fun i => (c.role i).acts.map fun a => (i,a,(a.shows.map c.group).toArray)).mergeSort fun x y => x.2.1.order ≤ y.2.1.order
  let strong (i : Nat) (r : Role) := c.honest i && (!r.acts.isEmpty || !r.sees.isEmpty)
  {cast := c, sees, acts := acts.toArray
   foes := (Array.range n).map fun a => c.groupOf fun b _ => foe a b
   pals := (Array.range n).map fun a => c.groupOf fun b _ => (sees.getD a #[]).getD b 0 != 0 && (c.role a).team == (c.role b).team
   teams := (Array.range c.teams.size).map fun t => c.groupOf fun _ r => r.team == t
   honest := c.groupOf fun i _ => c.honest i
   spoils := c.groupOf fun i _ => c.spoils i
   strong := c.groupOf strong
   strongs := (List.range n).countP fun i => strong i (c.role i)
   plains := (List.range n).countP fun i => c.honest i && !strong i (c.role i)
   hunters := c.groupOf fun i r => !c.honest i && r.acts.any (·.want == .harm)
   courts := c.groupOf fun _ r => r.courts
   moves := c.roles.any (·.acts.any (·.moves))}

namespace Book
def foe (b : Book) (card : Nat) : Group := b.foes.getD card 0
def pal (b : Book) (card : Nat) : Group := b.pals.getD card 0
def isHonest (b : Book) (card : Nat) : Bool := b.honest.testBit card
def isStrong (b : Book) (card : Nat) : Bool := b.strong.testBit card
/-- The players of all other teams than the first honest one, as an outside observer sees them. -/
def liars (b : Book) : Group := b.cast.groupOf fun i _ => !b.isHonest i
end Book

/-! ## The first worlds of a seat -/

/-- Add all ways to deal the cards to the places from `place` on. `counts` holds the cards that are left. `allowed` tells which card can lie at a place. Stop soon after `cap` worlds. -/
@[specialize] def deals (allowed : Nat → Nat → Bool) (cap : Nat) : Nat → Nat → Array Nat → Array Nat → Array (Array Nat) → Array (Array Nat)
  | 0,_,_,hand,out => out.push hand
  | left+1,place,counts,hand,out => (List.range counts.size).foldl (init := out) fun out c =>
    if cap < out.size || counts.getD c 0 = 0 || !allowed place c then out else
    deals allowed cap left (place+1) (counts.modify c (·-1)) (hand.push c) out

/-- One way to deal the cards by chance. Each place takes one of the cards that it allows. The answer is `none` if no card fits. -/
@[specialize] def dealOne (allowed : Nat → Nat → Bool) (places : Nat) (cards : Array Nat) (dice : Dice) : Option (Array Nat) × Dice := Id.run do
  let mut left := cards
  let mut hand := #[]
  let mut dice := dice
  for place in [0:places] do
    let fit := left.countP (allowed place)
    if fit = 0 then return (none,dice)
    let (k,d) := dice.roll fit
    dice := d
    let mut skip := k
    let mut at_ := 0
    for i in [0:left.size] do
      if allowed place (left.getD i 0) then
        if skip = 0 then
          at_ := i
          break
        skip := skip-1
    hand := hand.push (left.getD at_ 0)
    left := (left.setIfInBounds at_ (left.back?.getD 0)).pop
  return (some hand,dice)

/-- The number of ways to deal these counts of the cards to the seats, if no card lies in the middle. A role that sees groups knows which cards share the seats of each group. -/
def Book.ways (b : Book) (counts : Array Nat) (seat : Option (Nat × Nat)) : Nat :=
  let fact (n : Nat) := (List.range n).foldl (fun x k => x*(k+1)) 1
  let (rest,see) := match seat with
    | none => (counts,#[])
    | some (_,own) => (counts.modify own (·-1),b.sees.getD own #[])
  let groups := ((List.range rest.size).map (see.getD · 0)).eraseDups
  let size (g : Nat) := (List.range rest.size).foldl (fun n c => if see.getD c 0 == g then n+rest.getD c 0 else n) 0
  groups.foldl (fun x g => x*fact (size g)) 1/rest.foldl (fun x n => x*fact n) 1

/-- The worlds before the first action. `seat` is a seat with its card, or `none` for an outside observer who knows only the set of cards. All ways to deal are equally likely. If there are more
than the skill holds, take a sample. A role that sees groups must know the group of each seat, so the call gives `label`, the truth that this role sees at the start. -/
def Book.mind (b : Book) (skill : Skill) (seats : Nat) (cards : Array Nat) (seat : Option (Nat × Nat)) (label : Nat → Nat) (dice : Dice) : Memory × Dice := Id.run do
  let roles := b.cast.roles.size
  -- For each place, the cards that can lie there as the bits of a number.
  let masks : Array Group := (Array.range cards.size).map fun place => match seat with
    | none => 1 <<< roles-1
    | some (me,own) => if place == me then 1 <<< own else if seats ≤ place then 1 <<< roles-1 else
      let see := b.sees.getD own #[]; let l := label place
      (List.range roles).foldl (fun g c => if see.getD c 0 == l then g ||| 1 <<< c else g) 0
  let counts := cards.foldl (fun l c => l.modify c (·+1)) (Array.replicate b.cast.roles.size 0)
  let cap := max 1 skill.worlds
  let known := match seat with
    | none => 0
    | some (me,own) =>
      -- The share of deals with these groups is a product, because each card belongs to one group.
      let rest := counts.modify own (·-1)
      let size (g : Nat) := (List.range rest.size).foldl (fun n c => if (b.sees.getD own #[]).getD c 0 == g then n+rest.getD c 0 else n) 0
      let (bits,_,_) := (List.range seats).foldl (init := ((0 : Float),([] : List Nat),cards.size-1)) fun (bits,used,left) j =>
        if j == me then (bits,used,left) else
        let g := label j
        let free := size g-used.count g
        (bits+Float.log2 (left.real/(max 1 free).real),g :: used,left-1)
      (1000*bits+0.5).toUInt64.toNat
  let exact := if cards.size = seats && cap < b.ways counts seat then none else some (deals (fun p c => (masks.getD p 0).testBit c) cap cards.size 0 counts #[] #[])
  if let some exact := exact.filter (·.size ≤ cap) then
    return ({skill, worlds := exact.map World.of, weights := exact.map fun _ => Memory.full, known},dice)
  let mut out := #[]
  let mut dice := dice
  -- The own seat takes its card first, so no other place can use it.
  let order (place : Nat) := match seat with | some (me,_) => if place == 0 then me else if place ≤ me then place-1 else place | none => place
  let turns := (Array.range cards.size).map fun p => masks.getD (order p) 0
  for _ in [0:cap] do
    let (hand,d) := dealOne (fun p c => (turns.getD p 0).testBit c) cards.size cards dice
    dice := d
    if let some hand := hand then
      out := out.push (World.of ((Array.range hand.size).map fun p => match seat with
        | some (me,_) => hand.getD (if p == me then 0 else if p < me then p+1 else p) 0
        | none => hand.getD p 0))
  return ({skill, worlds := out, weights := out.map fun _ => Memory.full, sampled := true, known},dice)

/-! ## The table -/

/-- What the public learns about a player who leaves. -/
inductive Reveal where
  | role | team | nothing
  deriving Repr, DecidableEq, Inhabited

inductive Cause where
  | vote | night | crew | power
  deriving Repr, DecidableEq, Inhabited

inductive Event where
  | left (seat : Nat) (cause : Cause)
  /-- A claim, if it is true, and the chance in thousandths that an outside observer gave to an honest speaker before and after it. -/
  | said (claim : Claim) (true_ : Bool) (before after : Nat)
  /-- A vote for a seat, with the chance that the voter gave to a foe there and the same chance before the game began. -/
  | voted (by_ : Nat) (for_ : Option Nat) (sure base : Nat)
  /-- A tie among these seats. `solved` is false if the game has no rule for it. -/
  | tied (seats : List Nat) (solved : Bool)
  | team (lead : Nat) (seats : List Nat) (yes : Nat) (passed : Bool)
  | mission (seats : List Nat) (spoiled : Nat) (good : Bool)
  | decree (lead mate : Nat) (good : Bool)
  | named (by_ target : Nat) (right : Bool)
  | acted (by_ : Nat) (act : String) (targets : List Nat) (blocked : Bool)
  | task (by_ : Nat)
  | found (body by_ : Nat)
  | custom (name : String) (seat : Nat)
  deriving Repr, DecidableEq, Inhabited

structure State where
  seats : Nat
  start : Array Nat
  cards : Array Nat
  thinks : Array Nat
  moves : List (Nat × Nat) := []
  alive : Array Bool
  day : Nat := 0
  /-- No more round begins. A goal can decide the game now. -/
  done : Bool := false
  /-- Public counters, for example good and bad missions. -/
  score : Array Nat := #[0,0,0,0]
  /-- Public words that a goal reads, for example a right guess. -/
  flags : List String := []
  /-- One hidden counter for each seat, for rules of a design. -/
  marks : Array Int := #[]
  lead : Nat := 0
  /-- What the public knows about the card of a seat. -/
  shown : Array (Option Group) := #[]
  said : Array Claim := #[]
  /-- Used night actions: seat, action, night and targets. -/
  used : List (Nat × String × Nat × List Nat) := []
  minds : Array Memory := #[]
  /-- An outside observer who knows each public event and no secret. -/
  crowd : Memory := {}
  /-- Open work of each seat, for games with tasks. -/
  work : Array Nat := #[]
  /-- A pile of decrees and the cards that left it. True is a good one. -/
  pile : List Bool := []
  trash : List Bool := []
  pair : List Nat := []
  /-- Seconds since the start, and seconds in which a seat that left could do nothing. -/
  clock : Nat := 0
  idle : Array Nat := #[]
  log : Array (Nat × Nat × Event) := #[]
  dice : Dice
  deriving Inhabited

/-- What one player knows. -/
structure View where
  me : Nat
  /-- The own card at the start, and the card that the player believes to have now. -/
  own : Nat
  side : Nat
  seats : Nat
  places : Nat
  alive : Array Bool
  day : Nat
  score : Array Nat
  lead : Nat
  shown : Array (Option Group)
  said : Array Claim
  mind : Memory
  crowd : Memory
  pair : List Nat
  deriving Inhabited

namespace State
def view (s : State) (i : Nat) : View := {
  me := i, own := s.start.getD i 0, side := s.thinks.getD i 0, seats := s.seats, places := s.start.size, alive := s.alive, day := s.day, score := s.score, lead := s.lead
  shown := s.shown, said := s.said, mind := s.minds.getD i {}, crowd := s.crowd, pair := s.pair}
def here (s : State) (i : Nat) : Bool := s.alive.getD i false
def living (s : State) : List Nat := (List.range s.seats).filter s.here
def card (s : State) (i : Nat) : Nat := s.cards.getD i 0
def world (s : State) : World := {start := s.start, now := s.cards, thinks := s.thinks, moves := s.moves}
def note (s : State) (e : Event) : State := {s with log := s.log.push (s.day,s.clock,e)}
def count (s : State) (g : Group) : Nat := s.living.countP fun i => g.testBit (s.card i)
def roll (s : State) (sides : Nat) : Nat × State := let (k,dice) := s.dice.roll sides; (k,{s with dice})
def gain (s : State) (k : Nat) (n : Nat := 1) : State := {s with score := s.score.modify k (·+n)}

/-- All minds and the outside observer learn from a public event. `soft` evidence counts as much as the listener listens. The seat `but` already knows it. Seats that left still listen. -/
def public_ (s : State) (like : World → Nat) (soft : Bool := false) (but : Option Nat := none) (readers : Bool := false) : State :=
  let one (m : Memory) := if readers && !m.skill.reads then m else if soft then if m.skill.listens = 0 then m else m.learn fun w => Memory.damp m.skill.listens (like w) else m.learn like
  {s with minds := s.minds.mapIdx fun i m => if some i == but then m else one m, crowd := s.crowd.learn fun w => if soft then Memory.damp 80 (like w) else like w}
/-- One seat gets a private note. -/
def tell (s : State) (i : Nat) (n : Note) : State := {s with minds := s.minds.modify i (·.hear n)}
/-- A seat leaves the game. -/
def leave (s : State) (i : Nat) (cause : Cause) : State := if s.here i then {s with alive := s.alive.setIfInBounds i false}.note (.left i cause) else s

theorem leave_keeps (s : State) (i : Nat) (cause : Cause) : (s.leave i cause).cards = s.cards ∧ (s.leave i cause).seats = s.seats := by
  unfold leave; split <;> simp [note]
/-- Show the card of a seat, its team or nothing. A player who strikes at night does not hit a partner, so a hidden card still says something after a night. -/
def expose (s : State) (b : Book) (i : Nat) (reveal : Reveal) (night : Bool := false) : State :=
  let card := s.card i
  let show_ (g : Group) := {s with shown := s.shown.setIfInBounds i (some g)}.public_ fun w => if g.testBit (w.card i) then 1000 else 0
  match reveal with
  | .role => show_ (1 <<< card)
  | .team => show_ (b.teams.getD (b.cast.role card).team 0)
  | .nothing => if night then s.public_ (soft := true) fun w => if b.hunters.testBit (w.card i) then 50 else 1000 else s
end State

/-! ## Phases, goals and games -/

/-- A mistake in the data of a game. -/
inductive Issue where
  | noRole | manyRoles
  | repeated (role : String)
  /-- A role names a role that does not exist. -/
  | unknown (role word : String)
  | badTeam (role : String)
  /-- A table size has no set of roles. -/
  | noSet (seats : Nat)
  /-- A set needs `want` cards and has `have_`. -/
  | badSet (seats want have_ : Nat)
  | strange (seats : Nat) (role : String)
  /-- All cards of a set belong to one team. -/
  | oneTeam (seats : Nat)
  /-- No set holds this role. -/
  | unused (role : String)
  | noGoal | noRounds
  /-- A vote without a rule for a tie. -/
  | noTie (phase : String)
  | phase (name problem : String)
  deriving Repr, DecidableEq, Inhabited

/-- One part of a round. `ghosts` means that seats that left can still act. `faults` finds mistakes for a table size. -/
structure Phase where
  name : String
  run : Book → State → State
  seconds : State → Nat := fun _ => 60
  ghosts : Bool := false
  faults : Book → Nat → List Issue := fun _ _ => []

/-- A goal. The referee sees the whole table. A goal that does not end the game adds winners at the end, such as a role that only wants to stay. -/
structure Goal where
  name : String
  holds : Book → State → Bool
  wins : Book → State → Nat → Bool
  ends : Bool := true

namespace Goal
/-- The players of one team win, also those who left. -/
def team (name : String) (t : Nat) (holds : Book → State → Bool) : Goal := {name, holds, wins := fun b s i => (b.teams.getD t 0).testBit (s.card i)}
/-- No living player has a card of this group. -/
def gone (b : Book) (s : State) (g : Book → Group) : Bool := s.count (g b) == 0
/-- The group is at least as strong as all others together. -/
def parity (b : Book) (s : State) (g : Book → Group) : Bool := let n := s.count (g b); 0 < n && s.living.length ≤ 2*n
def outcome (name : String) (role : String) (holds : Book → State → Nat → Bool) (ends : Bool := false) : Goal :=
  let mine (b : Book) (s : State) (i : Nat) := b.cast.find? role == some (s.card i) && holds b s i
  {name, ends, holds := fun b s => (List.range s.seats).any (mine b s), wins := mine}
end Goal

/-- A game for several table sizes. `opening` runs once and `round` runs again and again, at most `limit` times. The first goal that ends the game counts. -/
structure _root_.Gamelib.Masquerade where
  name : String := ""
  cast : Cast
  sizes : List Nat
  /-- The cards for a table size, with those in the middle. -/
  cards : Nat → List String
  middle : Nat := 0
  opening : List Phase := []
  round : List Phase
  goals : List Goal
  limit : Nat := 20
  /-- Prepare the table after the deal, for example with a pile of decrees. -/
  prepare : Book → State → State := fun _ s => s

end Gamelib.Masquerade
