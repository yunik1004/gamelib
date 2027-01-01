import Gamelib.Simulation.Initiative
import Gamelib.Verification.Balance.Players

/-! The parts of a menu battle between two sides without a board: states, units, skills, kinds of units and the rules of a game.

One idea carries most of the content. A `State` is a buff, an ailment, a passive trait, a guard, a condition of one side or the weather. It can lie on a unit, on a side or on the whole field.
Percentages are whole numbers, and 100 changes nothing. Values, pools and skills are numbers in arrays, and the designer gives them names. -/

namespace Gamelib.PartyBattle
open Lab

/-- The moments at which a state counts down and at which a hook can run. A unit opens and closes its own turn. -/
inductive Moment where
  | opens | closes | round
  | enters | leaves | hurt | falls
  /-- The unit begins to work a skill. `Battle.deed` holds the order. -/
  | uses
  /-- A blow of the unit felled another one. -/
  | fells
  /-- An enemy lowered a stage of the unit. -/
  | lowered
  /-- A stage of the unit rose. -/
  | raised
  /-- The unit got a state. -/
  | got
  /-- `Rules.stops` stopped a skill on the unit. -/
  | stopped
  /-- The own action is over. `Battle.deed` tells what happened. -/
  | acts
  /-- Another unit has used a skill. `Battle.deed` tells what happened. A skill that came by `Act.mimic` does not count. -/
  | watches
  /-- The state ends. -/
  | ends
  deriving Repr, DecidableEq, Inhabited

/-- Who chooses the target of a unit that lost control. Such a unit uses its first skill. -/
inductive Control where
  | own | foes | friends | anyone | self
  deriving Repr, DecidableEq, Inhabited

/-- A buff, an ailment, a trait, a guard, a condition of a side or the weather. -/
structure State where
  name : String
  /-- A unit holds one state of a group. The new one takes the place of the old one, or fails if `replaces` is false. -/
  group : String := ""
  replaces : Bool := true
  /-- It helps its owner. `cure` ends the others, and `strip` ends these. -/
  good : Bool := false
  /-- The other side can see it. -/
  shown : Bool := true
  /-- When it works and counts down: `opens`, `closes` or `round`. A state that a unit takes in its own turn does not count that turn at `closes`.
  On a side or on the field, each state counts at the end of a round. -/
  when : Moment := .closes
  /-- The greatest number of stacks. A state that comes again adds one. -/
  most : Nat := 1
  /-- Each count adds a stack. -/
  grows : Bool := false
  /-- A value and its change in percent for each stack. -/
  values : List (Nat × Int) := []
  /-- Percent of all health that the owner gets. Zero stops each healing. -/
  heals : Int := 100
  /-- Only blows hurt the owner. The counts of states, the ground under a new unit and the recoil of its own skills do nothing. The end of a state still hurts. -/
  unhurt : Bool := false
  /-- Percent of all damage that the owner deals or takes. -/
  deals : Int := 100
  takes : Int := 100
  /-- Percent of the damage with an element or a tag, dealt and taken. -/
  with_ : List (String × Int) := []
  against : List (String × Int) := []
  /-- Chance in percent to lose the turn. Skills with a tag of `except` still work, for example a skill for a sleeper. At 100 percent the unit can choose only those. -/
  skips : Nat := 0
  except : List String := []
  /-- Tags, elements or names of skills that the owner cannot use. -/
  bars : List String := []
  control : Control := .own
  /-- Chance in percent that `control` works in a turn. -/
  strays : Nat := 100
  /-- `pulse`, `enter` and `last` are parts of this number. With 8, a pulse of -1 takes one eighth. -/
  whole : Nat := 100
  /-- Percent of the full health, and a fixed health, for each stack at each count. Negative numbers hurt. -/
  pulse : Int := 0
  flat : Int := 0
  /-- The unit that gave the state gets the lost health. -/
  feeds : Bool := false
  /-- Pools that change at each count. -/
  pools : List (Nat × Int) := []
  /-- Chance in percent to end at each count, apart from the turns. -/
  wears : Nat := 0
  /-- A hit ends it. -/
  wakes : Bool := false
  /-- The other side sees the owner as the last living unit of its bench: name, kind and elements. Use it with `shown := false`. -/
  mimics : Bool := false
  /-- Damage that it takes in place of the owner: a fixed number and percent of the full health. It ends when nothing is left. -/
  soak : Nat := 0
  soakPart : Nat := 0
  /-- What soaks is a figure in front of the owner. It takes the whole blow, also the rest of the blow that breaks it. This damage counts for the user of the skill. No other effect of an enemy on the target
  passes while the figure stands. -/
  doll : Bool := false
  /-- No skill of an enemy works on the owner, unless the skill pierces. -/
  wards : Bool := false
  /-- Nobody can aim at the owner, but skills for all enemies hit it unless `far` is set. -/
  hides : Bool := false
  far : Bool := false
  /-- Enemies with a single target must take an owner of such a state. -/
  draws : Bool := false
  /-- The owner cannot change places or escape. -/
  locks : Bool := false
  /-- It ends when the unit that gave it falls or leaves the field, also on a side or on the field. With `Rules.lapses`, a fall ends it after the end of the round. -/
  bound : Bool := false
  /-- The chance, a part of `Rules.parts`, to act before all orders of the same phase in `Tempo.together`. -/
  first : Nat := 0
  /-- A hit leaves one health. -/
  endures : Bool := false
  /-- The same, but only for a hit on full health. -/
  holds : Bool := false
  /-- The state is gone after `endures` or `holds` has saved the owner. `Act.regain` can bring an inborn one back. -/
  spent : Bool := false
  /-- The owner answers a near skill of an enemy with this skill. -/
  counter : Option String := none
  /-- Names or groups of states that the owner cannot get. -/
  immune : List String := []
  /-- Enemies cannot lower the stages of these values. -/
  firm : List Nat := []
  /-- Percent of each change of a stage. With -100, a rise becomes a fall. -/
  bends : Int := 100
  /-- Skills of enemies for one target with one of these elements or tags go to the owner instead. Players still choose freely, because they may not know the state. -/
  pulls : List String := []
  /-- The skills of the owner do not feel the states of the target with these names or groups. This holds for `takes` and `against`. -/
  ignores : List String := []
  /-- Skills of enemies with one of these elements or tags work on their user instead, with the values of the user. What such a skill does to the side of the owner, it does to the side of the user. -/
  mirrors : List String := []
  /-- Blows from and at the owner do not feel the stages of the other unit. -/
  unmoved : Bool := false
  /-- It belongs to the place. When the unit leaves or falls, the next unit that comes to its side gets it. It counts down while the place is free. -/
  remains : Bool := false
  /-- On a side or on the field, it does not work on the unit that gave it. -/
  apart : Bool := false
  /-- Units of these kinds do not feel the pulse and `enter`. -/
  spares : List String := []
  /-- Percent of the full health for each unit that enters under this state. -/
  enter : Int := 0
  /-- The same for two stacks, for three stacks and so on. A missing number is the one before it. -/
  layers : List Int := []
  /-- The element of the damage by `enter`. Its factor against the unit counts. -/
  sharp : String := ""
  /-- The health in percent and as a number at the end of the state. -/
  last : Int := 0
  lastFlat : Int := 0
  /-- A unit that falls stands up with this part of its health, and the state ends. -/
  raises : Nat := 0
  /-- It ends the preparation of a skill. -/
  breaks : Bool := false
  /-- Pools that are full again when the state ends. -/
  refills : List Nat := []
  /-- It stays on a unit that changes places. -/
  sticky : Bool := false
  /-- It stays after the battle. -/
  carries : Bool := false
  deriving Repr, BEq, Inhabited

/-- A state with its rest. Without `left` it does not end by itself. -/
structure Active where
  state : State
  left : Option Nat := none
  stacks : Nat := 1
  soak : Nat := 0
  /-- The unit that gave it. -/
  by_ : Nat := 0
  fresh : Bool := false
  /-- A trait or a piece of equipment. It stays when the unit changes places, falls or ends the battle, and `cure` does not end it. -/
  innate : Bool := false
  /-- The other side knows it although `State.shown` is false, because it has worked. -/
  known : Bool := false
  deriving Repr, BEq, Inhabited

/-- Where a state lies. -/
inductive Place where
  | unit (i : Nat) | side (s : Nat) | field
  deriving Repr, DecidableEq, Inhabited

/-- A skill that goes on: the skill, the target, the boost and the turns that are left. During `windup` nothing happens yet. -/
structure Busy where
  skill : Nat
  target : Nat
  boost : Nat := 0
  left : Nat
  windup : Bool
  deriving Repr, BEq, Inhabited

/-- What a unit was before it copied another one. -/
structure Self where
  kinds : List String
  resists : List (String × Int)
  values : Array Int
  skills : Array Nat
  uses : Array Nat
  cool : Array Nat
  deriving Repr, Inhabited

/-- One unit. The first side has the number zero. -/
structure Fighter where
  name : String
  side : Nat := 0
  /-- Its number in `Rules.kinds`. -/
  kind : Nat := 0
  level : Nat := 1
  exp : Nat := 0
  /-- Its elements or families. -/
  kinds : List String := []
  /-- Percent of the damage of an element. Zero is no damage, and a negative number heals. -/
  resists : List (String × Int) := []
  values : Array Int := #[]
  most : Nat
  health : Nat
  pools : Array Nat := #[]
  caps : Array Nat := #[]
  /-- Numbers in `Rules.skills`. The first one is the usual attack. -/
  skills : Array Nat := #[]
  /-- The uses that are left and the turns until the next use, in the order of `skills`. -/
  uses : Array Nat := #[]
  cool : Array Nat := #[]
  states : List Active := []
  stages : Array Int := #[]
  /-- Row zero stands in front. -/
  row : Nat := 0
  /-- It stands on the field and not on the bench. A unit on the bench can enter from the round `arrives` on. -/
  here : Bool := true
  arrives : Nat := 0
  /-- A side loses when no unit with this mark lives. -/
  vital : Bool := true
  /-- The fall is complete. -/
  down : Bool := false
  /-- It left the battle for good. -/
  gone : Bool := false
  /-- The other side has seen it. -/
  met : Bool := false
  /-- The time of the next turn on a timeline. -/
  clock : Nat := 0
  busy : Option Busy := none
  /-- The own form while the unit is a copy. It comes back when the unit leaves the field, falls or ends the battle. -/
  self : Option Self := none
  /-- Own traits that are away until the unit leaves the field, and the names of the traits that it has instead. -/
  aside : List Active := []
  guests : List String := []
  /-- The own elements and resistances while `Act.retype` works. -/
  born : Option (List String × List (String × Int)) := none
  /-- Traits and things that a hook used up, the last one first. -/
  spent : List Active := []
  /-- The last skill and how often it came in a row. -/
  last : Option Nat := none
  streak : Nat := 0
  /-- The target of the last skill. -/
  aimed : Nat := 0
  /-- Own turns in this battle, extra actions in this turn and phases that are over. -/
  turns : Nat := 0
  extra : Nat := 0
  /-- Own turns since it came onto the field, with the present one. -/
  stay : Nat := 0
  phase : Nat := 0
  /-- The first round in which it chooses for itself. A unit that comes by an order chooses from the next round on. -/
  came : Nat := 1
  /-- Skills that it has shown. -/
  seen : List Nat := []
  /-- In a view: the elements whose effect the player knows. `none` hides nothing. -/
  veil : Option (List String) := none
  /-- The damage of all blows that the unit gave and got, and the damage that the other side would expect with the mean of its own values for this unit. -/
  gave : Nat × Nat := (0,0)
  got : Nat × Nat := (0,0)
  /-- In a view with hidden values: percent of the damage that the unit gives and gets, learned from these blows. -/
  might : Nat := 100
  tough : Nat := 100
  /-- Damage since the end of the own last turn. -/
  took : Nat := 0
  /-- The last action of an enemy that hurt it: the round, the skill and the damage of all its blows. -/
  struck : Nat × Nat × Nat := (0,0,0)
  dealt : Nat := 0
  taken : Nat := 0
  mended : Nat := 0
  deriving Repr, Inhabited

@[inline] def Fighter.alive (u : Fighter) : Bool := 0 < u.health && !u.gone
@[inline] def Fighter.active (u : Fighter) : Bool := u.here && u.alive
def Fighter.lose (u : Fighter) (n : Nat) : Fighter := {u with health := u.health-n}
def Fighter.gain (u : Fighter) (n : Nat) : Fighter := {u with health := min u.most (u.health+n)}
/-- End a copy, and take the own traits back. -/
def Fighter.restore (u : Fighter) : Fighter :=
  let u := if u.aside.isEmpty && u.guests.isEmpty then u else {u with states := u.states.filter (fun a => !u.guests.contains a.state.name) ++ u.aside,aside := [],guests := []}
  let u := match u.born with | some (kinds,resists) => {u with kinds,resists,born := none} | none => u
  match u.self with
  | some x => {u with self := none,kinds := x.kinds,resists := x.resists,values := x.values,skills := x.skills,uses := x.uses,cool := x.cool}
  | none => u
def Fighter.share (u : Fighter) : Nat := 100*u.health/max 1 u.most
def Fighter.pool (u : Fighter) (p : Nat) : Nat := u.pools.getD p 0
/-- Change a pool between zero and its cap. -/
def Fighter.pour (u : Fighter) (p : Nat) (n : Int) : Fighter := {u with pools := u.pools.modify p fun x => min (u.caps.getD p 0) ((x:Int)+n).toNat}
def Fighter.has (u : Fighter) (state : String) : Bool := u.states.any (·.state.name == state)
theorem Fighter.gain_le (u : Fighter) (n : Nat) : (u.gain n).health ≤ u.most := Nat.min_le_left ..
theorem Fighter.lose_le (u : Fighter) (n : Nat) : (u.lose n).health ≤ u.health := Nat.sub_le ..

/-- What a side shares. `slots` is the number of living units on the field. -/
structure Side where
  slots : Nat := 4
  states : List Active := []
  /-- States with `State.remains` of units that left, for the next units that come. -/
  left : List (List Active) := []
  /-- Items: the number of the skill and the stock. -/
  bag : Array (Nat × Nat) := #[]
  /-- The numbers of the forms that its units took. -/
  forms : List Nat := []
  deriving Repr, Inhabited

/-- What a unit does in its turn. An item is a skill that takes its cost from the bag of the side. -/
inductive Order where
  | pass
  | use (skill target : Nat) (boost : Nat := 0)
  | item (skill target : Nat)
  | swap (unit : Nat)
  /-- Take a form of `Rules.forms`, and use a skill in the same turn. In `Tempo.together`, all forms come before the first action. -/
  | shift (form skill target : Nat)
  | flee
  deriving Repr, BEq, DecidableEq, Inhabited

/-- What one action did. The numbers count blows. `fresh` counts the weak and critical blows on units that did not have a state of `Rules.onWeak` yet. -/
structure Deed where
  user : Nat := 0
  order : Order := .pass
  hit : Nat := 0
  weak : Nat := 0
  fresh : Nat := 0
  critical : Nat := 0
  missed : Nat := 0
  /-- Blows without effect: a ward, an element without damage, or an element that heals. -/
  nulled : Nat := 0
  damage : Nat := 0
  healed : Nat := 0
  /-- The targets of near skills, for answers. -/
  near : List Nat := []
  /-- The skill works on more than one unit. -/
  wide : Bool := false
  /-- The skill came by `Act.mimic`. -/
  echo : Bool := false
  /-- The skill came by `Act.redo`. -/
  redone : Bool := false
  deriving Repr, Inhabited

/-- The actions of a side in one phase: whole ones and half ones. -/
structure Icons where
  whole : Nat := 0
  half : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- The usual rule: a weakness, a critical blow or a pass costs a half, a miss or a blow without effect costs two, and everything else costs one. Half ones go first. -/
def Icons.spend (c : Icons) (d : Deed) : Icons :=
  let one (c : Icons) : Icons := if 0 < c.half then {c with half := c.half-1} else {c with whole := c.whole-1}
  if 0 < d.missed+d.nulled then one (one c)
  else if 0 < d.weak+d.critical || d.order == .pass then (if 0 < c.whole then ⟨c.whole-1,c.half+1⟩ else one c)
  else one c

/-- A turn that waits: its unit and its order if the unit has chosen already. -/
structure Entry where
  unit : Nat
  order : Option Order := none
  extra : Bool := false
  /-- `State.first` worked. -/
  soon : Bool := false
  /-- `Act.hurry` moved the turn: `false` to the front, `true` to the end. -/
  moved : Option Bool := none
  /-- The skill came by `Act.mimic`: the unit need not know it and pays nothing. -/
  echo : Bool := false
  /-- The skill came by `Act.redo`. -/
  redone : Bool := false
  deriving Repr, Inhabited

inductive Ending where
  | won (side : Nat)
  | fled (side : Nat)
  | draw
  /-- The limit of rounds came first. -/
  | stopped
  deriving Repr, DecidableEq, Inhabited

/-- What one skill did for one side. -/
structure Count where
  uses : Nat := 0
  damage : Nat := 0
  healed : Nat := 0
  felled : Nat := 0
  weak : Nat := 0
  missed : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Effects that wait because a hook asked for them: the number of the hook, the owner of the state and the target. -/
structure Reaction where
  hook : Nat
  owner : Nat
  target : Nat
  deriving Repr, Inhabited

structure Battle where
  units : Array Fighter
  sides : Array Side := #[{},{}]
  field : List Active := []
  /-- The dice of the battle. A view does not hold them. -/
  dice : Dice
  /-- The dice of the players. -/
  mind : Dice := .ofSeed 0
  round : Nat := 1
  /-- The first round has begun. -/
  begun : Bool := false
  /-- Turns of all units, without extra actions. -/
  acts : Nat := 0
  /-- The time on a timeline. -/
  now : Nat := 0
  queue : List Entry := []
  /-- The orders of this round that are chosen already, and in `Tempo.together` they stand in the order of the turns from then on. A view holds only the own ones. -/
  told : List (Nat × Order) := []
  choosing : Bool := false
  /-- The side that acts, its icons and the last unit of each side, for `Tempo.sides`. The first round begins with the other side than `phase`. -/
  phase : Nat := 1
  icons : Icons := {}
  cursor : Array Nat := #[1000,1000]
  deed : Deed := {}
  /-- Effects of hooks that come after the running effect. -/
  waiting : List Reaction := []
  /-- Units that went to the bench by `Act.retreat` and that nobody has replaced yet. -/
  vacant : List Nat := []
  result : Option Ending := none
  /-- Side, name of the unit and element whose effect the side has seen. -/
  known : List (Nat × String × String) := []
  /-- The counts of the first side and then those of the second side. -/
  counts : Array Count := #[]
  /-- Damage of states. -/
  pulses : List (String × Nat) := []
  /-- Round, fallen unit and the source, the last one first. -/
  falls : List (Nat × Nat × String) := []
  /-- Turns that states took from each side. -/
  idle : Array Nat := #[0,0]
  /-- Orders against the rules. The unit lost its turn. -/
  refused : Nat := 0
  /-- The lead of the first side in health percent at the end of each round. -/
  leads : Array Int := #[]
  /-- This is the thought of a player. -/
  dream : Bool := false
  /-- Keep the orders. -/
  keep : Bool := false
  log : List (Nat × Nat × Order) := []
  deriving Inhabited

namespace Battle
variable (b : Battle)
@[inline] def unit (i : Nat) : Fighter := b.units.getD i default
@[inline] def side (s : Nat) : Side := b.sides.getD s default
@[inline] def change (i : Nat) (f : Fighter → Fighter) : Battle := {b with units := b.units.modify i f}
/-- The numbers of the units on the field that live. -/
@[inline] def active (p : Fighter → Bool := fun _ => true) : List Nat :=
  let rec @[specialize] go (p : Fighter → Bool) : Nat → List Nat → List Nat
    | 0,out => out
    | k+1,out => go p k (if (b.unit k).active && p (b.unit k) then k :: out else out)
  go p b.units.size []
def friends (i : Nat) : List Nat := let s := (b.unit i).side; b.active (·.side == s)
def foes (i : Nat) : List Nat := let s := (b.unit i).side; b.active (·.side != s)
/-- Living units of a side that can enter now. -/
def bench (s : Nat) : List Nat := (List.range b.units.size).filter fun i => let u := b.unit i; u.side == s && u.alive && !u.here && u.arrives ≤ b.round
/-- Go through the states that work on a unit: its own ones, those of its side and those of the field. -/
@[inline] def over {A : Type} (i : Nat) (init : A) (f : A → Active → A) : A :=
  let u := b.unit i
  let g (x : A) (a : Active) : A := if a.state.apart && a.by_ = i then x else f x a
  b.field.foldl g ((b.side u.side).states.foldl g (u.states.foldl f init))
def any (i : Nat) (p : State → Bool) : Bool :=
  let u := b.unit i
  let q (a : Active) : Bool := p a.state && !(a.state.apart && a.by_ = i)
  u.states.any (p ·.state) || (b.side u.side).states.any q || b.field.any q
def statesAt : Place → List Active | .unit i => (b.unit i).states | .side s => (b.side s).states | .field => b.field
def editAt (f : List Active → List Active) : Place → Battle
  | .unit i => b.change i fun u => {u with states := f u.states}
  | .side s => {b with sides := b.sides.modify s fun x => {x with states := f x.states}}
  | .field => {b with field := f b.field}
/-- The health of a side in percent of its full health, with the bench. -/
def share (s : Nat) : Int :=
  let (h,m) := b.units.foldl (init := (0,0)) fun (h,m) u => if u.side == s && !u.gone then (h+u.health,m+u.most) else (h,m)
  (100*h/max 1 m : Nat)
def roll (n : Nat) : Nat × Battle := let (k,dice) := b.dice.roll n; (k,{b with dice})
/-- True in `n` of `whole` cases. Sure results take no roll. -/
def odds (n whole : Nat) : Bool × Battle := if whole ≤ n then (true,b) else if n = 0 then (false,b) else let (r,dice) := b.dice.roll whole; (r < n,{b with dice})
/-- True in `percent` of 100 cases. -/
def luck (percent : Nat) : Bool × Battle := b.odds percent 100
end Battle

/-! ## Skills -/

/-- The usual condition. The defaults of all rules are definitions of this library, because a function that is written in a test file runs in the interpreter and is much slower. -/
def always (_ : Battle) (_ : Nat) : Bool := true

/-- Whom a skill can take as its target. -/
inductive Aim where
  | foe | foes
  /-- This many blows, each on an enemy by chance. -/
  | random (times : Nat)
  | self | friend | other | friends
  /-- A fallen friend. -/
  | fallen
  /-- A living friend on the bench who can enter. -/
  | reserve
  /-- Everybody else on the field. -/
  | everyone
  deriving Repr, DecidableEq, Inhabited
def Aim.hostile : Aim → Bool | .foe | .foes | .random _ | .everyone => true | _ => false
/-- The player chooses one target. -/
def Aim.single : Aim → Bool | .foe | .friend | .other | .fallen | .reserve => true | _ => false

/-- What an effect works on. `ours` and `theirs` are the sides: a state lies on the side itself, and all other acts work on each unit of it. -/
inductive Spot where
  | target | user | ours | theirs | field
  deriving Repr, DecidableEq, Inhabited

/-- What `Act.restage` does with all stages. -/
inductive Restage where
  /-- The stages of the target go back to zero. -/
  | clear
  /-- The stages of the target change their sign. -/
  | flip
  /-- The user gets the stages of the target, and the target keeps them. -/
  | copy
  /-- The user and the target exchange their stages. -/
  | swap
  /-- The user takes the stages above zero from the target and adds them to its own ones. -/
  | steal
  deriving Repr, DecidableEq, Inhabited

inductive Act where
  /-- Damage by the rule `amount`, in `blows` blows and up to `more` further ones. -/
  | harm (power : Nat) (blows : Nat := 1) (more : Nat := 0)
  /-- Damage in a number of blows that chance takes from the list. A number that stands there twice comes twice as often. -/
  | flurry (power : Nat) (blows : List Nat)
  /-- Health by the rule `mend`. -/
  | heal (power : Nat)
  /-- Percent of the full health. A negative number hurts. With `whole` it is a part of that number, so `part 1 3` is one third. -/
  | part (percent : Int) (whole : Nat := 100)
  /-- Percent of the damage of this action as health, or with `whole` a part of that number. A negative number is a recoil. -/
  | share (percent : Int) (whole : Nat := 100)
  /-- Stand up with this part of the health. -/
  | raise (percent : Nat)
  /-- Give a state for `turns` turns and up to `more` further ones. Zero turns do not end. -/
  | give (state : State) (turns : Nat) (more : Nat := 0)
  /-- End states with these names or groups. An empty list ends all that do not help. -/
  | cure (names : List String := [])
  /-- End the states that help. -/
  | strip
  /-- End states of a side or of the field with these names or groups. An empty list ends all. Use `Spot.ours`, `Spot.theirs` or `Spot.field`. On a unit it means the side of the unit. -/
  | lift (names : List String := [])
  /-- Both sides exchange their states with these names or groups. An empty list means all. -/
  | exchange (names : List String := [])
  /-- Move the stage of a value. -/
  | stage (value : Nat) (n : Int)
  /-- Change all stages at once. No state of the target stops it, and it runs no hook. -/
  | restage (how : Restage)
  | pool (pool : Nat) (n : Int)
  /-- Move the next turn on a timeline by percent of a usual wait. A negative number brings it nearer. -/
  | delay (percent : Int)
  /-- Send the target to the bench. A unit by chance takes its place. -/
  | expel
  /-- The user leaves, and the target comes from the bench. With `keeps` it gets the stages of the user and its states that end by themselves. Use `Aim.reserve`. -/
  | trade (keeps : Bool := false)
  /-- The user becomes the target: elements, values, stages and skills, each with at most `uses` uses if the skill counts them. The health stays. -/
  | copy (uses : Nat := 5)
  /-- Give a state that also closes the last skill of the target. It fails if the target has not used a skill. -/
  | seal (state : State) (turns : Nat)
  /-- The target repeats its last skill for this number of turns. It fails if the target has not used a skill or is busy. -/
  | encore (turns : Nat)
  /-- The turn of the target comes next in this round, or last with `late`. It fails if the target has no turn left in this round. -/
  | hurry (late : Bool := false)
  /-- The target uses its last skill once more at once, on the same target and at its usual cost. It fails if the target has not used a skill or is busy, and in a skill that came by `redo` or `mimic`. -/
  | redo
  /-- The user works the last skill of the target at once and without costs, at the same target if it can. It fails if the target has not used a skill or if the user is busy, and in a skill that came by `redo` or `mimic`. -/
  | mimic
  /-- Other elements until the unit leaves the field, and other resistances if the list is given. -/
  | retype (kinds : List String) (resists : Option (List (String × Int)) := none)
  /-- Stand in this row. -/
  | row (n : Nat)
  /-- A unit of this kind joins the side of the user. -/
  | summon (kind : String) (level : Nat)
  /-- The unit goes to the bench after the action, and its player chooses who takes the place. It fails without a reserve. -/
  | retreat
  /-- Become this kind for the rest of the battle: elements, values, resistances and traits. A new trait takes the place of an old one of the same group. The skills stay. -/
  | become (kind : String)
  /-- The traits with these names or groups do not work until the unit leaves the field. -/
  | hush (names : List String)
  /-- The user and the target exchange the traits of this group until they leave the field, or for good with `lasts`. -/
  | barter (group : String) (lasts : Bool := false)
  /-- The unit has this trait in place of its own one of the same group until it leaves the field. -/
  | imbue (state : State)
  /-- The unit gets back the last thing of this group that `Hook.spends` used up. It fails if the unit has another one. -/
  | regain (group : String)
  /-- The target loses the traits of this group for good, for example what it carries. With `takes`, the user gets them if it has none of this group. -/
  | rob (group : String) (takes : Bool := false)
  | flee
  | fall
  /-- Your own effect: the battle, the user and the target. It cannot be printed or compared. -/
  | run (f : Battle → Nat → Nat → Battle)
  deriving Inhabited

/-- An act with its place and its chance in percent. A miss ends all effects of the skill on that target. -/
structure Effect where
  act : Act
  on : Spot := .target
  chance : Nat := 100
  /-- An effect that is not on the target works also if the skill reaches nobody, for example the price of a wild charge. -/
  anyway : Bool := false
  deriving Inhabited

instance : Coe Act Effect := ⟨fun act => {act}⟩

structure Skill where
  name : String
  aim : Aim := .foe
  effects : List Effect
  element : String := ""
  /-- Words for `State.bars`, `State.with_` and your own rules, such as "magic". -/
  tags : List String := []
  /-- The value of the user and the value of the target for `Blow.usual`. -/
  by_ : Nat × Nat := (0,1)
  /-- Pools and what the skill takes from them. -/
  costs : List (Nat × Nat) := []
  /-- The chance to hit in percent. -/
  sure : Nat := 100
  /-- The power of a blow if it depends on the battle, for example on the health of the user: the battle, the user and the target. The power of the effect does not count then. -/
  force : Option (Battle → Nat → Nat → Nat) := none
  /-- The damage itself, for example half of the health. An element without effect stops it, and nothing else changes it. -/
  exact : Option (Battle → Nat → Nat → Nat) := none
  critical : Nat := 0
  /-- Higher numbers act first in a round with chosen orders. -/
  priority : Int := 0
  /-- The wait after this skill on a timeline, in percent of a usual turn. -/
  delay : Nat := 100
  /-- Own turns for which the skill rests after a use, and uses in one battle or, with `Rules.lasting`, in a journey. Zero uses are free. -/
  cool : Nat := 0
  uses : Nat := 0
  /-- Turns of preparation before the effect, a state during them, and their wait on a timeline. -/
  windup : Nat := 0
  shelter : Option State := none
  charge : Nat := 100
  /-- The skill repeats for this number of turns in total, plus up to the second number. -/
  lasts : Nat × Nat := (1,0)
  /-- It reaches only the front row that still stands, and units answer it. -/
  near : Bool := false
  pierces : Bool := false
  /-- An item: it needs a stock in the bag and no knowledge. -/
  item : Bool := false
  /-- Players can use it between battles. -/
  outside : Bool := false
  /-- The skill becomes one of these skills by chance, for example any own skill of a sleeper, or the last skill of an enemy. The new skill works at once without its costs and its preparation. It takes the
  same target if it can, and else one by chance. Skills that call others are left out. -/
  calls : Option (Battle → Nat → List Nat) := none
  /-- A further condition: the battle and the user. -/
  needs : Battle → Nat → Bool := always

instance : Inhabited Skill := ⟨{name := "", effects := []}⟩

/-! ## Kinds of units -/

/-- How a script chooses among the legal targets. `weakest` and `strongest` compare the health points and not the percents. -/
inductive Pick where | chance | weakest | strongest | best
  deriving Repr, DecidableEq, Inhabited

/-- One line of the script of an enemy. Among the lines whose condition holds, the weights decide. -/
structure Habit where
  skill : String
  weight : Nat := 1
  pick : Pick := .chance
  when : Battle → Nat → Bool := always
instance : Inhabited Habit := ⟨{skill := ""}⟩

/-- Effects that happen once when the health falls to this percent. With `holds`, no hit goes through the border. List the highest border first. -/
structure Phase where
  below : Nat
  effects : List Effect
  holds : Bool := false
  deriving Inhabited

/-- A class, a species or an enemy. A value at a level is the base and one hundredth of the gain for each level after the first. -/
structure Kind where
  name : String
  kinds : List String := []
  health : Nat
  healthGain : Nat := 0
  values : Array Int
  gains : Array Int := #[]
  caps : Array Nat := #[]
  capGains : Array Nat := #[]
  /-- The level and the name of each skill. The first one is the usual attack. -/
  skills : List (Nat × String)
  resists : List (String × Int) := []
  traits : List State := []
  row : Nat := 0
  habits : List Habit := []
  phases : List Phase := []
  /-- Experience for the winners. -/
  prize : Nat := 0
  vital : Bool := true
  deriving Inhabited

/-! ## Rules -/

/-- A number that a unit spends, such as mana, rage, boost points or the gauge of a boss. -/
structure Pool where
  name : String
  /-- The number at the start of a battle. `none` means full. -/
  start : Option Nat := none
  /-- The change at the end of each own turn. -/
  turn : Int := 0
  /-- Points for damage of the full health of the target or of the own full health. -/
  dealt : Nat := 0
  taken : Nat := 0
  /-- It goes on into the next battle. -/
  carries : Bool := false
  deriving Repr, Inhabited

inductive Tempo where
  /-- All units choose at the start of a round. Then they act by the rank of the order and by speed. -/
  | together
  /-- The units act by speed, and each one chooses in its turn. -/
  | inTurn
  /-- One side after the other. The units share icons, one for each living unit and `more`. -/
  | sides (more : Nat := 0)
  /-- The unit with the least time acts. This is the length of a round in time. A usual turn waits `100000/speed`. -/
  | timeline (round : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- One blow for the rules: the values with all states and stages, and the skill with its boost. -/
structure Blow where
  battle : Battle
  user : Nat
  target : Nat
  skill : Skill
  power : Nat
  critical : Bool := false
  mine : Nat → Int
  theirs : Nat → Int
  /-- The skill works on more than one unit. -/
  wide : Bool := false

/-- One point for a blow with a weakness. -/
def onlyWeak (_ : Blow) (f : Int) : Nat := if 100 < f then 1 else 0
/-- A pool that hits empty. When it is empty, the unit gets the state. Refill it with `State.refills`. -/
structure Gauge where
  pool : Nat
  /-- Points for a blow with its element factor in percent. -/
  loses : Blow → Int → Nat := onlyWeak
  state : State
  turns : Nat

/-- Points that make a skill stronger. `change` gives the skill with this number of points. -/
structure Boost where
  pool : Nat
  most : Nat
  change : Skill → Nat → Skill

/-- The usual hook function changes nothing. -/
def unchanged (b : Battle) (_ : Place) (_ : Active) : Battle := b
def whenever (_ : Battle) (_ : Place) (_ : Active) : Bool := true
/-- A reaction of a state at a moment. A hook gets the place of the state, or `.unit i` at the moments of the unit `i`. -/
structure Hook where
  state : String
  on : Moment
  /-- Your own function. It works at once. -/
  run : Battle → Place → Active → Battle := unchanged
  /-- Effects of the owner. They come after the running skill or count. The target is the unit that acts, or the owner itself if nobody else acts. -/
  does : List Effect := []
  /-- The condition for `does`. `Battle.deed` tells what happens now. -/
  when_ : Battle → Place → Active → Bool := whenever
  /-- The state ends when `does` begins. Use it for a thing that a unit carries once. -/
  spends : Bool := false
  /-- The effects belong to the unit that gave the state, and the owner is their target. The giver need not live or stand on the field. Use it for a blow that comes later. -/
  giver : Bool := false
  /-- The effects have the element, the tags and the values of this skill. -/
  like : Option String := none

/-- A stronger or other form that a unit takes with its order. -/
structure Form where
  name : String
  /-- How many units of a side can take it in one battle. -/
  uses : Nat := 1
  able : Battle → Nat → Bool := always
  /-- The new kind of the unit. `none` keeps the kind. -/
  into : Fighter → Option String := fun _ => none
  /-- Your own change after that, for example another element. -/
  run : Battle → Nat → Battle := fun b _ => b
instance : Inhabited Form := ⟨{name := ""}⟩

/-- What the player sees of the other side. A hidden effect of an element becomes known with the first blow. A hidden value counts as the mean of the own side, and the damage of real blows corrects the
result. -/
structure Shown where
  factors : Bool := false
  health : Bool := true
  values : Bool := false
  pools : Bool := true
  /-- All skills, and not only those that the unit has used and its first one. -/
  skills : Bool := false
  bench : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace Usual
def factor (e : String) (u : Fighter) : Int := (u.resists.lookup e).getD 100
/-- One half more for each stage up, and the matching part for each stage down. -/
def stage (_ : Nat) (n : Int) : Int := if 0 ≤ n then 100+50*n else 200*100/(200-100*n)
def sure (h : Blow) : Nat := h.skill.sure
def critical (h : Blow) : Nat := h.skill.critical
def refuses (_ : Fighter) (_ : State) : Bool := false
def again (_ : Battle) (_ : Deed) : Bool := false
def windup (_ : Battle) (_ : Nat) (s : Skill) : Nat := s.windup
def recast (_ : Battle) (_ : Nat) (s : Skill) : Skill := s
def drain (_ : Battle) (_ _ : Nat) (_ : Skill) : Nat := 1
def phase (_ : Battle) (_ : Nat) (_ : Order) : Option Nat := none
def flee (_ : Battle) (_ : Nat) : Option Nat := none
def both (_ : Battle) : Option Nat := none
def stops (_ : Battle) (_ _ : Nat) (_ : Skill) : Option String := none
def likely (_ : Battle) (_ _ : Nat) (_ : Skill) (e : Effect) : Nat := e.chance
def haste (_ : Battle) (_ : Nat) (n : Int) : Int := n
def turns (_ : Battle) (_ : Nat) (_ : State) (n : Nat) : Nat := n
def slips (_ : Battle) (_ : Nat) : Bool := false
end Usual
/-- The power itself. -/
def Blow.plain (h : Blow) : Int := h.power
/-- The power times the value `a` of the user over the value `d` of the target. -/
def Blow.ratio (a d : Nat) (h : Blow) : Int := h.power*h.mine a/max 1 (h.theirs d)
/-- `ratio` with the two values that the skill names. Use it if some skills use other values than the rest. -/
def Blow.usual (h : Blow) : Int := h.ratio h.skill.by_.1 h.skill.by_.2
/-- The power in percent of the value `a` minus the value `d` of the target, and at least one. -/
def Blow.minus (a d : Nat) (h : Blow) : Int := max 1 (h.power*h.mine a/100-h.theirs d)
/-- The power in percent of the value `a`, for healing. -/
def Blow.scaled (a : Nat) (h : Blow) : Int := h.power*h.mine a/100

structure Rules where
  /-- Names of the values, and the value that gives the speed. -/
  values : Array String
  speed : Nat := 0
  pools : Array Pool := #[]
  skills : Array Skill
  kinds : Array Kind := #[]
  tempo : Tempo := .inTurn
  /-- The damage before elements, states and luck, for example `Blow.ratio 0 1`. The players call it very often. -/
  amount : Blow → Int
  /-- The chances of `sure`, `critical` and `State.first` are parts of this number. -/
  parts : Nat := 100
  mend : Blow → Int := Blow.plain
  /-- Percent of the damage of a skill that works on more than one unit. -/
  spread : Int := 100
  /-- Percent for an element against a unit. -/
  factor : String → Fighter → Int := Usual.factor
  /-- Percent for a stage of a value. -/
  stage : Nat → Int → Int := Usual.stage
  stages : Int := 6
  sure : Blow → Nat := Usual.sure
  critical : Blow → Nat := Usual.critical
  /-- Percent of a critical blow. -/
  criticals : Int := 150
  /-- The least and the greatest luck, as parts of `luckOf`. -/
  luck : Nat × Nat := (100,100)
  luckOf : Nat := 100
  /-- A unit cannot get a state, for example because of its kind. -/
  refuses : Fighter → State → Bool := Usual.refuses
  /-- Effects on the target of a weak or a critical blow. -/
  onWeak : List Effect := []
  /-- The unit acts again after such an action, at most `chain` times in a turn. -/
  again : Battle → Deed → Bool := Usual.again
  chain : Nat := 1
  spend : Icons → Deed → Icons := Icons.spend
  gauge : Option Gauge := none
  boost : Option Boost := none
  hooks : List Hook := []
  /-- Forms that units take with `Order.shift`. -/
  forms : List Form := []
  /-- Something stops the skill of the user on the target: the battle, the user and the target. The result is the name of the state that does it, and the other side knows this state from then on. Use it for
  a trait that takes no damage from an element, or for a guard against one group of skills. -/
  stops : Battle → Nat → Nat → Skill → Option String := Usual.stops
  /-- The chance of an effect in percent: the battle, the user, the target, the skill and the effect. -/
  likely : Battle → Nat → Nat → Skill → Effect → Nat := Usual.likely
  /-- The speed that counts for the order of the turns, for example the negative one while the slow units act first. -/
  haste : Battle → Nat → Int → Int := Usual.haste
  /-- The turns of a state that a unit gives by an effect, for example more turns with a thing: the battle, the giver, the state and the usual number. Zero turns do not end. -/
  turns : Battle → Nat → State → Nat → Nat := Usual.turns
  /-- No state holds the unit in its place, for example because of its element. -/
  slips : Battle → Nat → Bool := Usual.slips
  /-- In `Tempo.together`, sort the waiting turns again after each turn, because speeds change. -/
  live : Bool := false
  /-- The skill as this unit works it: the battle, the user and the skill. Use it for a trait that changes the element, the tags, the rank, the reach, the blows or the effects of the own skills. It must keep the
  name and `Skill.uses`. Orders, turns and the computer players use the result. It does not change items. -/
  recast : Battle → Nat → Skill → Skill := Usual.recast
  /-- How many uses an order takes from a skill that counts them: the battle, the user, the target and the skill. A skill with fewer uses left still works. -/
  drain : Battle → Nat → Nat → Skill → Nat := Usual.drain
  /-- Turns of preparation, for example none in the sun. -/
  windup : Battle → Nat → Skill → Nat := Usual.windup
  /-- The phase of an order in `Tempo.together`. A lower phase acts first. All chosen orders are known here. -/
  phase : Battle → Nat → Order → Option Nat := Usual.phase
  /-- A skill whose target is gone takes another one. The dice choose between several. -/
  retargets : Bool := true
  /-- Units can change places with the bench. -/
  swaps : Bool := false
  /-- A trainer gives the orders. Items and changes of places work also when the unit would lose its turn, and no state counts at `opens` in such a turn. A unit that is busy or that will lose its turn is asked too,
  because it may wake up, but a busy one can only pass or get an item. A unit that comes by an order closes this turn. -/
  trainer : Bool := false
  /-- The skill that every unit can use when it can use none of its own ones. -/
  resort : Option Nat := none
  /-- When one side has nobody on the field, the other turns of the round lapse, and nobody wins before the end of the round. -/
  lapses : Bool := false
  /-- The winner if the last units of both sides fall at once. `none` is a draw. -/
  both : Battle → Option Nat := Usual.both
  /-- A free place is filled at once, or at the end of the round. -/
  prompt : Bool := false
  /-- A unit can pass although it has another order. -/
  passes : Bool := false
  /-- The chance to escape in percent. `none` closes the way. -/
  flee : Battle → Nat → Option Nat := Usual.flee
  /-- Uses of skills go on into the next battle. -/
  lasting : Bool := false
  shown : Shown := {}
  /-- The last round. -/
  limit : Nat := 60

instance : Inhabited Rules := ⟨{values := #[],skills := #[],amount := Blow.plain}⟩

variable (r : Rules)
@[inline] def Rules.skill (k : Nat) : Skill := r.skills.getD k default
/-- The skill as the unit `i` works it, by `Rules.recast`. -/
@[inline] def Rules.worked (b : Battle) (i k : Nat) : Skill := let s := r.skill k; if s.item then s else r.recast b i s
def Rules.skillOf (name : String) : Option Nat := r.skills.findIdx? (·.name == name)
def Rules.kindOf (name : String) : Option Nat := r.kinds.findIdx? (·.name == name)

/-- A unit of a kind at a level. Unknown names of skills are missing here, and `Rules.issues` lists them. -/
def Rules.make (name : String) (level : Nat := 1) (side : Nat := 0) (called : Option String := none) (here : Bool := true) (arrives : Nat := 0) : Fighter :=
  let i := (r.kindOf name).getD r.kinds.size
  let k := r.kinds.getD i default
  let up := level-1
  let skills := (k.skills.filterMap fun (n,s) => if n ≤ level then r.skillOf s else none).toArray
  let caps := (Array.range r.pools.size).map fun p => k.caps.getD p 0 + k.capGains.getD p 0*up/100
  let most := k.health + k.healthGain*up/100
  {name := called.getD name,side,kind := i,level,kinds := k.kinds,resists := k.resists
   values := (Array.range r.values.size).map fun v => k.values.getD v 0 + k.gains.getD v 0*up/100
   most,health := most,caps,pools := (r.pools.zip caps).map fun (p,c) => min c (p.start.getD c)
   skills,uses := skills.map fun s => (r.skill s).uses,cool := skills.map fun _ => 0
   states := k.traits.map ({state := ·,innate := true}),stages := Array.replicate r.values.size 0,row := k.row,here,arrives,vital := k.vital}

/-- The same rules without some skills, for a test of their worth. The units keep them and cannot use them. -/
def Rules.without (names : List String) : Rules := {r with skills := r.skills.map fun s => if names.contains s.name then {s with needs := fun _ _ => false} else s}
/-- Change the skill with this name. -/
def Rules.tune (name : String) (f : Skill → Skill) : Rules := {r with skills := r.skills.map fun s => if s.name == name then f s else s}

end Gamelib.PartyBattle
