import Gamelib.Simulation.Momentum
import Gamelib.Simulation.ScoreRace
import Gamelib.Verification.Balance.Lab

/-! Matches of two sides with one ball on a field. This module holds the data of a game: the field, the goals, the rules, the players and the state of a match.

Lengths are millimeters and times are ticks. The designer chooses the length of a tick, and ten ticks for one second are a good start. Shares and chances count thousandths. All numbers are whole,
so a match repeats on each machine. The first side attacks to positive `x`. The second side sees the field turned by a half turn, so no side has an advantage from the axes. -/

namespace Gamelib.Pitch
open Lab

export Momentum (Spot Edge Court Ball Motion root part between permille permille_le)

/-! ## The field -/
/-- `mouth` is an opening on the goal line with half of its width and its height. The ball must cross the line between the posts. `hoop` is a target at a height, and the chance of a shot decides it.
`zone` is the last part of the field: the side scores if one of its players has the ball there. -/
inductive Frame where | mouth (half height : Nat) | hoop (height : Nat) | zone (depth : Nat) deriving Repr, DecidableEq, Inhabited

/-- A goal that a side attacks. The other side attacks the same goals at the other end. `inside` is the distance from the end line, `worth` multiplies the points, and `ease` thousandths multiply the chance of a clean shot. -/
structure Goal where
  frame : Frame
  inside : Nat := 0
  y : Int := 0
  worth : Nat := 1
  ease : Nat := 1000
  deriving Repr, DecidableEq, Inhabited

/-- Players at a net stop a hard ball of the other side above the net. A player whose distance from the net is at most `near` reaches `jump` above `Pro.tall`, and across the field as far as `Pro.reach`. `Odds.block` gives the chance.
With `soft` thousandths, the ball jumps up on the side of the blocker. Else it goes back and keeps `keeps` thousandths of its speed. With `counts`, the block is the first touch of this side, and its player cannot play the next ball. Without it, the side has all touches left, and the same player can go on.
A first ball after a stop cannot be blocked without `serves`. A computer side sends `Tactic.press` players to the ball at the net. -/
structure Block where
  near : Nat := 1300
  jump : Nat := 300
  soft : Nat := 400
  keeps : Nat := 600
  counts : Bool := false
  serves : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- A net over the middle line. Nobody crosses it. A side has `touches` touches before the ball must cross. With `twice` one player can touch the ball two times in a row. The ball can bounce `bounces` times before the rally ends. -/
structure Net where
  height : Nat
  touches : Nat
  twice : Bool := false
  bounces : Nat := 0
  block : Option Block := none
  deriving Repr, DecidableEq, Inhabited

/-- A place that gives `gives` energy, in thousandths of a full store. It is empty for `rest` ticks after a use. -/
structure Pad where
  at_ : Spot
  gives : Nat
  rest : Nat
  radius : Nat := 1000
  deriving Repr, DecidableEq, Inhabited

/-- `long` and `wide` are half of the length and half of the width. A foul of the defenders inside `box` (depth, half of the width) is a `penalty`. -/
structure Field extends Court where
  goals : Array Goal := #[]
  net : Option Net := none
  box : Option (Nat × Nat) := none
  pads : Array Pad := #[]
  deriving Repr, Inhabited

/-- The middle of a goal on the ground, in the eyes of the side that attacks it. -/
def Field.target (f : Field) (g : Goal) : Spot := match g.frame with
  | .zone d => ⟨f.long-d/2,g.y⟩
  | _ => ⟨f.long-g.inside,g.y⟩

/-! ## Players -/

/-- A state of a player for some ticks. `speed` and `kick` are thousandths, and `skill` adds thousandths to the chances of the player. Nobody takes the ball from a `firm` player. -/
structure Mood where
  name : String
  speed : Nat := 1000
  kick : Nat := 1000
  skill : Int := 0
  firm : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- A player of a squad. `pace` is the greatest way in one tick, and `burst` is the greatest change of it in one tick. `reach` is the distance and `tall` the height at which the player gets the ball. The ratings lie between 0 and 100:
`pass`, `shoot`, `touch` (take and keep the ball), `tackle`, `keep` (stop shots) and `lungs`. `girth` is the radius of the body and `mass` its weight. Only `Rules.contact` reads them. `more` holds ratings that only the functions of the design read. `powers` are positions in the list of the rules, and `fresh` is the energy at the start in thousandths. -/
structure Pro where
  name : String := ""
  role : String := ""
  pace : Nat := 700
  burst : Nat := 200
  reach : Nat := 900
  tall : Nat := 2200
  pass : Nat := 50
  shoot : Nat := 50
  touch : Nat := 50
  tackle : Nat := 50
  keep : Nat := 10
  lungs : Nat := 50
  girth : Nat := 400
  mass : Nat := 80
  more : Array Nat := #[]
  powers : Array Nat := #[]
  fresh : Nat := 1000
  deriving Repr, DecidableEq, Inhabited

/-- What decides a chance. `far` is the way of the ball or the distance of the contact, `press` is the pressure by opponents, `energy` is the energy that is left, and `speed` is the speed of the ball or of the runner.
`air` is a ball over the ground, and `set` is a ball after a stop of play. `foe` is the opponent of a contest. `press`, `energy` and `skill` are thousandths. -/
structure Case where
  who : Pro
  foe : Option Pro := none
  far : Nat := 0
  press : Nat := 0
  energy : Nat := 1000
  speed : Nat := 0
  air : Bool := false
  set : Bool := false
  skill : Int := 0
  deriving Inhabited

/-- The chances of all actions, in thousandths. A pass or a shot that fails still flies, but to a wrong place. `control` takes a free ball or a pass of a team mate, `cut` takes a pass of the other side, `block` stops a shot in the field and `save` is the keeper.
`tackle` takes the ball from a player, and `foul` is the chance that this try is a foul.
`pressure` reads the distance of the nearest opponent and the number of opponents within `near`.

Write the functions of a real design in a compiled module. A function in a test file runs in the interpreter, which is about fifty times slower. -/
structure Odds where
  pass : Case → Nat
  shot : Case → Nat
  control : Case → Nat
  cut : Case → Nat
  block : Case → Nat
  save : Case → Nat
  tackle : Case → Nat
  foul : Case → Nat
  near : Nat := 3000
  pressure : Nat → Nat → Nat
  deriving Inhabited

/-! ## The state of a match -/

/-- What the player who starts play can do first. -/
inductive Opening where | any | pass | shot deriving Repr, DecidableEq, Inhabited

/-- Why play stops. `late` is a player or a side that keeps the ball too long, `ground` is a ball that falls where it must not, and `stuck` is a ball that nobody touches for a long time. -/
inductive Stop where | start | scored | side | corner | end_ | foul | penalty | offside | late | ground | stuck deriving Repr, DecidableEq, Inhabited
def Stop.all : List Stop := [.start,.scored,.side,.corner,.end_,.foul,.penalty,.offside,.late,.ground,.stuck]
theorem Stop.all_complete (s : Stop) : s ∈ Stop.all := by cases s <;> decide

/-- How a side got the ball. `hit` is a ball that an opponent lost in a hard hit, and `block` is a hard ball that was stopped above the net. -/
inductive Source where | stop (why : Stop) | tackle | cut | save | rebound | loose | hit | block deriving Repr, DecidableEq, Inhabited

/-- One player in the match. `who` is the position in the squad and `slot` the position in the shape. `lame` counts ticks without any action, `shy` counts ticks without a new try for the ball, and `gone` counts ticks outside the field. -/
structure Man where
  first : Bool
  who : Nat
  slot : Nat
  pro : Pro
  at_ : Spot
  vel : Spot := {}
  aim : Spot := {}
  fast : Bool := false
  energy : Nat := 100000
  /-- The share of the full speed that the energy allows. The engine reads the energy each fifth tick. -/
  legs : Nat := 1000
  shy : Nat := 0
  lame : Nat := 0
  gone : Nat := 0
  fouls : Nat := 0
  cards : Nat := 0
  moods : List (Mood × Nat) := []
  cool : Array Nat := #[]
  deriving Repr, Inhabited

namespace Man
/-- The energy in thousandths. -/
@[inline] def fresh (m : Man) : Nat := m.energy/100
@[inline] def here (m : Man) : Bool := m.gone = 0
@[inline] def able (m : Man) : Bool := m.gone = 0 && m.lame = 0
def firm (m : Man) : Bool := m.moods.any (·.1.firm)
def swift (m : Man) : Nat := m.moods.foldl (fun n p => n*p.1.speed/1000) 1000
def kick (m : Man) : Nat := m.moods.foldl (fun n p => n*p.1.kick/1000) 1000
def skill (m : Man) : Int := m.moods.foldl (fun n p => n+p.1.skill) 0
end Man

/-- What the ball does. A shot remembers its goal, its points and the distance. `made` and `lands` belong to a shot at a hoop. -/
inductive Flight where
  | free
  | pass (to : Nat)
  | shot (goal points far : Nat) (made : Bool) (lands : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A score. `source` says how the side got the ball and `after` how many ticks before the score. `helper` gave the last pass. A score without a scorer is a mistake of the other side. -/
structure Score where
  tick : Nat
  first : Bool
  points : Nat
  scorer : Option Nat := none
  helper : Option Nat := none
  far : Nat := 0
  source : Source
  after : Nat := 0
  power : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- The numbers of one side. `hope` is the sum of the expected points of all shots, in thousandths. `passes` and `good` have an entry for each pair of zones, `gains` counts the ways to the ball, `used` counts powers and `stops` counts stops of play that gave the ball to this side. `hits` counts hard hits of this side on opponents, and `wrecks` those that sent the opponent out. -/
structure Tally where
  score : Nat := 0
  held : Nat := 0
  turns : Nat := 0
  shots : Nat := 0
  onGoal : Nat := 0
  hope : Nat := 0
  saves : Nat := 0
  blocks : Nat := 0
  tackles : Nat := 0
  tries : Nat := 0
  cuts : Nat := 0
  hits : Nat := 0
  wrecks : Nat := 0
  fouls : Nat := 0
  sent : Nat := 0
  changes : Nat := 0
  passes : Array Nat := #[]
  good : Array Nat := #[]
  used : Array Nat := #[]
  stops : Array Nat := #[]
  deriving Repr, Inhabited

/-- A stop of play. The side `first` puts the ball into play at `at_` after `left` ticks. -/
structure Halt where
  why : Stop
  first : Bool
  at_ : Spot
  left : Nat
  taker : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The state of a match. `one` and `two` are the sides. `races` holds the score of each race of the rules, and `clock` counts ticks of the present period. -/
structure State where
  men : Array Man
  ball : Ball := {}
  path : Array Ball := #[]
  born : Nat := 0
  holder : Option Nat := none
  flight : Flight := .free
  kicker : Option Nat := none
  from_ : Spot := {}
  /-- The pair of zones of the last pass. -/
  pair : Nat := 0
  helper : Option Nat := none
  last : Bool := true
  owner : Option Bool := none
  source : Source := .loose
  since : Nat := 0
  got : Nat := 0
  touched : Nat := 0
  plays : Nat := 0
  bounced : Nat := 0
  spilled : Bool := false
  /-- A hard hit freed the ball. -/
  jolt : Bool := false
  benches : Array Man × Array Man := (#[],#[])
  offside : List Nat := []
  set : Bool := false
  opening : Opening := .any
  halt : Option Halt := none
  /-- The shot on its way over the net is the first ball after a stop. -/
  service : Bool := false
  tick : Nat := 0
  clock : Nat := 0
  period : Nat := 0
  golden : Bool := false
  opener : Bool := true
  races : Array (Nat × Nat) := #[]
  one : Tally := {}
  two : Tally := {}
  scores : Array Score := #[]
  pads : Array Nat := #[]
  spark : Option (Nat × Nat × Nat) := none
  winner : Option Bool := none
  over : Bool := false
  dice : Dice
  deriving Inhabited

@[inline] def State.tally (s : State) (first : Bool) : Tally := if first then s.one else s.two
@[inline] def State.count (s : State) (first : Bool) (f : Tally → Tally) : State := if first then {s with one := f s.one} else {s with two := f s.two}
@[inline] def State.change (s : State) (k : Nat) (f : Man → Man) : State := {s with men := s.men.modify k f}
@[inline] def State.chance (s : State) (n : Nat) : Bool × State := let (x,dice) := s.dice.roll 1000; (x < n,{s with dice})
@[inline] def State.roll (s : State) (n : Nat) : Nat × State := let (x,dice) := s.dice.roll n; (x,{s with dice})

/-- What a player sees: all places and speeds, the score and the clock, and the own energy and powers. The energy, the powers and the shy ticks of the others, the end of a shot and the dice stay hidden. -/
structure View where
  private mk ::
  private state : State
  me : Nat

namespace View
def of (s : State) (me : Nat) : View := ⟨s,me⟩
variable (v : View)
@[inline] def self : Man := v.state.men[v.me]!
@[inline] def first : Bool := v.self.first
/-- Another player without the numbers that nobody sees. -/
def man (k : Nat) : Man := let m := v.state.men[k]!; if m.first = v.first then m else {m with energy := 0,shy := 0,cool := #[]}
def players : Nat := v.state.men.size
def ball : Ball := v.state.ball
def holder : Option Nat := v.state.holder
/-- This player has the ball. -/
def holds : Bool := v.state.holder == some v.me
/-- The place and the speed of the player with the ball, if this player is an opponent. -/
def rival : Option Man := v.state.holder.bind fun k => let m := v.man k; if m.first = v.first then none else some m
/-- The own side has the ball. -/
def ours : Bool := v.state.holder.any fun k => v.state.men[k]!.first = v.first
/-- A shot of the other side is on its way. -/
def danger : Bool := (v.state.flight matches .shot ..) && v.state.last != v.first
/-- A pass of the own side is on its way. -/
def passing : Bool := (v.state.flight matches .pass _) && v.state.last = v.first
/-- The way of the ball if nobody touches it, from now on. -/
def path : Array Ball := v.state.path.extract (v.state.tick-v.state.born) v.state.path.size
/-- The score of the own side less the score of the other side. -/
def lead : Int := (v.state.tally v.first).score - (v.state.tally !v.first).score
def clock : Nat := v.state.clock
def period : Nat := v.state.period
/-- Ticks since this side got the ball. -/
def spell : Nat := v.state.tick-v.state.since
/-- Ticks since this player got the ball. -/
def kept : Nat := v.state.tick-v.state.got
/-- Touches of the present side since it got the ball. -/
def plays : Nat := v.state.plays
/-- The ball comes from a stop of play. -/
def set : Bool := v.state.set
/-- The distance to the nearest opponent on the field. -/
def nearest : Nat := v.state.men.foldl (fun n m => if m.first = v.first || !m.here then n else min n (m.at_.far v.self.at_)) 1000000
end View

/-! ## Powers -/

/-- When a computer player uses a power. -/
structure Moment where
  holds : View → Bool
  deriving Inhabited

/-! Common moments. -/
namespace Moment
/-- The player has the ball and an opponent is at most this near. -/
def pressed (near : Nat) : Moment := ⟨fun v => v.holds && v.nearest ≤ near⟩
/-- The player has the ball and more than this distance is free. -/
def freeRun (near : Nat) : Moment := ⟨fun v => v.holds && near < v.nearest⟩
/-- An opponent with the ball is at most this near. -/
def rivalNear (near : Nat) : Moment := ⟨fun v => v.rival.any fun m => m.at_.far v.self.at_ ≤ near⟩
/-- Any opponent is at most this near. -/
def close (near : Nat) : Moment := ⟨fun v => v.nearest ≤ near⟩
/-- The ball is free or on a pass of the other side, and its distance lies in this range. -/
def loose (least most : Nat) : Moment := ⟨fun v => v.holder.isNone && !v.danger && !v.passing && (let d := v.ball.at_.far v.self.at_; least ≤ d && d ≤ most)⟩
/-- A shot of the other side is on its way. -/
def danger : Moment := ⟨fun v => v.danger⟩
/-- The player has the ball and is at most `near` before the end line that the side attacks. `long` is half of the length of the field. -/
def closeTo (long near : Nat) : Moment := ⟨fun v => v.holds && (long : Int)-near ≤ (v.self.at_.seen v.first).x⟩
/-- The own side has the ball, and this player does not. -/
def support : Moment := ⟨fun v => v.ours && !v.holds⟩
def both (a b : Moment) : Moment := ⟨fun v => a.holds v && b.holds v⟩
def either (a b : Moment) : Moment := ⟨fun v => a.holds v || b.holds v⟩
def never : Moment := ⟨fun _ => false⟩
end Moment

/-- One effect of a power. `shock` pushes opponents in a circle away and makes them lame, `pull` turns a free ball toward the player, `team` and `foes` give a mood to all players of one side in a circle, and `other` is any change. -/
inductive Deed where
  | dash (speed : Nat)
  | gain (mood : Mood) (ticks : Nat)
  | team (radius : Nat) (mood : Mood) (ticks : Nat)
  | foes (radius : Nat) (mood : Mood) (ticks : Nat)
  | shock (radius push lame : Nat)
  | pull (radius speed : Nat)
  | other (f : State → Nat → State)

/-- `cost` is energy in thousandths and `cool` the ticks until the next use. A computer player uses the power if `moment` holds when the player thinks. -/
structure Power where
  name : String
  cool : Nat
  cost : Nat := 0
  deeds : List Deed
  moment : Moment

/-! ## Rules -/

inductive Place where
  | center
  /-- The place where play stopped. -/
  | here
  /-- The nearest place on the side line. -/
  | line
  /-- The corner at the end that the side attacks, on the side where play stopped. -/
  | corner
  /-- This far from the own end line, in the middle. -/
  | own (far : Nat)
  /-- This far from the end line that the side attacks, in the middle. -/
  | mark (far : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- How play starts again. Opponents stay `away` from the ball. `taker` is a slot, and without it the nearest player goes. With `turns` the players of a side start in turn. -/
structure Restart where
  place : Place := .here
  delay : Nat := 20
  away : Nat := 0
  opening : Opening := .any
  taker : Option Nat := none
  turns : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- What decides a match that is even after the last period. `extra` adds a period and can end at the first score. `shots` lets both sides shoot in turn from this distance, and after `rounds` shots the first lead wins. -/
inductive Tie where | extra (length : Nat) (golden : Bool) | shots (rounds far : Nat) deriving Repr, DecidableEq, Inhabited

/-- `length` zero means no clock. With `stops` the clock waits while play stops. A side must shoot within `shot` ticks, and a player must act within `hold` ticks. -/
structure Timer where
  periods : Nat := 1
  length : Nat := 0
  stops : Bool := false
  shot : Option Nat := none
  hold : Option Nat := none
  ties : List Tie := []
  deriving Repr, DecidableEq, Inhabited

/-- How players play the ball. `roll` is the speed at which a pass on the ground arrives, and `arc` is the speed of a pass through the air and its least time. `shot` is the speed of a shot. `reach` is the longest pass.
A clean ball misses its place by at most `fine` thousandths of the way and a bad one by up to `wild` thousandths. -/
structure Kick where
  roll : Option Nat := some 700
  arc : Option (Nat × Nat) := some (1500,8)
  shot : Nat := 2500
  reach : Nat := 40000
  fine : Nat := 20
  wild : Nat := 250
  deriving Repr, DecidableEq, Inhabited

/-- The engine reads these functions each fifth tick. `cost` is the energy of one tick from the share of the full speed, and a full store has 100000. `speed` is the share of the full speed that a player with this energy can run. Both read thousandths. A run is `boost` thousandths of the usual pace, and other ways are `calm` thousandths. A rest between periods gives back `pause` thousandths. -/
structure Stamina where
  cost : Pro → Nat → Nat
  gain : Pro → Nat
  speed : Nat → Nat
  boost : Nat := 1000
  calm : Nat := 700
  pause : Nat := 0
  deriving Inhabited

/-- Nobody gets tired. -/
def Stamina.none_ : Stamina := {cost := fun _ _ => 0,gain := fun _ => 0,speed := fun _ => 1000}

/-- Try to take the ball at most `reach` away. A player who fails is lame for `miss` ticks, and the one who loses the ball for `lost` ticks. With `clean` thousandths the ball changes its owner, and else it rolls free. A foul gives a card in `card` of 1000 cases.
`cards` cards or `fouls` fouls send a player off for `out` ticks, and zero never does. -/
structure Tackle where
  reach : Nat := 1200
  miss : Nat := 8
  lost : Nat := 4
  clean : Nat := 500
  every : Nat := 5
  card : Nat := 0
  cards : Nat := 0
  fouls : Nat := 0
  out : Nat := 1000000
  deriving Repr, DecidableEq, Inhabited

/-- Nobody withstands a hard hit. -/
def Contact.nobody (_ : Case) : Nat := 0

/-- Bodies push each other. Two bodies cannot stand in the same place. They exchange speed by their masses, and `bounce` thousandths of the speed come back.
A hit is hard for a player whose speed changes by at least `hard` in one tick, so a light player suffers more. Hits between team mates are never hard. A player who does not withstand a hard hit is lame for `lame` ticks and loses the ball in `lose` of 1000 cases.
`hold` is the chance to withstand. Its `Case` has the player, the opponent as `foe` and the change of speed as `speed`. A `firm` player keeps the ball.
With `wreck`, a change of speed from the first number on sends the player out for this many ticks, and then the player comes back in front of the own goal.
With `clean`, a hard hit on a player who is farther than this from the ball is a foul of the faster one of the two. The cards of `Tackle` count for it. -/
structure Contact where
  bounce : Nat := 200
  hard : Nat := 600
  lame : Nat := 8
  lose : Nat := 700
  wreck : Option (Nat × Nat) := none
  clean : Option Nat := none
  hold : Case → Nat := Contact.nobody
  deriving Inhabited

/-- All rules of a game. `team` players of each side are on the field.
* `carry` lets a player run with the ball, and with `strike` nobody holds the ball: each touch plays it on at once.
* `keeper` makes slot zero the keeper.
* `drops` stops play if a pass falls to the ground.
* `points` lists distances and the points of a shot from there or from farther away. The last fitting entry counts.
* `races` end the match by score. A win of a race is one point of the next race, for example points, games and sets.
* `serves` chooses the side that starts after a score from the state and the side that scored.
* `hope` is the worth of the ball in the middle of the field, in thousandths of a point. Compare it with `Report.perTurn`.
* `home` changes the players of the first team, for the advantage of a home crowd.
* `changes` is the greatest number of changes of players of a side. A tired player with at most `weary` thousandths of energy leaves at a stop. -/
structure Rules where
  field : Field
  team : Nat
  odds : Odds
  motion : Motion := {}
  kick : Kick := {}
  stamina : Stamina := .none_
  tackle : Option Tackle := some {}
  contact : Option Contact := none
  timer : Timer := {}
  races : List ScoreRace := []
  points : List (Nat × Nat) := [(0,1)]
  carry : Bool := true
  strike : Bool := false
  keeper : Bool := false
  offside : Bool := false
  drops : Bool := false
  restart : Stop → Restart := fun _ => {}
  serves : State → Bool → Bool := fun _ scorer => !scorer
  hope : Nat := 50
  powers : Array Power := #[]
  home : Pro → Pro := id
  changes : Nat := 0
  weary : Nat := 500
  spill : Nat := 300
  zones : Nat × Nat := (3,3)
  stall : Nat := 150

/-- The points of a shot from this distance. -/
def Rules.value (r : Rules) (far : Nat) : Nat := r.points.foldl (fun n p => if p.1 ≤ far then p.2 else n) 0

/-! ## Sides -/

/-- How a side plays. `shape` holds a spot for each slot in thousandths of half of the field, in the eyes of the side, while the side has the ball. `guard` is the shape without the ball, and an empty one means `shape`.
* `press` players go to an opponent with the ball, if the ball is at most `block` thousandths of the length away from the own end.
* `mark` moves the others from their spot to an opponent, `follow` moves the shape with the ball along the field and `slide` across it, all in thousandths.
* `long`, `shoot`, `carry` and `risk` multiply the worth of long passes, shots, runs with the ball and the fear of a loss, in thousandths.
* `hunt` sends players without the ball through opponents who are at most this near, if `Rules.contact` allows the hit. Zero never does.
* `sprint` is the energy in thousandths above which a player without the ball runs at full speed. -/
structure Tactic where
  name : String := ""
  shape : Array Spot
  guard : Array Spot := #[]
  press : Nat := 1
  block : Nat := 1000
  mark : Nat := 400
  follow : Nat := 400
  slide : Nat := 200
  long : Nat := 1000
  shoot : Nat := 1000
  carry : Nat := 1000
  risk : Nat := 1000
  hunt : Nat := 0
  sprint : Nat := 400
  deriving Repr, Inhabited

/-- How well a computer player thinks. It thinks each `react` ticks, sees each option with an error of up to `noise` thousandths and misses an option in `blind` of 1000 cases. -/
structure Wits where
  react : Nat
  noise : Nat
  blind : Nat := 0
  deriving Repr, DecidableEq, Inhabited
def novice : Wits := ⟨8,600,250⟩
def steady : Wits := ⟨5,250,80⟩
def expert : Wits := ⟨3,60,0⟩

/-- A decision with the ball. -/
inductive Act where | shoot (goal : Nat) | pass (to : Nat) (air : Bool) | carry (to : Spot) | attack (at_ : Spot) | clear | wait deriving Repr, DecidableEq, Inhabited

/-- `plan` chooses a tactic from the lead and the share of the time that has passed, in thousandths. `mind` replaces the decisions with the ball. -/
structure Coach where
  wits : Wits := steady
  tactic : Tactic
  plan : Option (Int → Nat → Tactic) := none
  mind : Option (View → Dice → Act) := none
  deriving Inhabited

/-- The first players of `squad` start, in the order of the slots. The others wait outside the field. -/
structure Team where
  name : String := ""
  squad : Array Pro
  coach : Coach
  deriving Inhabited

end Gamelib.Pitch
