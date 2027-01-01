import Gamelib.Simulation.Condition
import Gamelib.Space.FlatGround
import Gamelib.Verification.Balance.Lab

/-! The rules of a group battle in real time: some players with roles against a few strong enemies. The step from tick to tick is in `OnlineWorld.Tick`, and the computer players are in
`OnlineWorld.Pilot`.

Lengths are centimeters, and angles have 3600 parts as in `FlatGround`. The caller chooses the length of a tick. All rests, warnings and conditions count ticks. -/

namespace Gamelib.OnlineWorld
open FlatGround (Point)

/-- What a class does for the group. -/
inductive Role where
  | defend
  | heal
  | harm
  deriving Repr, DecidableEq, Inhabited
def Role.all : List Role := [.defend,.heal,.harm]
def Role.index : Role → Nat | .defend => 0 | .heal => 1 | .harm => 2

/-! ## Classes and skills -/

inductive Aim where
  | foe
  | friend
  /-- All friends within `splash` around the player. -/
  | friends
  | self
  /-- A fallen friend. The battle limits how many can stand up again. -/
  | fallen
  deriving Repr, DecidableEq, Inhabited

/-- A skill of a class. The numbers `harm`, `heal` and the pulse of `gives` count for gear with a power of 100 percent. -/
structure Skill where
  name : String
  aim : Aim := .foe
  /-- The ticks that the player stands still. A step ends the cast. -/
  cast : Nat := 0
  /-- The ticks until the same skill is ready again. -/
  rest : Nat := 0
  /-- The ticks until the next skill of any kind. -/
  hold : Nat := 5
  cost : Nat := 0
  reach : Nat := 400
  /-- With `foe`, the radius around the target in which other enemies take the same harm. -/
  splash : Nat := 0
  harm : Nat := 0
  heal : Nat := 0
  /-- Percent of the harm or of half of the healing that counts as threat. -/
  threat : Nat := 100
  gives : Option Condition := none
  /-- The target attacks this player next. -/
  taunts : Bool := false
  /-- It ends a move of the enemy that has `stops`. -/
  stops : Bool := false
  /-- With `fallen`, the percent of the health that the friend gets. -/
  raises : Nat := 0
  /-- Advice for the player: use it only on a friend with less than this percent of the health. -/
  below : Nat := 100
  /-- Advice for the player: use it only if at least so many enemies stand within `splash`. -/
  crowd : Nat := 1
  deriving Repr, DecidableEq, Inhabited

structure Class where
  name : String
  role : Role
  health : Nat
  /-- What skills cost, for example mana. `gain` comes back in each second. -/
  pool : Nat := 100
  gain : Nat := 5
  /-- Percent of the harm that comes through, and percent of the threat. -/
  armor : Nat := 100
  threat : Nat := 100
  /-- Centimeters in a tick. -/
  speed : Nat := 120
  /-- The distance from the target that this class likes. -/
  reach : Nat := 300
  /-- In the order in which a computer player tries them. -/
  skills : Array Skill
  deriving Repr, DecidableEq, Inhabited

/-! ## Enemies -/

/-- What a move does after its warning. -/
inductive Shape where
  /-- One target: the player who has the attention of the enemy when the warning starts. -/
  | blow
  /-- Every player, wherever they stand. -/
  | all
  /-- A circle on the ground below some players. It stays where it is. -/
  | mark
  /-- A circle around the enemy. -/
  | around
  /-- A slice in front of the enemy. -/
  | front
  /-- A circle that follows one player. All players inside share the harm. -/
  | share
  /-- A circle that follows one player. Each player inside takes the full harm. -/
  | carry
  /-- New enemies. -/
  | call
  deriving Repr, DecidableEq, Inhabited

structure Move where
  name : String
  shape : Shape
  /-- The tick of the first warning in its phase, the ticks between two warnings, and the ticks from the warning to the harm. -/
  first : Nat
  every : Nat
  warn : Nat
  harm : Nat := 0
  radius : Nat := 0
  /-- The width of a slice. -/
  width : Nat := 900
  /-- How many players a circle takes. -/
  count : Nat := 1
  gives : Option Condition := none
  /-- The ground stays bad for so many ticks and takes so much health in each second. -/
  pool : Option (Nat × Nat) := none
  /-- A skill with `stops` can end it. -/
  stops : Bool := false
  /-- The first and the last phase with this move. The battle starts in phase zero. -/
  phases : Nat × Nat := (0,99)
  calls : List (String × Nat) := []
  deriving Repr, DecidableEq, Inhabited

structure FoeKind where
  name : String
  health : Nat
  armor : Nat := 100
  /-- The harm of a usual attack, and the ticks between two of them. -/
  hit : Nat
  every : Nat := 10
  reach : Nat := 300
  radius : Nat := 100
  speed : Nat := 100
  moves : Array Move := #[]
  /-- At each of these percents of its health the enemy goes to the next phase and gets the condition. -/
  phases : Array (Nat × Option Condition) := #[]
  deriving Repr, DecidableEq, Inhabited

/-- The rules that all battles of a world share. `power` and `body` give the percent of the harm and of the health for each gear level. -/
structure Raid where
  classes : Array Class
  kinds : Array FoeKind
  power : Nat → Nat
  body : Nat → Nat
  /-- Ticks in a second. -/
  second : Nat := 5
  /-- An enemy turns to another player who has more than this percent of the threat of the target. -/
  pull : Nat := 115
  deriving Inhabited

/-- One battle. The group wins when all enemies of the list `foes` are dead. Called enemies need not die. -/
structure Fight where
  name : String
  foes : List String
  ground : FlatGround
  start : Point
  lair : Point
  /-- The players that each role needs. -/
  seats : Nat × Nat × Nat
  /-- From this tick on, all enemies have the condition `rage`. -/
  limit : Nat
  rage : Condition := {name := "rage", ticks := 1000000, deals := 600}
  /-- How many fallen players can stand up again in one battle. -/
  raises : Nat := 0
  deriving Repr, DecidableEq, Inhabited
def Fight.size (f : Fight) : Nat := f.seats.1+f.seats.2.1+f.seats.2.2
def Fight.need (f : Fight) : Role → Nat | .defend => f.seats.1 | .heal => f.seats.2.1 | .harm => f.seats.2.2

/-- How well a computer player plays. -/
structure Habits where
  name : String
  /-- Ticks until the player sees a warning. -/
  react : Nat
  /-- Percent of the warnings that the player does not see at all. -/
  misses : Nat
  /-- Percent of the skills after which the player waits a second for nothing. -/
  idles : Nat
  /-- Percent of the chances to stop a cast, to take over an enemy or to raise a shield in time that the player uses. -/
  knows : Nat
  deriving Repr, DecidableEq, Inhabited

/-- One player of a group: the class by its number, the gear and the habits. -/
structure Seat where
  cls : Nat
  gear : Nat
  habits : Habits
  deriving Repr, DecidableEq, Inhabited

/-! ## The state of a battle -/

structure Hero where
  cls : Nat
  role : Role
  most : Nat
  power : Nat
  habits : Habits
  at_ : Point
  health : Nat
  pool : Nat
  states : List (Condition.Active Nat) := []
  /-- The tick at which each skill is ready, and the tick of the next skill of any kind. -/
  ready : Array Nat
  busy : Nat := 0
  /-- The number of the skill, its target and the tick at which it ends. -/
  casting : Option (Nat × Nat × Nat) := none
  dealt : Nat := 0
  healed : Nat := 0
  falls : Nat := 0
  deriving Repr, DecidableEq, Inhabited
def Hero.alive (h : Hero) : Bool := h.health != 0

structure Foe where
  kind : Nat
  chief : Bool := true
  most : Nat
  at_ : Point
  face : Int := 0
  health : Nat
  states : List (Condition.Active Nat) := []
  threat : Array Nat
  target : Option Nat := none
  swing : Nat := 0
  /-- The tick of the next warning of each move. -/
  next : Array Nat
  phase : Nat := 0
  deriving Repr, DecidableEq, Inhabited
def Foe.alive (e : Foe) : Bool := e.health != 0

/-- A warning on the ground, or bad ground after a move. -/
structure Zone where
  /-- A number for each warning of the battle. The habits use it to decide who sees it. -/
  no : Nat
  foe : Nat
  move : Nat
  shape : Shape
  at_ : Point
  face : Int := 0
  radius : Nat
  width : Nat := 0
  on : Option Nat := none
  start : Nat
  ends : Nat
  /-- The harm of bad ground in each second. A warning has none. -/
  burns : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- Who fell, when and by what. -/
structure Fall where
  hero : Nat
  tick : Nat
  cause : String
  deriving Repr, DecidableEq, Inhabited

/-- The whole battle. A player sees all of it. Nothing in it tells the future apart from the clocks of the moves, which the pilots of this library do not read. -/
structure Battle where
  now : Nat := 0
  heroes : Array Hero
  foes : Array Foe
  zones : Array Zone := #[]
  /-- Raises that are left. -/
  raises : Nat
  count : Nat := 0
  falls : Array Fall := #[]
  dice : Lab.Dice
  deriving Repr, DecidableEq, Inhabited

/-- What a player does in one tick: a place to walk to, and a skill by its number with a target. The target of a skill for friends is a player, and the target of another skill is an enemy. -/
structure Act where
  go : Option Point := none
  use : Option (Nat × Nat) := none
  /-- The ticks that the player loses after this skill. -/
  late : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- How deep a place lies inside of a zone, in centimeters, or zero outside of it. `anchor` is the place of the player whom the zone follows. For a zone that players share, this is the way that is
missing to its middle. -/
def Zone.depth (z : Zone) (anchor : Option Point) (p : Point) (margin : Nat := 40) : Nat :=
  let mid := anchor.getD z.at_
  match z.shape with
  | .front =>
    let far := Point.far mid p
    if z.radius+margin < far then 0 else
    let off := (FlatGround.swing z.face (FlatGround.angle (p.1-mid.1) (p.2-mid.2))).natAbs
    if z.width/2 < off then 0 else min (z.radius+margin-far) ((z.width/2-off)*far/573+margin)
  | .share => Point.far mid p-z.radius*6/10
  | .mark | .around | .carry => z.radius+margin-Point.far mid p
  | _ => 0
/-- The harm of this zone reaches a body at `p`. -/
def Zone.hits (z : Zone) (anchor : Option Point) (p : Point) : Bool :=
  let mid := anchor.getD z.at_
  match z.shape with
  | .front => Point.far mid p ≤ z.radius && (p == mid || 2*(FlatGround.swing z.face (FlatGround.angle (p.1-mid.1) (p.2-mid.2))).natAbs ≤ z.width)
  | .share | .mark | .around | .carry => Point.far mid p ≤ z.radius
  | _ => false
def Battle.anchor (b : @& Battle) (z : Zone) : Option Point := z.on.bind fun i => b.heroes[i]?.map (·.at_)

end Gamelib.OnlineWorld
