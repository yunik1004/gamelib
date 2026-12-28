import Gamelib.Core.Spawn
import Gamelib.Simulation.Horde.Basic
import Gamelib.Space.FlatGround.Ways
import Gamelib.Verification.Balance.Lab

/-! The state of a `Horde` game, its rules with their hooks and the volleys of weapons. `Projectile` moves the shots, and `FlatGround.grid` finds near enemies. -/

namespace Gamelib.Horde
export FlatGround (Way toward)

/-- One volley with `count` shots from `at_` in the direction `base`. `n` is the number of the volley. With `drops`, the shots start at `target`. -/
def Weapon.volley (w : Weapon) (l : Lift) (count : Nat) (at_ : Point) (base : Int) (target : Point) (n : Nat) (out : Array Ball) (dice : Lab.Dice) : Array Ball × Lab.Dice :=
  let (e,dice) := if w.jitter = 0 then (0,dice) else dice.roll (2*w.jitter+1)
  let base := base+w.spin*n+e-w.jitter
  -- A ring with more shots stays a ring.
  let spread := if count != w.count && 3600 ≤ w.spread*w.count+w.count then 3600/max 1 count else w.spread
  let from_ := if w.drops then target else at_
  let first := base-(spread*(count-1)/2 : Nat)
  (count.fold (init := out) fun i _ out =>
    let a := (first+(spread*i : Nat))%3600
    let m := if w.muzzle = 0 then (0,0) else heading a w.muzzle
    out.push (w.shot.ball l (from_.1+m.1) (from_.2+m.2) a),dice)

/-- The number of a volley that an enemy starts `t` ticks after its phase, or nothing. -/
def Weapon.due (w : Weapon) (t : Nat) : Option Nat :=
  if t ≤ w.first then none else
  let t := t-w.first-1
  let q := t%max 1 w.every
  let gap := max 1 w.gap
  if q%gap = 0 && q/gap < w.burst then some (t/max 1 w.every*w.burst+q/gap) else none

/-! ## The world -/

structure Enemy where
  foe : Foe
  /-- The position in the list of the game, and an own number. -/
  kind : Nat
  uid : Nat
  x : Int
  y : Int
  /-- The last step. -/
  dx : Int := 0
  dy : Int := 0
  health : Nat
  full : Nat
  rage : Nat := 100
  rush : Nat := 100
  age : Nat := 0
  /-- The number of the phase and the age at its start. -/
  phase : Nat := 0
  since : Nat := 0
  safe : Nat := 0
  /-- The state of a rush: 0 walks, 1 warns, 2 rushes and 3 rests, with the ticks that are left. -/
  mood : Nat := 0
  left : Nat := 0
  /-- The age at the start of this mood. -/
  turned : Nat := 0
  px : Int := 0
  py : Int := 0
  /-- The enemy walked straight to a hero in the last tick, in a stage with maps. -/
  straight : Bool := false
  statuses : List Active := []
  /-- The hero of the last hit. -/
  by_ : Nat := 0
  deriving Inhabited

def Enemy.stage (e : Enemy) : Option Phase := if e.phase = 0 then none else e.foe.phases[e.phase-1]?
def Enemy.weapons (e : Enemy) : Array Weapon := match e.stage with | some p => p.weapons | none => e.foe.weapons

/-- The state of one weapon of a hero. -/
structure Clock where
  source : Nat
  /-- The tick of the next use, the volleys of the present use that are left and the tick of the next one. -/
  ready : Nat := 0
  left : Nat := 0
  next : Nat := 0
  volleys : Nat := 0
  stock : Option Nat := none
  deriving Repr, Inhabited

structure Hero where
  /-- The kit without upgrades and gear, and the present one. -/
  base : Kit
  kit : Kit
  x : Int
  y : Int
  dx : Int := 0
  dy : Int := 0
  /-- The direction of the last step. -/
  face : Int := 0
  health : Nat
  fuel : Nat := 0
  lives : Nat := 0
  /-- Nothing hurts the hero before this tick of the game. -/
  safe : Nat := 0
  dash : Int × Int × Nat := (0,0,0)
  statuses : List Active := []
  clocks : Array Clock := #[]
  level : Nat := 1
  wit : Nat := 0
  /-- A level with its points from `Rules.levels`, so a pickup does not ask the rule again. -/
  need : Nat × Nat := (0,0)
  gold : Nat := 0
  /-- Offers that the hero can still open. -/
  owed : Nat := 0
  /-- All upgrades in their order, each with its rank. -/
  picks : Array (String × Nat) := #[]
  gear : List (String × Item) := []
  rerolls : Nat := 0
  /-- Items that wait for a decision. -/
  found : List Item := []
  /-- Ticks of help for a hero without health. -/
  help : Nat := 0
  /-- All enemy shots within this distance end after this tick. -/
  wipe : Nat := 0
  /-- The names of all weapons so far, with the damage and the uses of each. -/
  sources : Array String := #[]
  dealt : Array Nat := #[]
  uses : Array Nat := #[]
  /-- The damage from each kind of enemy, in the order of the game. -/
  taken : Array Nat := #[]
  kills : Nat := 0
  grazes : Nat := 0
  mended : Nat := 0
  /-- The ticks of the game at which the hero lost a life. -/
  falls : List Nat := []
  deriving Inhabited
@[inline] def Hero.up (h : Hero) : Bool := 0 < h.health
def Hero.at_ (h : Hero) : Point := (h.x,h.y)
def Hero.rank (h : Hero) (name : String) : Nat := h.picks.countP (·.1 == name)

/-- A pickup on the ground. `to` is the hero to whom it flies. -/
structure Loot where
  kind : Nat
  x : Int
  y : Int
  /-- The tick of the game at which it came. -/
  born : Nat := 0
  to : Option Nat := none
  deriving Repr, Inhabited

inductive End where
  | won
  | dead
  /-- A stage reached its limit of ticks. -/
  | late
  deriving Repr, DecidableEq, Inhabited

/-- `time` counts the ticks of the stage and `all` those of the game. -/
structure World where
  stage : Nat := 0
  time : Nat := 0
  all : Nat := 0
  heroes : Array Hero
  foes : Array Enemy := #[]
  /-- The shots of the heroes and those of the enemies. -/
  shots : Array Ball := #[]
  balls : Array Ball := #[]
  loot : Array Loot := #[]
  dice : Lab.Dice
  uid : Nat := 0
  over : Option End := none
  /-- The kills of each kind of enemy. -/
  slain : Array Nat := #[]
  /-- The ticks at which each stage ended. -/
  ends : Array Nat := #[]
  /-- The most enemies and the most enemy shots at one time. -/
  crowd : Nat := 0
  hail : Nat := 0
  /-- The ways around walls of a stage with `paths`, one map for each radius. -/
  maps : Array Way := #[]
  /-- Free numbers for `Rules.twist`. -/
  notes : Array Int := #[]
  deriving Inhabited

/-- One hit on an enemy, for `Rules.harm`. -/
structure Hit where
  damage : Nat
  kind : String
  foe : Foe
  statuses : List Active
  percent : Nat

/-- The usual rule for a hit on an enemy: the percents of its kind and of the statuses, and then the armor. At least one point is left. A default with a name stays compiled in a file that Lean interprets. -/
def Hit.usual (h : Hit) : Nat := if h.damage = 0 then 0 else max 1 (Condition.over h.statuses (·.takes) (part h.damage (h.foe.takes h.kind))-h.foe.armor)
/-- The usual rule for a hit on a hero. At least one point is left. -/
def block (damage armor : Nat) : Nat := if damage = 0 then 0 else max 1 (damage-armor)

/-- The rules of all stages. The defaults suit a game in which an experience bar grows by a constant part.
* `levels` gives the points from one level to the next one.
* `harm` is the health that a hit takes from an enemy. Change it for elements that work together.
* `guard` is the health that a hit takes from a hero, from the damage and the armor.
* `twist` runs after each tick. It can change everything, for example a floor that becomes smaller or a meter for combos. -/
structure Rules where
  levels : Nat → Nat := fun n => 5+5*n
  /-- The number of upgrades in an offer, and the offers that a hero can change in one game. -/
  offer : Nat := 3
  /-- Offers at the start of the game. -/
  first : Nat := 0
  rerolls : Nat := 0
  /-- The number of different upgrades that a hero can own of a family. A family without an entry has no limit. -/
  room : List (String × Nat) := []
  harm : Hit → Nat := Hit.usual
  guard : Nat → Nat → Nat := block
  /-- All heroes get the points of a pickup, not only the hero who took it. -/
  shared : Bool := true
  /-- A hero who loses a life goes on at the same place with these acts. -/
  fresh : List Act := [.safe 60,.clear 1000000]
  /-- Another hero within this distance for so many ticks brings a hero without health back. -/
  raise : Option (Nat × Nat) := none
  /-- Percent of health that each hero after the first one adds to all enemies. -/
  party : Nat := 0
  /-- Half of the width and of the height of the screen. Weapons and players see only this part. -/
  view : Nat × Nat := (100000,100000)
  /-- The most enemies at one time. Groups that come later do not enter. -/
  most : Nat := 400
  /-- An enemy farther away than this comes back on the other side of the hero. -/
  leash : Option Nat := none
  /-- Enemies push each other apart. -/
  crowds : Bool := true
  /-- A shot that passes the hero within this distance gives this fuel. -/
  graze : Nat × Nat := (0,0)
  /-- The speed of a pickup that flies to a hero, and the distance at which a hero takes it. -/
  pull : Nat := 1000
  grab : Nat := 100
  twist : Option (World → World) := none
  deriving Inhabited

end Horde

/-- A game: its enemies, pickups, upgrades, gear, stages and rules. -/
structure Horde where
  foes : Array Horde.Foe
  pickups : Array Horde.Pickup := #[]
  upgrades : Array Horde.Upgrade := #[]
  bases : Array Horde.Base := #[]
  affixes : Array Horde.Affix := #[]
  stages : Array Horde.Stage
  rules : Horde.Rules := {}
  deriving Inhabited

namespace Horde
def stage (g : @& Horde) (k : Nat) : Stage := g.stages.getD k default

/-! ## A copy for each worker -/

/-- The same game in new memory. Workers that read the same objects wait for each other, so each worker of a sample plays with an own copy. -/
def own (g : Horde) : Horde := anew g

/-- The nearest enemy within `most` of a place that `ok` accepts, and the first one of equal distances. -/
@[specialize] def nearest (foes : @& Array Enemy) (x y : Int) (most : Nat) (ok : Enemy → Bool) : Option Nat :=
  let r := foes.size.fold (init := (0,most*most+1)) fun i h best =>
    let e := foes[i]
    let d := square (e.x-x) (e.y-y)
    if d < best.2 && ok e then (i+1,d) else best
  if r.1 = 0 then none else some (r.1-1)
/-- The nearest hero with health. -/
def nearestHero (heroes : @& Array Hero) (x y : Int) : Option Nat :=
  let r := heroes.size.fold (init := (0,0)) fun i h best =>
    let e := heroes[i]
    if !e.up then best else
    let d := square (e.x-x) (e.y-y)
    if best.1 = 0 || d < best.2 then (i+1,d) else best
  if r.1 = 0 then none else some (r.1-1)

end Gamelib.Horde
