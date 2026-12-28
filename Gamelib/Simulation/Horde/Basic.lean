import Gamelib.Simulation.Projectile

/-! The parts of a fight of a few heroes against many enemies and many shots, seen from above: statuses, shots, weapons, powers, enemies, pickups, upgrades, gear and stages. All of them are data. An upgrade is a
function on the `Kit` of a hero, so it can change every number and every weapon.

All numbers are whole. Choose a small unit of length, for example one hundredth of a pixel, because a speed of less than about fifty units in a tick has a coarse direction. A full turn has 3600 parts,
the zero points along the first axis, and a quarter turn points along the second one. A percent of 100 changes nothing. -/

namespace Gamelib.Horde
export FlatGround (Point Box sin cos square root length angle heading scaled swing veer touches part)
export Projectile (Motion Shard Split Shot Ball Lift)

/-! ## Statuses -/

/-- The hero and the weapon that get the damage of a status in the report. -/
structure Giver where
  owner : Nat := 0
  source : Nat := 0
  deriving Repr, DecidableEq, Inhabited
/-- A status on a hero or an enemy. `pace` works for heroes only, because the volleys of an enemy follow the clock of its phase. -/
abbrev Active := Condition.Active Giver

/-! ## Shots and weapons -/

/-- The direction of a volley. -/
inductive Aim where
  /-- To the nearest body of the other side. -/
  | nearest
  /-- To a body of the other side by chance. -/
  | anyone
  /-- Where the owner walks. -/
  | ahead
  /-- Where the player aims. An enemy uses `nearest`. -/
  | hand
  /-- Always this angle. -/
  | fixed (angle : Int)
  /-- By chance. -/
  | random
  deriving Repr, DecidableEq, Inhabited

/-- Who starts a weapon: the weapon itself, the player who holds the trigger, or the player who uses a power. -/
inductive Hand where | auto | held | power deriving Repr, DecidableEq, Inhabited

/-- The moment in which a computer player uses a power. -/
inductive Moment where
  /-- No free way leads away from the next hit. -/
  | danger
  /-- This number of enemies is within this distance. -/
  | crowd (count distance : Nat)
  /-- An enemy is within this distance. -/
  | target (distance : Nat)
  /-- Less than this percent of the health is left. -/
  | weak (percent : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- What a power does to its hero. -/
inductive Act where
  /-- Move in the direction of the walk with this speed. -/
  | dash (speed ticks : Nat)
  /-- Nothing hurts the hero. -/
  | safe (ticks : Nat)
  | mend (health : Nat)
  /-- Take all enemy shots within this distance away. -/
  | clear (distance : Nat)
  | gain (status : Condition)
  deriving Repr, DecidableEq, Inhabited

/-- A weapon of a hero or an attack of an enemy. One use has `burst` volleys with `gap` ticks between them, and a volley has `count` shots. A ring has the spread `3600/count`. A spiral has a `spin`, which turns each volley further.
`count = 0` is a power without a shot. -/
structure Weapon where
  name : String
  marks : List String := []
  shot : Shot := {}
  count : Nat := 1
  /-- The angle between two shots of a volley. Its middle has the direction of `aim`. -/
  spread : Nat := 0
  aim : Aim := .nearest
  spin : Int := 0
  /-- The greatest error of the direction. -/
  jitter : Nat := 0
  /-- Ticks from one use to the next one, and ticks before the first one. -/
  every : Nat
  first : Nat := 0
  burst : Nat := 1
  gap : Nat := 1
  /-- The weapon waits until a body is within this distance. Zero does not wait. -/
  range : Nat := 0
  /-- The shot starts at this distance from its owner, on the line of its direction, or at the target with `drops`. -/
  muzzle : Nat := 0
  drops : Bool := false
  hand : Hand := .auto
  moment : Moment := .target 1000000
  /-- The price of one use. -/
  cost : Nat := 0
  /-- The uses that a hero has at the start of each life, if they do not come back by themselves. -/
  stock : Option Nat := none
  acts : List Act := []
  deriving Repr, DecidableEq, Inhabited

/-! ## Heroes -/

/-- Everything that a hero is and carries. Upgrades and gear change it. -/
structure Kit where
  health : Nat
  speed : Nat
  /-- The disk that can be hit. -/
  radius : Nat
  weapons : Array Weapon := #[]
  /-- Percent of the speed with slow steps. -/
  focus : Nat := 50
  /-- The hero gets one health back each so many ticks. Zero gives nothing back. -/
  regrow : Nat := 0
  armor : Nat := 0
  /-- Percents for all weapons: damage, pace, size and time of the shots. -/
  might : Nat := 100
  pace : Nat := 100
  size : Nat := 100
  lasts : Nat := 100
  /-- More damage in percent for weapons with a mark. -/
  boosts : List (String × Nat) := []
  /-- More shots in each volley and more bodies for each shot. A weapon without a spread does not get more shots. A full ring stays a full ring. -/
  more : Nat := 0
  pierce : Nat := 0
  /-- The chance and the percent of a critical hit. -/
  crit : Nat := 0
  critical : Nat := 200
  /-- Of all damage that the hero does, so many of 1000 parts come back as health. -/
  leech : Nat := 0
  /-- Pickups within this distance fly to the hero. -/
  magnet : Nat := 0
  /-- Percent of the experience. -/
  wit : Nat := 100
  /-- The most fuel for powers, and the ticks for one point. -/
  fuel : Nat := 0
  refuel : Nat := 0
  /-- Ticks without damage after a hit. -/
  mercy : Nat := 10
  /-- Lives after the first one. -/
  lives : Nat := 0
  deriving Repr, DecidableEq, Inhabited

namespace Kit
/-- Change the weapons with a name or a mark. -/
def tune (k : Kit) (name : String) (f : Weapon → Weapon) : Kit := {k with weapons := k.weapons.map fun w => if w.name == name || w.marks.contains name then f w else w}
def arm (k : Kit) (w : Weapon) : Kit := {k with weapons := k.weapons.push w}
def drop (k : Kit) (name : String) : Kit := {k with weapons := k.weapons.filter (·.name != name)}
def has (k : Kit) (name : String) : Bool := k.weapons.any (·.name == name)
def boost (k : Kit) (w : Weapon) : Nat := if k.boosts.isEmpty then k.might else k.boosts.foldl (fun n (m,p) => if w.marks.contains m then n+p else n) k.might

/-- Ticks between two uses. -/
def wait (k : Kit) (w : Weapon) : Nat := if k.pace = 100 then max 1 w.every else max 1 (w.every*100/max 1 k.pace)
/-- Shots in one volley. -/
def shots (k : Kit) (w : Weapon) : Nat := if w.count = 0 then 0 else if w.spread = 0 then w.count else w.count+k.more

/-- A rough guess of the damage in 1000 ticks against a loose crowd. It counts each shot, its passes and its blast as hits. Computer players without a plan compare kits with it. -/
def force (k : Kit) : Nat := k.weapons.foldl (init := 0) fun n w =>
  let s := w.shot
  let one := part (s.damage+(s.status.map fun t => (-t.pulse).toNat*t.ticks/max 1 t.every).getD 0) (k.boost w)
  let wide := part s.radius k.size
  let times := if 0 < s.pulse then (part s.life k.lasts+s.pulse-1)/s.pulse*(1+wide/400) else min 6 (1+s.pierce+k.pierce+s.chain)
  let extra := part (s.blastDamage*(1+part s.blast k.size/400)) (k.boost w) + (s.splits.map fun p => part (p.shard.damage*p.count) (k.boost w)*(if 0 < p.shard.pulse then p.shard.life/p.shard.pulse else 1)).getD 0
  let hit := one*times+extra
  n+(hit+hit*k.crit*(k.critical-100)/10000)*(k.shots w)*w.burst*1000/k.wait w
/-- A rough guess of the damage that kills the hero, with the health that comes back in 1000 ticks. -/
def body (k : Kit) : Nat := (k.health+(if k.regrow = 0 then 0 else 1000/k.regrow))*(10+k.armor)/10*(k.lives+1)
end Kit

/-! ## Enemies -/

/-- What the function of an enemy can read: the ticks of the present phase, its place, the nearest hero and its health in percent. -/
structure Scene where
  age : Nat
  at_ : Point
  hero : Point
  percent : Nat
  deriving Repr, Inhabited

/-- How an enemy moves. -/
inductive Gait where
  | still
  | chase
  /-- Go near and stay at this distance. -/
  | keep (distance : Nat)
  /-- Go near. Within `distance`, stand for `warn` ticks, then rush with `speed` for `ticks` to the place that the hero had at the end of the warning, and rest for `rest` ticks. -/
  | charge (distance warn speed ticks rest : Nat)
  /-- Move by the same way in each tick. -/
  | drift (way : Point)
  /-- Go from place to place, and then to the first one again. -/
  | path (places : Array Point)
  /-- The way of one tick. It counts as it is and does not use `speed`. -/
  | own (way : Scene → Point)
  deriving Inhabited

/-- A stage of a boss. It starts when the health falls below `below` percent. -/
structure Phase where
  below : Nat
  gait : Gait
  speed : Nat
  weapons : Array Weapon
  /-- Nothing hurts the enemy for so many ticks at the start of the phase. -/
  safe : Nat := 0
  /-- All enemy shots end at the start of the phase. -/
  clears : Bool := true
  deriving Inhabited

structure Foe where
  name : String
  health : Nat
  radius : Nat
  speed : Nat := 0
  /-- Damage of a touch. -/
  touch : Nat := 0
  gait : Gait := .chase
  weapons : Array Weapon := #[]
  phases : List Phase := []
  armor : Nat := 0
  /-- Percent of the damage of a kind that hurts. A kind without an entry has 100. -/
  taken : List (String × Nat) := []
  /-- Percent of each shove that moves the enemy. -/
  light : Nat := 100
  /-- Names of pickups with their chance in 1000 deaths. More than 1000 give a sure one and the chance of a further one. -/
  drops : List (String × Nat) := []
  /-- The name and the number of new enemies at its death. -/
  births : Option (String × Nat) := none
  /-- It goes away after so many ticks. -/
  leaves : Option Nat := none
  /-- It passes walls. -/
  flies : Bool := false
  deriving Inhabited
def Foe.takes (f : Foe) (kind : String) : Nat := if f.taken.isEmpty then 100 else (f.taken.lookup kind).getD 100

/-! ## Pickups, upgrades and gear -/

inductive Gift where
  | wit (points : Nat)
  | mend (health : Nat)
  | gold (coins : Nat)
  | fuel (points : Nat)
  /-- All pickups fly to the hero. -/
  | pull
  /-- Damage to all enemies on the screen. -/
  | storm (damage : Nat)
  /-- An offer of upgrades, as after a new level. -/
  | offer
  /-- An item by chance. -/
  | item
  deriving Repr, DecidableEq, Inhabited

structure Pickup where
  name : String
  gifts : List Gift
  /-- It goes away after so many ticks. -/
  stays : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- An upgrade that a hero can take up to `most` times. `apply` gets the rank of the copy, from one on. Each list of `needs` asks for one of its entries: a name and its least rank.
`Perk` has the same idea for upgrades with one copy and one place for each slot. Here a family can have room for several upgrades with ranks. -/
structure Upgrade where
  name : String
  family : String := ""
  most : Nat := 1
  weight : Nat := 1
  needs : List (List (String × Nat)) := []
  /-- The hero can take none of these after this upgrade. -/
  closes : List String := []
  apply : Nat → Kit → Kit
  text : String := ""
  deriving Inhabited

/-- A kind of item for one slot. `rolls` is the number of its affixes. -/
structure Base where
  name : String
  slot : String
  weight : Nat := 1
  rolls : Nat := 0
  apply : Kit → Kit := id
  deriving Inhabited
/-- A random part of an item. `apply` gets a number from `low` to `high`. Without `slots` it fits every item. -/
structure Affix where
  name : String
  weight : Nat := 1
  low : Nat
  high : Nat
  slots : List String := []
  apply : Nat → Kit → Kit
  deriving Inhabited
/-- An item: the number of its base, and the number and the value of each affix. -/
structure Item where
  base : Nat
  rolls : List (Nat × Nat) := []
  deriving Repr, DecidableEq, Inhabited

/-! ## Stages -/

inductive Place where
  /-- At this distance from a hero, in a direction by chance. In an arena, the place moves to its nearest free point. -/
  | around (distance : Nat)
  /-- All enemies of one group in a ring around a hero. -/
  | ring (distance : Nat)
  /-- At this place. The others of the group follow with this way between them. -/
  | at_ (place : Point) (step : Point := (0,0))
  /-- Anywhere in the arena, at least this far from each hero, if chance finds such a place. -/
  | inside (distance : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Groups of `count` enemies at the tick `from_`, and then each `every` ticks up to `until_`. No group comes while `cap` enemies of this kind live. -/
structure Spawn where
  foe : String
  from_ : Nat := 0
  until_ : Nat := from_
  every : Nat := 1
  count : Nat := 1
  place : Place := .around 1000
  cap : Option Nat := none
  deriving Repr, DecidableEq, Inhabited
/-- The number of groups that this entry can send. -/
def Spawn.groups (s : Spawn) : Nat := (s.until_-s.from_)/max 1 s.every+1

inductive Goal where
  /-- Live until this tick. -/
  | survive (ticks : Nat)
  /-- All entries of the schedule have ended and no enemy lives. -/
  | clear
  /-- An enemy with this name dies. -/
  | slay (foe : String)
  deriving Repr, DecidableEq, Inhabited

/-- One hundred percent at each tick. -/
def whole (_ : Nat) : Nat := 100
/-- One room, one screen or one timed run. Without an arena the ground has no end. `power`, `rage` and `rush` give the percent of the health, the damage and the speed of an enemy that comes at a tick. `offers` is the number of
offers at the end. `late` ends the game without a result. -/
structure Stage extends FlatGround where
  name : String := ""
  starts : Array Point := #[(0,0)]
  spawns : List Spawn
  goal : Goal
  power : Nat → Nat := whole
  rage : Nat → Nat := whole
  rush : Nat → Nat := whole
  offers : Nat := 0
  /-- The side of the squares in which enemies on the ground and computer players look for ways around walls. Without it, a body only slides along a wall. It needs an arena. -/
  paths : Option Nat := none
  late : Nat := 100000
  deriving Inhabited

end Gamelib.Horde
