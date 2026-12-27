import Gamelib.Space.Sectors.Site

/-! The parts of a fight on a level of `Sectors`: attacks, guns, items, enemies, the skill of a computer player, the rules for several heroes and the reports. `Sectors.Fight` plays them. -/

namespace Gamelib.Sectors.Fight

/-! ## The parts of a fight -/

/-- How damage travels. `spread` is the greatest error in radians, as the difference of two random numbers. -/
inductive Reach where
  | touch (length : Float)
  | line (spread : Float)
  | flight (speed : Float) (blast : Nat)
  /-- The attack always hits a target that the enemy still sees, and it bursts there. -/
  | sight (blast : Nat)
  /-- The attack sends out a reserve of this kind. -/
  | birth (kin : String)
  deriving Repr, Inhabited

/-- The damage of one hit is `times` multiplied by a random number from one to `sides`. Each entry of `frames` holds its ticks and the number of attacks at its start. -/
structure Strike where
  times : Nat
  sides : Nat
  reach : Reach
  count : Nat := 1
  frames : Array (Nat × Nat)
  /-- The attack goes on from this entry as long as the enemy sees its target. -/
  held : Option Nat := none
  /-- A ball turns toward its target by this angle on each tick. -/
  follows : Float := 0
  /-- The ball of the hero ends in this number of rays from the hero over a quarter of a circle. Each ray does `rayDamage`. -/
  rays : Nat := 0
  rayDamage : Nat := 0
  deriving Repr, Inhabited
def Strike.mean (s : Strike) : Float := (s.times*(s.sides+1)).toFloat/2

/-- The powers of the hero that end after a number of ticks. -/
structure Powers where
  /-- No damage at all. -/
  whole : Nat := 0
  /-- Enemies aim worse. -/
  dim : Nat := 0
  /-- Floors do no damage. -/
  suit : Nat := 0
  deriving Repr, Inhabited, DecidableEq
def Powers.next (p : Powers) : Powers := ⟨p.whole-1,p.dim-1,p.suit-1⟩

/-- What the hero carries. Each armor point saves a part of the damage. `strong` multiplies the damage of the guns with `brawn`. -/
structure Pack where
  health : Nat
  armor : Nat := 0
  save : Float := 0
  ammo : Array Nat
  guns : Array Bool
  held : List String := []
  strong : Nat := 1
  powers : Powers := {}
  deriving Repr, Inhabited

/-- `ammo` is the number of its kind of ammunition, and `cool` the pause after the last shot. -/
structure Gun where
  name : String
  ammo : Option Nat := none
  cost : Nat := 1
  strike : Strike
  cool : Nat := 0
  /-- The first shot after a pause has no error. -/
  steady : Bool := false
  brawn : Bool := false
  deriving Repr, Inhabited
def Gun.cycle (g : Gun) : Nat := (g.strike.frames.map (·.1)).sum
def Gun.shots (g : Gun) : Nat := (g.strike.frames.map (·.2)).sum

/-- The blast of its ball. -/
def Gun.blast (g : Gun) : Nat := match g.strike.reach with | .flight _ b => b | _ => 0

/-- An item. `use` gives `none` if the hero has no need of it. -/
structure Drop where
  name : String
  use : Pack → Option Pack
  heals : Bool := false
  deriving Inhabited

/-- An enemy. A step of `stride` units takes `beat` ticks. A random number below 256 under `pain` stops it for `flinch` ticks, and one under `urge distance` starts an attack
from a distance. Shots do not hurt others of the same `kin`. A foe with no stride is a thing, such as a barrel. -/
structure Foe where
  name : String
  kin : String
  health : Nat
  stride : Float
  beat : Nat
  radius : Float
  height : Float
  pain : Nat
  flinch : Nat
  near : Option Strike := none
  far : Option Strike := none
  urge : Float → Nat := fun _ => 0
  flies : Bool := false
  /-- The attack from a distance is a flight of the own body. -/
  charges : Bool := false
  /-- A blast does nothing. -/
  firm : Bool := false
  /-- The blast at its death. -/
  burst : Nat := 0
  /-- It raises dead enemies next to it, and nobody turns against it. -/
  raises : Bool := false
  /-- Another enemy can raise it. -/
  rises : Bool := true
  drop : Option Drop := none
  deriving Inhabited

structure Post where
  foe : Foe
  at_ : Spot
  /-- Only sight wakes it. -/
  deaf : Bool := false
  /-- The enemy is not on the level until a `birth` sends it out. It does not count as killed. -/
  reserve : Bool := false
  deriving Inhabited

/-- A switch, or a fact that is true after the death of all enemies in `slain`. -/
structure Trigger where
  fact : String
  at_ : Spot
  needs : List String := []
  slain : List String := []
  deriving Repr, Inhabited

/-- One level with its way: the facts in `stops` in their order and then the exit. An item gives the fact of its name. -/
structure Stage where
  site : Site
  start : Spot
  exit : Spot
  posts : Array Post
  loot : Array (Drop × Spot)
  triggers : Array Trigger := #[]
  stops : List String := []
  /-- All damage to the hero is multiplied by this number. -/
  hurt : Float := 1
  /-- The enemies attack without pauses. -/
  fierce : Bool := false
  /-- Ticks until a door is open, and ticks for which it stays open. -/
  doors : Nat × Nat := (26,150)
  /-- The hero pushes with this acceleration to the front and to the side, and the ground keeps this part of the speed. -/
  push : Float × Float := (50/32,40/32)
  grip : Float := 29/32
  /-- Ticks between two hits of a floor. -/
  burn : Nat := 32
  /-- A dead enemy can come back at its first place after this number of ticks. Then each 32nd tick brings it back with a chance of 5 of 256. -/
  back : Option Nat := none
  deriving Inhabited

/-- The skill of a computer player: ticks before it answers something new, the greatest error of its aim in radians, how many of 100 decisions avoid shots, and the turn in one tick. -/
structure Player where
  react : Nat
  aim : Float
  dodge : Nat
  turn : Float
  /-- The hero visits secret rooms with items near its way. -/
  seeks : Bool := false
  /-- The hero shoots at a thing with a blast beside an enemy. -/
  tricks : Bool := true
  /-- The hero prefers places that few enemies see, above all with little health. -/
  covers : Bool := true
  deriving Repr, Inhabited

inductive End where
  | won
  | dead
  /-- No way leads on. -/
  | stuck
  | late
  deriving Repr, DecidableEq, Inhabited

structure Report where
  ending : End
  ticks : Nat
  pack : Pack
  /-- The damage before armor from each kind of enemy. The empty name stands for floors and for own blasts. -/
  hurts : List (String × Nat)
  killed : Nat
  /-- The room in which the level ends for the hero. -/
  place : String
  at_ : Spot
  /-- The damage before armor in each room. -/
  wounds : List (String × Nat) := []
  /-- For each gun, the shots, pellets or blows and the hits. -/
  fired : Array Nat := #[]
  hits : Array Nat := #[]
  /-- Ticks with a target in view. -/
  fought : Nat := 0
  /-- The number of hits of an enemy by the blast of a thing, such as a barrel. -/
  caught : Nat := 0
  /-- The times that the hero went back to a saved moment. -/
  loads : Nat := 0
  deriving Repr, Inhabited
def Report.lost (r : Report) : Nat := (r.hurts.map (·.2)).sum

/-! ## Several heroes -/

/-- The rules of a game with several heroes. All heroes use the same facts: a key or a switch of one of them counts for all. A hero who comes back gets `fresh` and the facts of the game. -/
structure Rules where
  /-- The places at which heroes start and come back. Without them all start at the start of the stage. -/
  starts : Array Spot := #[]
  fresh : Pack
  /-- The heroes fight each other. The exit does not end the game, and the secret rooms are no secret. -/
  versus : Bool := false
  /-- A shot of a friend does this part of its damage. -/
  friendly : Float := 1
  /-- A dead hero comes back after this number of ticks. In a fight between heroes it stands at a free place far from all living others, and else at its own start or the next free one. -/
  back : Option Nat := none
  /-- In a fight between heroes, chance chooses among this number of the farthest places. With one, everybody can foretell the place. -/
  far : Nat := 1
  /-- In a fight between heroes the game ends as won with this number of frags. -/
  frags : Option Nat := none
  /-- An item of the stage comes back after this number of ticks, if `renews` holds for its name. -/
  renew : Option Nat := none
  renews : String → Bool := fun _ => true
  /-- An item with this name stays on the floor. Each hero takes it once in a life. -/
  stays : String → Bool := fun _ => false
  deriving Inhabited

/-- The death of a hero. `by_` is the number of another hero, or nothing for an enemy, a floor or an own blast, which `own` tells apart. -/
structure Fall where
  tick : Nat
  /-- The tick at which this life began, and the number of its start. -/
  born : Nat
  start : Nat
  by_ : Option Nat := none
  own : Bool := false
  deriving Repr, Inhabited, DecidableEq

/-- What one hero of several did. A kill counts the enemies, and a frag the other heroes. An own kill in a fight between heroes takes one frag. -/
structure Member where
  report : Report
  kills : Nat
  frags : Int
  falls : List Fall
  deriving Repr, Inhabited

/-- The end of a game with several heroes. `late` is the usual end of a fight between heroes with a limit of time. -/
structure Match where
  ending : End
  ticks : Nat
  heroes : Array Member
  deriving Repr, Inhabited
def Match.falls (m : Match) : List Fall := m.heroes.toList.flatMap (·.falls)

/-- A stage with its heroes. -/
structure Game extends Stage where
  guns : Array Gun
  players : Array Player
  rules : Rules
  deriving Inhabited

end Gamelib.Sectors.Fight
