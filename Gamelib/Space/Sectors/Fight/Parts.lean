import Gamelib.Core.Decimal
import Gamelib.Space.Sectors.Site

/-! The parts of a fight on a level of `Sectors`: effects, layers of protection, attacks, guns with or without a magazine, powers with a cooldown, items, enemies, the skill of a computer player, the rules
for several heroes and the reports. The brief gives all names and numbers. `Sectors.Fight` plays them. -/

namespace Gamelib.Sectors.Fight

/-! ## The parts of a fight -/

/-- A change of a hero or an enemy for some time: a shield, a poison, a slow step, a stun, a stronger hand. The defaults change nothing. Several effects multiply. -/
structure Effect where
  name : String
  /-- The part of all damage that still hurts the body. -/
  takes : Float := 1
  /-- The part of the damage of a floor that still hurts the body. -/
  floors : Float := 1
  /-- The body does this multiple of its damage, a blast and its rays excepted. For a hero it holds only for guns with one of `marks`, or for all guns without marks. -/
  deals : Float := 1
  marks : List String := []
  /-- The multiple of the speed. An enemy waits longer between two steps. -/
  speed : Float := 1
  /-- The body does nothing at all. -/
  holds : Bool := false
  /-- Aimed shots at the body go wrong by up to this angle in radians. -/
  blur : Float := 0
  /-- The body gets this much health after each such number of ticks, or loses it if the number is negative. Layers do not stop the loss. -/
  pulse : Option (Nat × Int) := none
  deriving Repr, Inhabited
/-- An effect on a body. Without `left` it stays until the end of the life. `by_` is the number of the body that gave it, and nothing stands for the body itself. -/
structure Active where
  effect : Effect
  left : Option Nat := none
  by_ : Option Nat := none
  deriving Repr, Inhabited
/-- Add an effect. It replaces an effect of the same name, so two of them do not add up. -/
def Active.add (l : List Active) (a : Active) : List Active := a :: l.filter (·.effect.name != a.effect.name)
def Active.next (l : List Active) : List Active := if l.isEmpty then l else l.filterMap fun a => match a.left with
  | none => some a
  | some n => if n ≤ 1 then none else some {a with left := some (n-1)}
def Active.over (l : List Active) (f : Effect → Float) : Float := if l.isEmpty then 1 else l.foldl (fun x a => x*f a.effect) 1
def Active.blur (l : List Active) : Float := if l.isEmpty then 0 else l.foldl (fun x a => x + a.effect.blur) 0
def Active.held (l : List Active) : Bool := l.any (·.effect.holds)

/-- Points come back: after `wait` ticks without damage, `gain` points on each tick that `every` divides. -/
structure Regrowth where
  wait : Nat
  every : Nat
  gain : Nat := 1
  deriving Repr, Inhabited, DecidableEq
/-- The tick lets points grow. `hurt` is the tick after the last damage, and zero stands for no damage at all. -/
def Regrowth.due (r : Regrowth) (now hurt : Nat) : Bool := now%(max 1 r.every) = 0 && (hurt = 0 || hurt + r.wait ≤ now)

/-- Protection over the health, such as an armor or a shield. It takes `part` of each damage and pays for it with its points. -/
structure Layer where
  name : String
  points : Nat
  most : Nat := points
  part : Float := 1
  heals : Option Regrowth := none
  deriving Repr, Inhabited
/-- The layers after a damage and the rest of it. The first layer takes its part first. -/
def Layer.absorb (l : Array Layer) (n : Nat) : Array Layer × Nat := if l.isEmpty then (l,n) else l.foldl (init := (#[],n)) fun (out,n) x =>
  let k := min x.points (min n (n.real*x.part).floor.toUInt64.toNat)
  (out.push {x with points := x.points-k},n-k)
def Layer.grow (l : Array Layer) (now hurt : Nat) : Array Layer := if l.all (·.heals.isNone) then l else l.map fun x =>
  match x.heals with | some r => if x.points < x.most && r.due now hurt then {x with points := min x.most (x.points+r.gain)} else x | none => x
/-- The points of the layers that stop all damage. -/
def Layer.whole (l : Array Layer) : Nat := if l.isEmpty then 0 else ((l.filter fun x => 1 ≤ x.part).map (·.points)).sum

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
  /-- A hit and the blast give this effect for a number of ticks. -/
  inflicts : Option (Effect × Nat) := none
  deriving Repr, Inhabited
def Strike.mean (s : Strike) : Float := (s.times*(s.sides+1)).real/2

/-- One thing that a power does. -/
inductive Act where
  /-- The hero gets an effect for a number of ticks. -/
  | gain (effect : Effect) (ticks : Nat)
  /-- The hero gets health. -/
  | mend (health : Nat)
  /-- The hero gets points in the layer with this name. -/
  | patch (layer : String) (points : Nat)
  /-- The hero moves with this speed for a number of ticks in the direction of its step. -/
  | dash (speed : Float) (ticks : Nat)
  /-- An attack at once. Its frames do not count. -/
  | cast (strike : Strike)
  deriving Repr, Inhabited
/-- The moment in which a computer player uses a power. -/
inductive Moment where
  /-- The hero has a target within this distance. -/
  | near (distance : Float)
  /-- At least this number of enemies or rivals see the hero or stand in its view. -/
  | crowd (number : Nat)
  /-- The health or the layers that come back are low. -/
  | weak
  /-- A ball comes near. -/
  | ball
  deriving Repr, Inhabited
/-- A power of the hero that comes back by itself. All acts happen on one tick. -/
structure Power where
  name : String
  acts : List Act
  moment : Moment
  /-- Ticks until one use is back. -/
  cool : Nat
  /-- The hero can keep this number of uses. -/
  uses : Nat := 1
  /-- The hands of the hero are busy for this number of ticks. -/
  busy : Nat := 0
  deriving Repr, Inhabited

/-- What the hero carries. -/
structure Pack where
  health : Nat
  /-- The health that counts as whole. Items can give more. A hero with less than a half of it is weak. -/
  most : Nat := 100
  heals : Option Regrowth := none
  layers : Array Layer := #[]
  ammo : Array Nat
  guns : Array Bool
  /-- The rounds in the magazine of each gun. Without a number the magazine is full. -/
  loaded : Array (Option Nat) := #[]
  held : List String := []
  effects : List Active := []
  powers : Array Power := #[]
  deriving Repr, Inhabited
def Pack.gain (p : Pack) (e : Effect) (left : Option Nat := none) : Pack := {p with effects := Active.add p.effects {effect := e, left}}
def Pack.has (p : Pack) (effect : String) : Bool := p.effects.any (·.effect.name == effect)
def Pack.shield (p : Pack) (layer : String) : Nat := ((p.layers.find? (·.name == layer)).map (·.points)).getD 0
/-- The hero has less than half of its health, or less than a third of a layer that comes back. -/
def Pack.weak (p : Pack) : Bool := 2*p.health < p.most || p.layers.any fun l => l.heals.isSome && 3*l.points < l.most
/-- Rest gives something back to the hero. -/
def Pack.rests (p : Pack) : Bool := (p.heals.isSome && p.health < p.most) || p.layers.any fun l => l.heals.isSome && l.points < l.most

/-- `ammo` is the number of its kind of ammunition, `cost` the rounds of one shot, and `cool` the pause after the last shot. -/
structure Gun where
  name : String
  ammo : Option Nat := none
  cost : Nat := 1
  strike : Strike
  cool : Nat := 0
  /-- The first shot after a pause has no error. -/
  steady : Bool := false
  /-- Marks for effects that change only some guns. -/
  marks : List String := []
  /-- The gun shoots from a magazine with this number of rounds, and a reload takes `reload` ticks. The magazine takes its rounds from `ammo`. A gun without `ammo` always finds new rounds. -/
  magazine : Option Nat := none
  reload : Nat := 0
  /-- Ticks until this gun is in the hands. -/
  swap : Nat := 32
  /-- Nobody hears the shot. -/
  quiet : Bool := false
  deriving Repr, Inhabited
def Gun.cycle (g : Gun) : Nat := (g.strike.frames.map (·.1)).sum
def Gun.shots (g : Gun) : Nat := (g.strike.frames.map (·.2)).sum

/-- The blast of its ball. -/
def Strike.blast (s : Strike) : Nat := match s.reach with | .flight _ b => b | _ => 0
def Gun.blast (g : Gun) : Nat := g.strike.blast
/-- The rounds that the hero can still shoot with gun number `k`, and a very large number for a gun that needs none. -/
def Pack.rounds (p : Pack) (g : Gun) (k : Nat) : Nat := match g.ammo with
  | some a => p.ammo[a]! + match g.magazine with | some n => (p.loaded[k]?.join).getD n | none => 0
  | none => 1000000
/-- The rounds that the gun can shoot before a reload. -/
def Pack.ready (p : Pack) (g : Gun) (k : Nat) : Nat := match g.magazine with | some n => (p.loaded[k]?.join).getD n | none => p.rounds g k
/-- Take the rounds of one shot. -/
def Pack.spend (p : Pack) (g : Gun) (k : Nat) : Pack := match g.magazine,g.ammo with
  | some _,_ => {p with loaded := (p.loaded ++ Array.replicate (k+1-p.loaded.size) none).set! k (some (p.ready g k - g.cost))}
  | none,some a => {p with ammo := p.ammo.modify a (· - g.cost)}
  | none,none => p
/-- Fill the magazine. -/
def Pack.reload (p : Pack) (g : Gun) (k : Nat) : Pack := match g.magazine with
  | none => p
  | some n =>
    let have_ := p.ready g k
    let more := match g.ammo with | some a => min (n-have_) p.ammo[a]! | none => n-have_
    {p with loaded := (p.loaded ++ Array.replicate (k+1-p.loaded.size) none).set! k (some (have_+more)), ammo := match g.ammo with | some a => p.ammo.modify a (· - more) | none => p.ammo}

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
  layers : Array Layer := #[]
  stride : Float
  beat : Nat
  radius : Float
  height : Float
  pain : Nat
  flinch : Nat
  near : Option Strike := none
  /-- The attack `near` starts at this distance between the middle of the enemy and the side of the target. -/
  claw : Float := 44
  far : Option Strike := none
  urge : Float → Nat := fun _ => 0
  flies : Bool := false
  /-- On half of its turns it looks for a step out of the view of its target. -/
  covers : Bool := false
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

/-- A hero who bends down is this high. It does not walk or shoot, and it stands up after a reload, a rest or a hit. -/
structure Crouch where
  height : Float
  eye : Float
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
  /-- Heroes can bend down behind a low wall. -/
  crouch : Option Crouch := none
  /-- The height of the guns over the feet, and the greatest distances of a view and of a straight shot. -/
  muzzle : Float := 36
  view : Float := 1600
  range : Float := 2048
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
  /-- Without a target, the hero waits until its health or its layers are back. -/
  rests : Bool := true
  /-- The hero uses its powers. -/
  casts : Bool := true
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
  /-- The damage before the layers from each kind of enemy. The empty name stands for floors and for own blasts. -/
  hurts : List (String × Nat)
  killed : Nat
  /-- The room in which the level ends for the hero. -/
  place : String
  at_ : Spot
  /-- The damage before the layers in each room. -/
  wounds : List (String × Nat) := []
  /-- For each gun, and after them for each power, the shots, pellets or blows and the hits. -/
  fired : Array Nat := #[]
  hits : Array Nat := #[]
  /-- Ticks with a target in view. -/
  fought : Nat := 0
  /-- The number of hits of an enemy by the blast of a thing, such as a barrel. -/
  caught : Nat := 0
  /-- The number of uses of each power, and of reloads. -/
  used : Array Nat := #[]
  reloads : Nat := 0
  /-- Ticks behind a low wall. -/
  crouched : Nat := 0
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
