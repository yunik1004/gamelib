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
  /-- The own aimed shots of the body go wrong by up to this angle in radians, as after a blow at the eyes. -/
  dizzy : Float := 0
  /-- The body gets this much health after each such number of ticks, or loses it if the number is negative. Layers do not stop the loss. -/
  pulse : Option (Nat × Int) := none
  /-- Other heroes and enemies see the body only up to this distance. -/
  hides : Option Float := none
  /-- The effect ends with the next own shot or attack of a power. -/
  breaks : Bool := false
  /-- The hero cannot use its powers. -/
  mutes : Bool := false
  /-- The hero rises with this speed up to this height over the ground and stays there, as with a jetpack. It needs `Stage.air`. -/
  soars : Option (Float × Float) := none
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
def Active.sum (l : List Active) (f : Effect → Float) : Float := if l.isEmpty then 0 else l.foldl (fun x a => x + f a.effect) 0
/-- The greatest error that the effects of two bodies add to an aimed shot of the first one at the second one. -/
def Active.astray (shooter target : List Active) : Float := Active.sum shooter (·.dizzy) + Active.sum target (·.blur)
/-- Nobody sees a body with these effects from this distance. -/
def Active.hidden (l : List Active) (distance : Float) : Bool := l.any fun a => a.effect.hides.any (· < distance)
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
  /-- The attack gives health to a friend and hurts nobody. It needs the reach `touch`, or `sight` for any distance, and it never misses. -/
  mends : Bool := false
  /-- A straight shot does all damage up to the first distance, this last part of it from the second distance on, and a value between them on the way. -/
  fades : Option (Float × Float × Float) := none
  /-- The multiple of the damage of a straight shot at the head. The skill of the player says how often it hits the head. -/
  crit : Float := 1
  /-- The multiple of the damage of a straight shot or a blow at the back of a hero. -/
  behind : Float := 1
  /-- A hit or a blast pushes a hero away and up with these speeds. The blast of the own ball pushes too, and less at its edge. It needs `Stage.air`. -/
  push : Float × Float := (0,0)
  /-- A ball loses this speed upwards on each tick, as a thrown grenade does. The thrower aims above the target. -/
  arc : Float := 0
  deriving Repr, Inhabited
/-- The part of the damage at a distance. -/
def Strike.fade (s : Strike) (d : Float) : Float := match s.fades with
  | none => 1
  | some (a,b,k) => if d ≤ a then 1 else if b ≤ d then k else 1-(1-k)*(d-a)/(b-a)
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
  /-- The hero and its friends within this distance and in its view get an effect. -/
  | share (radius : Float) (effect : Effect) (ticks : Nat)
  /-- The hero and its friends within this distance and in its view get health. -/
  | aid (radius : Float) (health : Nat)
  /-- The nearest dead friend within this distance stands up at the place of its death. -/
  | raise (radius : Float)
  /-- A reserve of this kind comes to the side of the hero, such as a turret or a wall of light. It stands this far before the hero, and it leaves after a number of ticks. A new one replaces the old one of the same hero. -/
  | build (kin : String) (ahead : Float) (ticks : Option Nat)
  /-- The hero jumps with these speeds up and in the direction of its step. It needs `Stage.air`. -/
  | leap (up ahead : Float)
  deriving Repr, Inhabited
/-- The moment in which a computer player uses a power. In this moment, all attacks, returns, things to build and leaps must be possible,
and one act must be of use: one of these four, health for a wound, points for a layer, an effect that the hero or a friend does not have yet, or a dash.
With `near`, a dash is of use only if something hurt the hero in the last second. -/
inductive Moment where
  /-- The hero has a target within this distance. -/
  | near (distance : Float)
  /-- At least this number of enemies or rivals see the hero or stand in its view. -/
  | crowd (number : Nat)
  /-- The health or the layers that come back are low. -/
  | weak
  /-- A ball comes near. -/
  | ball
  /-- At least this number of friends within the distance have less than half of their health. The hero counts too. -/
  | wounded (number : Nat) (distance : Float)
  /-- At least this number of friends are within the distance, and the hero has a target. -/
  | friends (number : Nat) (distance : Float)
  /-- A dead friend lies within the distance. -/
  | fallen (distance : Float)
  /-- The hero has no target, and its way is longer than the distance. -/
  | travel (distance : Float)
  /-- The hero has no target, stands within this distance of the place that its team needs, and nothing that it has built stands yet. A computer player sets its traps in this moment. -/
  | guard (distance : Float)
  /-- The hero stands before a ledge on its way that is too high for its jumps, and the thing that the power builds is high enough. Such a thing has `Foe.carries`, and `Act.build` puts it at the distance
  zero. A computer player goes this way if no other way is much shorter. -/
  | ledge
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
  /-- The power comes back with this number of points and not with time. A hero gets one point for each point of damage to others and of health for friends, and the points of `Rules.charge`. -/
  charge : Option Nat := none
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
  /-- Shots and balls meet a body with this multiple of the radius. -/
  width : Float := 1
  /-- The names and numbers of the items that the hero keeps for later. -/
  spare : List (String × Nat) := []
  /-- The jumps until the hero must touch the ground again. They need `Stage.air`. -/
  jumps : Nat := 1
  deriving Repr, Inhabited
def Pack.gain (p : Pack) (e : Effect) (left : Option Nat := none) : Pack := {p with effects := Active.add p.effects {effect := e, left}}
def Pack.has (p : Pack) (effect : String) : Bool := p.effects.any (·.effect.name == effect)
def Pack.shield (p : Pack) (layer : String) : Nat := ((p.layers.find? (·.name == layer)).map (·.points)).getD 0
/-- The hero has less than half of its health, or less than a third of a layer that comes back. -/
def Pack.weak (p : Pack) : Bool := 2*p.health < p.most || p.layers.any fun l => l.heals.isSome && 3*l.points < l.most
/-- Rest gives something back to the hero. -/
def Pack.rests (p : Pack) : Bool := (p.heals.isSome && p.health < p.most) || p.layers.any fun l => l.heals.isSome && l.points < l.most

/-- Each shot in a row makes the error of the aim greater by `more` radians, up to `most`. After `rest` ticks without a shot the aim is calm again. -/
structure Kick where
  more : Float
  most : Float
  rest : Nat
  deriving Repr, Inhabited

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
  kick : Option Kick := none
  /-- The distance from the target at which a computer player wants to fight with this gun. Without it, the kind of the attack gives a distance. -/
  apart : Option Float := none
  deriving Repr, Inhabited
def Gun.cycle (g : Gun) : Nat := (g.strike.frames.map (·.1)).sum
def Gun.shots (g : Gun) : Nat := (g.strike.frames.map (·.2)).sum

/-- The blast of its ball. -/
def Strike.blast (s : Strike) : Nat := match s.reach with | .flight _ b => b | _ => 0
def Gun.blast (g : Gun) : Nat := g.strike.blast
/-- The gun in the hands at the start of a life. -/
def Pack.first (p : Pack) : Nat := (p.guns.toList.findIdx? id).getD 0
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
  /-- A hero that has no need of the item keeps up to this number of them, and uses one later in a quiet moment. That takes `slow` ticks, and damage stops it. `Rules.carries` must list the item. -/
  keep : Nat := 0
  slow : Nat := 0
  /-- The height of the item on a deck. Without it the item lies on the floor of the room. -/
  high : Option Float := none
  deriving Inhabited
def Pack.count (p : Pack) (item : String) : Nat := (p.spare.lookup item).getD 0
def Pack.store (p : Pack) (item : String) (n : Nat) : Pack := {p with spare := if n = 0 then p.spare.filter (·.1 != item) else (item,n) :: p.spare.filter (·.1 != item)}
/-- What the hero does with an item at its feet: it uses it at once, or keeps it. An item that takes time goes into the bag first. -/
def Drop.take (d : Drop) (p : Pack) : Option Pack :=
  if d.slow = 0 then (d.use p).orElse fun _ => if p.count d.name < d.keep then some (p.store d.name (p.count d.name + 1)) else none
  else if p.count d.name < d.keep then some (p.store d.name (p.count d.name + 1)) else none

/-- A thing that heroes drive. The driver and its friends sit in it, and it takes the shots for them. It gains `push` speed on each tick up to `speed` and turns by at most `turn`. At full speed it does `rams` damage to others. -/
structure Ride where
  speed : Float
  push : Float
  seats : Nat := 4
  turn : Float := 0.08
  rams : Nat := 0
  /-- The number of a gun on the thing. The last friend in it shoots with this gun, or the driver alone. It needs no ammunition. The heroes then stay in the thing during a fight. -/
  turret : Option Nat := none
  /-- It drives only on deep water, such as a boat. Without it the thing never drives there. -/
  sails : Bool := false
  deriving Repr, Inhabited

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
  /-- It fights without a step, such as a turret. -/
  stands : Bool := false
  /-- Bodies walk through it, and shots of its own side too, such as a wall of light. -/
  thin : Bool := false
  /-- It bursts by itself as soon as a rival of its builder, or any hero for a thing of the level, is this near. -/
  trips : Option Float := none
  /-- Nobody sees it from a greater distance. -/
  veiled : Option Float := none
  /-- Heroes can stand on it, such as on a crate. If a hero builds it under its own feet, it lifts the hero. It has no stride and needs `Stage.air`. -/
  carries : Bool := false
  /-- Heroes can drive it. It has no stride. -/
  ride : Option Ride := none
  drop : Option Drop := none
  deriving Inhabited

/-- The foe is no mere thing. -/
def Foe.fights (f : Foe) : Bool := 0 < f.stride || f.stands
/-- Nobody walks through it, and it never moves away. -/
def Foe.solid (f : Foe) : Bool := f.stride ≤ 0 && !f.thin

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

/-- Bodies jump and fall. `gravity` is the speed that a falling body gains on each tick, and `jump` the speed at the start of a jump. In the air the hero steers with the part `control` of its push. With
`hurts`, a fall deeper than the first number does the second one as damage for each unit more. Shots then have a height, and an error of the aim goes up and down too. -/
structure Air where
  gravity : Float
  jump : Float
  control : Float := 0.3
  hurts : Option (Float × Float) := none
  deriving Repr, Inhabited
/-- The height of one jump. -/
def Air.rise (a : Air) : Float := a.jump*a.jump/(2*max 1e-6 a.gravity)

/-- Heroes in deep water move with the part `slow` of their push, and only the height `head` of their body is over the water. Without `armed` they do not shoot or use powers there. With `breath` a hero that
an enemy sees dives for up to this number of ticks where the water is deep enough. Nobody sees or shoots a hero under water, and it does not shoot either. The breath comes back twice as fast. -/
structure Swim where
  slow : Float := 0.5
  head : Float := 16
  armed : Bool := false
  breath : Nat := 0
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
  /-- Without it nobody jumps, and a body that leaves an edge stands on the lower floor at once. Prepare the site with the height of the best jump, so computer players find the ways over ledges and gaps. -/
  air : Option Air := none
  /-- The same level, prepared for the body of the things that heroes drive. Without it nobody drives. -/
  roads : Option Site := none
  swim : Swim := {}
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
  /-- How many of 100 hits are hits at the head. -/
  heads : Nat := 0
  /-- At a distance the hero shoots in bursts and waits until its aim is calm. -/
  calms : Bool := true
  /-- The hero plays with its team: it shoots at the targets of its friends, knows what they see, shoots first at rivals who stand at the goal, and keeps a power with a `charge` for a fight of several. -/
  plans : Bool := true
  /-- With `plans`, the hero waits a few seconds for friends before it goes to a place that rivals hold. -/
  groups : Bool := true
  /-- With `plans`, one of three heroes without a long gun goes around the way of the others and comes from another side. -/
  rounds : Bool := true
  /-- With `plans`, the hero waits at a place that its team holds where few ways into the place see it. -/
  lurks : Bool := true
  /-- With `plans`, a hero with a far goal goes on past a far rival and shoots on its way. -/
  strides : Bool := true
  /-- The hero starts its way to the next circle of the ring with this number of ticks in reserve. -/
  care : Nat := 400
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
  /-- The items of the bag that the hero used. -/
  treats : Nat := 0
  /-- Ticks behind a low wall. -/
  crouched : Nat := 0
  /-- The times that the hero went back to a saved moment. -/
  loads : Nat := 0
  deriving Repr, Inhabited
def Report.lost (r : Report) : Nat := (r.hurts.map (·.2)).sum

/-! ## Several heroes -/

/-- A place that a team can take. -/
structure Zone where
  name : String
  at_ : Spot
  reach : Float
  /-- The ticks that one hero needs to take it. -/
  take : Nat
  /-- More heroes take it faster, up to this number. -/
  most : Nat := 1
  /-- The height of a zone on a deck. Then only heroes on the deck or in a jump over it count. -/
  high : Option Float := none
  deriving Repr, Inhabited

/-- What teams play for. Heroes of two teams in one zone block each other. -/
inductive Goal where
  /-- Each team gets a point on each tick for each zone that it holds, and `need` points win. A team that is about to win must wait while a rival stands in one of its zones. -/
  | control (zones : Array Zone) (need : Nat)
  /-- Team 1 takes all zones one after the other. It has `time` ticks and `bonus` more after each zone. At the end of the time team 2 wins as soon as no attacker stands in the zone. -/
  | assault (zones : Array Zone) (time bonus : Nat)
  /-- Team 1 moves a load along a path. The load goes `speed` units on each tick with one attacker within `reach`, and faster with more of them, up to `most`. Without an attacker it goes back with `back`
  units on each tick while a defender stands beside it. It never goes back behind one of the `gates`, which are distances on the path. A gate gives `bonus` more ticks. -/
  | escort (path : Array Spot) (reach speed back : Float) (most : Nat) (gates : List Float) (time bonus : Nat)
  /-- Each team has a flag at its base. A hero who brings the flag of another team to the own base gets a point if the own flag is there. A flag on the floor goes home after `home` ticks or by the touch of its own team. -/
  | flags (bases : Array (Nat × Spot)) (need home : Nat)
  deriving Repr, Inhabited

/-- One step of a ring that gets smaller: the ticks before it moves, the ticks of the move, the new radius, and the damage outside of the ring after each `every` ticks. The damage goes past the layers. -/
structure Ring where
  wait : Nat
  move : Nat
  radius : Float
  hurts : Nat
  every : Nat := 35
  deriving Repr, Inhabited

/-- A plane crosses the level on a straight line at this height. Each team chooses a start by chance, jumps out where the plane is nearest to it, and flies down with at most the speed `glide` to the side and `sink` down. -/
structure Flight where
  height : Float
  speed : Float
  glide : Float
  sink : Float
  deriving Repr, Inhabited

/-- A hero without health lies on the floor while a friend still stands. It loses its last `health` with one point after each `bleeds` ticks. A friend beside it needs `help` ticks and gives it `back` points of health. -/
structure Down where
  health : Nat
  bleeds : Nat
  help : Nat
  back : Nat
  deriving Repr, Inhabited

/-- The team of a start. It counts only while the number of zones or gates that team 1 has taken is between `first` and `last`. -/
structure Home where
  team : Nat
  first : Nat := 0
  last : Nat := 1000000
  /-- The height of a start on a deck. -/
  high : Option Float := none
  deriving Repr, Inhabited

/-- The rules of a game with several heroes. All heroes use the same facts: a key or a switch of one of them counts for all. A hero who comes back gets `fresh` and the facts of the game. -/
structure Rules where
  /-- The places at which heroes start and come back. Without them all start at the start of the stage. -/
  starts : Array Spot := #[]
  fresh : Pack
  /-- The heroes fight each other. The exit does not end the game, and the secret rooms are no secret. -/
  versus : Bool := false
  /-- A shot of a friend does this part of its damage. -/
  friendly : Float := 1
  /-- In each second tick the heroes act and take items in the reverse order, so a low number is no advantage. Without it, the hero with the lower number always comes first. Then only teams take turns with their acts,
  and never with items. -/
  turns : Bool := false
  /-- A dead hero comes back after this number of ticks. In a fight between heroes it stands at a free place far from all living others, and else at its own start or the next free one. -/
  back : Option Nat := none
  /-- Dead heroes wait for the next multiple of this number of ticks after the time in `back`, so friends come back together. -/
  waves : Option Nat := none
  /-- In a fight between heroes, chance chooses among this number of the farthest places. With one, everybody can foretell the place. -/
  far : Nat := 1
  /-- In a fight between heroes the game ends as won with this number of frags. -/
  frags : Option Nat := none
  /-- An item of the stage comes back after this number of ticks, if `renews` holds for its name. -/
  renew : Option Nat := none
  renews : String → Bool := fun _ => true
  /-- An item with this name stays on the floor. Each hero takes it once in a life. -/
  stays : String → Bool := fun _ => false
  /-- The team of each hero in a fight between heroes. Zero or no entry stands for a hero without friends. -/
  teams : Array Nat := #[]
  /-- The pack of each hero. A hero without an entry gets `fresh`. -/
  kits : Array Pack := #[]
  /-- The team of each entry of `starts`. Without an entry, everybody can use the start. -/
  homes : Array Home := #[]
  /-- Shots and balls go through friends. -/
  passes : Bool := false
  /-- A hero sees others up to this distance. -/
  sight : Float := 1e9
  /-- A hero hears the shots of others up to this distance. -/
  earshot : Float := 1e9
  /-- At the start each team lands around one of the `starts` by chance. Two teams use the same one only if there are more teams than starts. -/
  lands : Bool := false
  /-- With `lands`, the teams come from a plane. A team can only choose a start that it reaches, and nobody sees or hurts a hero in the plane. -/
  flight : Option Flight := none
  goal : Option Goal := none
  /-- The steps of a ring. Its first circle holds the whole level, and chance chooses the middle of each next circle inside of the present one. -/
  rings : Array Ring := #[]
  down : Option Down := none
  /-- A hero who stands at one of these places for this number of ticks brings all dead friends back. Each place works once. -/
  calls : Array Spot × Nat := (#[],0)
  /-- Each hero gets this number of points for its powers with a `charge` after each 32 ticks. -/
  charge : Nat := 0
  /-- What a dead hero leaves on the floor. -/
  spill : Pack → List Drop := fun _ => []
  /-- The items that heroes can keep. The first one that helps comes first. -/
  carries : List Drop := []
  /-- A hero follows shots and traces of others only if this holds for its pack. Before that it looks for items. -/
  hunts : Pack → Bool := fun _ => true
  /-- A hero that looks for others or for items walks to a place that is at most this far away, if there is one. -/
  roams : Float := 1e18
  deriving Inhabited
def Rules.teamOf (r : Rules) (h : Nat) : Nat := r.teams[h]?.getD 0
def Rules.packOf (r : Rules) (h : Nat) : Pack := r.kits[h]?.getD r.fresh
/-- Two heroes are friends. A hero is its own friend. -/
def Rules.mates (r : Rules) (a b : Nat) : Bool := a = b || !r.versus || (r.teamOf a != 0 && r.teamOf a = r.teamOf b)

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
  /-- The damage before the layers to others who are no friends, the health that friends got, and the friends that the hero helped up. -/
  dealt : Nat := 0
  healed : Nat := 0
  helped : Nat := 0
  /-- The ticks in a thing that heroes drive, and the tick at which the hero came down from the plane. -/
  rode : Nat := 0
  /-- The ticks in deep water, and the ticks on ropes and ladders. -/
  swam : Nat := 0
  roped : Nat := 0
  landed : Nat := 0
  /-- The number of the last start of this hero in the list of `Rules.starts`. -/
  start : Nat := 0
  deriving Repr, Inhabited

/-- The end of a game with several heroes. `late` is the usual end of a fight between heroes with a limit of time. -/
structure Match where
  ending : End
  ticks : Nat
  heroes : Array Member
  /-- The team that won, or zero without such a team. After the limit of time the team with the most points wins. -/
  victor : Nat := 0
  /-- The points of each team, the entry zero excepted. With `assault` and `escort`, team 1 has the number of zones or the distance of the load. -/
  points : Array Nat := #[]
  /-- With `assault`, the ticks at which team 1 took its zones one after the other. -/
  steps : Array Nat := #[]
  /-- With `assault`, the greatest part of the next zone that team 1 ever had, in ticks of `Zone.take`. It decides between two attacks with the same number of zones. -/
  near : Nat := 0
  deriving Repr, Inhabited
def Match.falls (m : Match) : List Fall := m.heroes.toList.flatMap (·.falls)

/-- A stage with its heroes. -/
structure Game extends Stage where
  guns : Array Gun
  players : Array Player
  rules : Rules
  deriving Inhabited

end Gamelib.Sectors.Fight
