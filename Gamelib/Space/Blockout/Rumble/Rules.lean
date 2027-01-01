import Gamelib.Core.Decimal
import Gamelib.Space.Blockout.Basic

/-! The rules of a physical brawl: fighters, blows, weapons, storms, wind, sleep, grabs, the goal and the result of a round, and the numbers that need no round. -/

namespace Gamelib.Blockout

/-! ## Fighters, weapons and dangers -/

/-- One attack with the body or with a weapon. It hits `windup` seconds after its start, and the fighter rests for `recover` seconds afterwards.
It reaches bodies whose edge is at most `reach` from the center of the fighter and that lie within `degrees` around the aim. With `single` it hits only the nearest one.
`daze` takes wits from the target. A target without wits is knocked out. `push` divided by the mass of the target is the speed that the hit adds, and `lift` is the
share of this speed that goes up too. The target cannot act for `stagger` seconds. The fighter runs forward with `lunge` during the windup.
`effort` is the energy that the attack costs. -/
structure Rumble.Blow where
  name : String
  reach : Float := 1
  degrees : Float := 90
  windup : Float := 0.25
  recover : Float := 0.35
  effort : Float := 10
  daze : Float := 20
  push : Float := 150
  lift : Float := 0.2
  stagger : Float := 0.35
  lunge : Float := 0
  single : Bool := false
  deriving Repr, BEq, Inhabited

/-- A character. `body` gives the size, the mass and the speed. `strength` is the mass that the fighter can just lift over the head. `wits` and `energy` are
full at the start. The energy grows by `breath` per second while the fighter does not strike. The wits grow by `calm` per second after two
seconds without a hit. -/
structure Rumble.Brawler where
  name : String
  body : Runner := {}
  strength : Float := 80
  wits : Float := 100
  energy : Float := 100
  breath : Float := 15
  calm : Float := 5
  blows : List Blow
  deriving Repr, BEq, Inhabited

/-- A weapon that lies around. The owner can use its blow in place of the own ones. It breaks after `uses` hits. A fighter who falls asleep drops it for ten seconds. The owner walks with the share `pace` of the speed. -/
structure Rumble.Weapon where
  name : String
  blow : Blow
  uses : Nat := 5
  pace : Float := 1
  deriving Repr, BEq, Inhabited

/-- A place where a weapon appears `first` seconds after the start, and again `every` seconds after a fighter took it. -/
structure Rumble.Drop where
  weapon : Weapon
  at_ : Vec
  first : Float := 5
  every : Float := 20
  deriving Repr, Inhabited

/-- A storm that closes in. Its free circle shrinks from `wide` to `narrow` meters between `first` and `last`. The dice choose one of the `ends` as its center.
A fighter who has spent `bear` seconds outside in total leaves the round. The time in the arms of somebody else does not count. -/
structure Rumble.Storm where
  ends : List Vec
  wide : Float
  narrow : Float := 0
  first : Float := 15
  last : Float := 60
  bear : Float := 4
  deriving Repr, Inhabited

/-- Wind that blows for `lasts` seconds, first at `first` and then each `every` seconds. On the ground it carries a body of 60 kilograms along with the speed `drift`, like a
belt. Heavier bodies move less. In the air it adds twice this speed in each second. Fighters see it `warn` seconds before. -/
structure Rumble.Gust where
  drift : Vec
  first : Float := 10
  every : Float := 15
  lasts : Float := 3
  warn : Float := 1.5
  deriving Repr, Inhabited

/-- The rules of a knockout. The first one lasts `base` seconds, and each later one in the same round lasts `more` seconds longer, up to `most`. A hit during the sleep does not make it
longer. The fighter wakes with the share `wake` of the wits. For `shield` seconds after this no hit takes wits from the fighter and nobody can grab the fighter. -/
structure Rumble.Sleep where
  base : Float := 4
  more : Float := 1
  most : Float := 8
  wake : Float := 0.6
  shield : Float := 2
  deriving Repr, BEq, Inhabited

/-- The rules of a grab. The arms reach `reach` meters from edge to edge. A fighter who is awake breaks free after `hold` seconds, times the ratio of the two strengths. Somebody who sleeps cannot break free. A holder with enough
strength carries a sleeping body over the head. Otherwise the body drags on the ground. Somebody who is awake resists, so the pace of the holder and the throw have only the share `awake`. A body with the mass of the own strength takes away the share `load` of
the speed and flies away with `hurl` meters per second. A lighter one flies faster, up to `most`. A thrown body also rises with 40 percent of its speed. After a hold the
holder waits `rest` seconds for the next one. -/
structure Rumble.Grip where
  reach : Float := 0.5
  hold : Float := 2
  load : Float := 0.5
  hurl : Float := 5
  most : Float := 9
  awake : Float := 0.5
  rest : Float := 1.5
  effort : Float := 15
  deriving Repr, BEq, Inhabited

/-- The goal of a round.
* `last` ends when one fighter or one team is left. Nobody returns.
* `haul` ends when a team has `need` items in its nest. Zone `k` belongs to team `k`. Each item starts at a place of `pile` and has the mass `mass`. A hit makes the carrier drop it.
  A team can take items from another nest. A fighter who leaves the arena returns to the start after `back` seconds. Team `k` begins with `ahead[k]` items that count and that nobody can take.
  Use them for a smaller team. -/
inductive Rumble.Goal where
  | last
  | haul (pile : List Vec) (nests : Array Zone) (mass : Float) (need : Nat) (back : Float := 5) (ahead : Array Nat := #[])
  deriving Repr, Inhabited

/-- An arena with its rules. A solid with `hurts` takes `crush` wits. The round stops after `time` seconds without a winner, or with the team that has the most items. The speed of a
fighter comes from the character, and `level.runner` counts only for the checks of the level. `credit` is the time after a hit or a throw during which a fall counts for the attacker.
At the beginning each start moves by up to `scatter` meters along both axes if there is ground, so a rate does not depend on the exact place. -/
structure Rumble where
  name : String
  level : Blockout
  starts : Array Vec
  goal : Rumble.Goal := .last
  drops : List Rumble.Drop := []
  storm : Option Rumble.Storm := none
  gusts : List Rumble.Gust := []
  sleep : Rumble.Sleep := {}
  grip : Rumble.Grip := {}
  crush : Float := 60
  time : Float := 120
  credit : Float := 3
  scatter : Float := 1
  deriving Repr, Inhabited

/-- A simple computer player. It decides each `delay` seconds, and its direction is wrong by up to `aim` degrees. In `care` of 100 decisions it looks at the ground, the storm and the
trains ahead for `look` seconds. In `grab` of 100 chances it grabs somebody who is awake. It always grabs a sleeping body within reach if `finish` of 100 chances say so, and carries it to the nearest edge.
In `wild` of 100 decisions it runs anywhere. In `grudge` of 100 decisions it goes for the leader of the match.
In `hides` of 100 decisions it runs anywhere and does nothing to the others. A pilot with 100 never attacks and never stands still, so it is hard to catch. -/
structure Rumble.Pilot where
  delay : Float := 0.25
  aim : Float := 15
  care : Nat := 90
  look : Float := 1.2
  grab : Nat := 15
  finish : Nat := 80
  wild : Nat := 0
  grudge : Nat := 0
  hides : Nat := 0
  deriving Repr, BEq, Inhabited

/-- A player of a round. Without a team everybody else is an opponent. -/
structure Rumble.Seat where
  fighter : Rumble.Brawler
  pilot : Rumble.Pilot := {}
  team : Option Nat := none
  /-- The number of the start. Without it seat `i` begins at start `i`. Set it for teams of different sizes, so that nobody begins beside the nest of the other team. -/
  start : Option Nat := none
  deriving Repr, Inhabited

/-! ## The result of a round -/

/-- Why a fighter left. `beaten` names the last attacker, whose hit, hold or throw was at most `credit` seconds ago. `danger` stands for the storm, the wind, a train or a floor that is gone. `slip` is an own mistake. -/
inductive Rumble.Exit where
  | beaten (by_ : Nat)
  | danger
  | slip
  deriving Repr, BEq, DecidableEq, Inhabited

/-- One knockout: the fighter, its start, its planned end and the attacker. -/
structure Rumble.Nap where
  who : Nat
  from_ : Float
  until_ : Float
  by_ : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- One use of a weapon by one owner. `outs` counts the fighters who left because of the owner while the owner had it, or up to `credit` seconds after its last hit. -/
structure Rumble.Pickup where
  weapon : String
  who : Nat
  time : Float
  hits : Nat := 0
  naps : Nat := 0
  outs : Nat := 0
  deriving Repr, BEq, Inhabited

/-- The result of a round. `side` is the team of each seat, or a number of its own. `won` is the side that won. It is `none` if the last fighters leave in the same step or if the time ends without a
winner. `out` lists who left in order, with the time and the reason. In a round with `haul` a fighter can leave more than once. `nests` counts the items. -/
structure Rumble.Round where
  won : Option Nat := none
  time : Float := 0
  /-- The time ended before the goal. -/
  stalled : Bool := false
  side : Array Nat := #[]
  out : List (Nat × Float × Exit) := []
  naps : List Nap := []
  pickups : List Pickup := []
  /-- Hits of each seat by the name of the blow. -/
  hits : List (Nat × String) := []
  grabs : Nat := 0
  /-- Grabs that ended because the target broke free. -/
  freed : Nat := 0
  throws : Nat := 0
  nests : List Nat := []
  deriving Repr, Inhabited

namespace Rumble

/-! ## Numbers that need no round -/

/-- The speed that a hit gives to a body of this mass. -/
def Blow.speed (b : Blow) (mass : Float) : Float := b.push/(max 1 mass)

/-- Meters that a hit moves a standing body on flat ground. The body flies, slides while it cannot act and then stops. It is an estimate for `gravity` and the
grip of the ground, and in the tests a body goes 55 to 90 percent of this way. On ice the way is much longer, because the body still slides when it can act again. -/
def Blow.shoves (b : Blow) (r : Runner) (gravity : Float := 18) (grip : Float := 1) : Float :=
  let v := b.speed r.mass
  let air := 2*b.lift*v/(max 0.1 gravity)
  let brake := max 0.01 (0.2*r.accel*grip)
  let slide := max 0 (min (v/brake) (b.stagger - air))
  let left := v - brake*slide
  v*air + v*slide - brake*slide*slide/2 + left*left/(2*max 0.01 (r.accel*grip))

/-- The speed of a throw. -/
def Grip.throw (g : Grip) (strength mass : Float) (asleep : Bool := true) : Float := min g.most (g.hurl*strength/(max 1 mass))*(if asleep then 1 else g.awake)

/-- Seconds until somebody who is awake breaks free. -/
def Grip.frees (g : Grip) (holder target : Brawler) : Float := g.hold*holder.strength/(max 1 target.strength)

/-- The seconds of the knockout number `n`, counted from zero. -/
def Sleep.lasts (s : Sleep) (n : Nat) : Float := min (max s.base s.most) (s.base + s.more*n.real)

/-- The fewest hits of one blow that knock the target out, and the seconds from the start of the first one to the last hit. -/
def Blow.toSleep (b : Blow) (wits : Float) : Nat × Float :=
  if b.daze ≤ 0 then (0,1e9) else
    let n := max 1 (parts (wits/b.daze) 1000)
    (n,n.real*(b.windup + b.recover) - b.recover)

/-- The same fighter with other wits, energy, strength and pushes. Use it to help a smaller team or a new player. -/
def Brawler.scale (f : Brawler) (tough strong : Float) : Brawler :=
  {f with wits := f.wits*tough,energy := f.energy*tough,strength := f.strength*strong,blows := f.blows.map fun b => {b with push := b.push*strong,daze := b.daze*strong}}

/-- The free radius of the storm at a time. -/
def Storm.radius (s : Storm) (now : Float) : Float :=
  if now ≤ s.first then s.wide else if s.last ≤ now then s.narrow else s.wide + (s.narrow - s.wide)*(now - s.first)/(s.last - s.first)

/-- The time since the start of the blow of the wind that is or was the last one. -/
def Gust.age (g : Gust) (now : Float) : Float :=
  if now < g.first then -1 else let t := (now - g.first)/(max 0.1 g.every); (t - t.floor)*max 0.1 g.every

def Gust.blows (g : Gust) (now : Float) : Bool := let t := g.age now; 0 ≤ t && t < g.lasts

end Gamelib.Blockout.Rumble
