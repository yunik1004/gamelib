import Gamelib.Core.Decimal
import Gamelib.Space.FlatGround
import Gamelib.Space.Road
import Gamelib.Time.Spacetime.Basic

/-! Towers against waves of enemies, one tick at a time in whole numbers.

A designer writes enemies, towers, skills, waves and maps as data. `Rules` holds the few parts that need a function: where an enemy walks, what damage passes and which enemy a tower takes.
So one engine plays fixed roads, walls that change the way, towers that help their neighbors and enemies without any road. `Gamelib.Simulation.Siege.Ways` has rules for these cases.

`Siege.step` plays one tick. `run_append` and `run_frames` prove that pauses and double speed change nothing. `account` explains each coin, and `pace_pos` proves that no slow stops an enemy.
All results are exact and repeat on each machine. Lengths are centimeters, and the designer chooses the length of a tick.

Limits: damage arrives in the tick of the shot. Enemies do not push each other. A skill stands for a hero, because no unit of the player walks. -/

namespace Gamelib.Siege

/-- A place on the ground in centimeters. -/
abbrev Cell := Int × Int

def Cell.within (a b : Cell) (r : Nat) : Bool := (a.1-b.1)*(a.1-b.1)+(a.2-b.2)*(a.2-b.2) ≤ ((r*r : Nat) : Int)
def Cell.far (a b : Cell) : Nat := FlatGround.root ((a.1-b.1)*(a.1-b.1)+(a.2-b.2)*(a.2-b.2)).toNat

/-- A way as places with `grain` centimeters between them. -/
structure Way where
  points : Array Cell
  grain : Nat := 50
  deriving Repr, DecidableEq, Inhabited

def Way.length (w : Way) : Nat := w.points.size*w.grain
/-- The place after `gone` centimeters. After the end it is the last place. -/
def Way.at_ (w : Way) (gone : Nat) : Cell := (w.points[min (gone/w.grain) (w.points.size-1)]?).getD (0,0)
/-- Join corners with lines. A line can lose one centimeter, because its length is a whole number. -/
def Way.through (corners : List Cell) (grain : Nat := 50) : Way := Id.run do
  let mut out := #[]
  let mut carry := 0
  if grain = 0 then return ⟨#[],1⟩
  for (a,b) in corners.zip (corners.drop 1) do
    let n := a.far b
    let mut s := carry
    for _ in [0:n/grain+1] do
      if n ≤ s then break
      out := out.push (a.1+(b.1-a.1)*s/n,a.2+(b.2-a.2)*s/n)
      s := s+grain
    carry := s-n
  return ⟨out,grain⟩
/-- The middle line of a road. The height does not count. -/
def Way.ofRoad (l : Road.Lane) (grain : Nat := 50) : Way := ⟨(l.grid (grain.real/100)).map fun p => (p.1,p.2.1),max 1 grain⟩

/-! ## Data of a game -/

/-- An enemy that strikes stands still while a tower with health is in range, and hits the nearest one. -/
structure Strike where
  damage : Nat
  every : Nat
  range : Nat
  deriving Repr, DecidableEq, Inhabited

/-- `speed` counts centimeters for each tick. `cost` is the number of lives that a leak takes. `layer` is a free word such as "air". `taken` gives the percent of damage that passes for each kind, and 100 for a kind without an entry.
`moods` holds pairs: below this percent of its health the enemy walks with this percent of its speed. The last fitting pair counts. -/
structure Foe where
  name : String
  health : Nat
  speed : Nat
  bounty : Nat
  cost : Nat := 1
  layer : String := "ground"
  taken : List (String × Nat) := []
  moods : List (Nat × Nat) := []
  strike : Option Strike := none
  deriving Repr, DecidableEq, Inhabited
def Foe.takes (f : Foe) (harm : String) : Nat := (f.taken.lookup harm).getD 100

/-- `slow` is a percent of the speed for `hold` ticks. -/
structure Effect where
  damage : Nat := 0
  harm : String := ""
  slow : Nat := 0
  hold : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Which enemies one shot hits. `ball` adds all enemies near the target. `all` takes all enemies in range. `chain` jumps up to `count` times to the nearest enemy that it has not hit, at most `jump` centimeters far, and each jump keeps `keep` percent of the damage. -/
inductive Spread where
  | one
  | ball (radius : Nat)
  | all
  | chain (count jump keep : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The enemy that a tower takes: the least way to the goal, the longest one, the greatest or the least health, or the least distance to the tower. -/
inductive Aim where | first | last | strong | weak | near deriving Repr, DecidableEq, Inhabited

/-- What a tower gives to other towers in its range, in percent of their numbers. `pace` over 100 makes them shoot more often. Of several auras the best one counts for each number, so they do not add up. -/
structure Aura where
  damage : Nat := 100
  range : Nat := 100
  pace : Nat := 100
  deriving Repr, DecidableEq, Inhabited

/-- One stage of a tower. It shoots each `every` ticks. Zero means that it never shoots, as a wall or a drum does. `income` is gold at the end of each wave. A stage without `health` cannot be hit. -/
structure Stage where
  name : String
  price : Nat
  every : Nat := 0
  range : Nat := 0
  effect : Effect := {}
  spread : Spread := .one
  aim : Aim := .first
  layers : List String := ["ground"]
  aura : Option Aura := none
  income : Nat := 0
  health : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- `next` lists for each stage the stages that an upgrade can reach, so upgrades can form any tree. A tower starts with stage zero. A tower that `blocks` stands in the way of enemies, if the rules look at it. -/
structure Tower where
  name : String
  stages : Array Stage
  next : List (List Nat) := []
  blocks : Bool := false
  deriving Repr, DecidableEq, Inhabited
def Tower.stage (t : Tower) (k : Nat) : Stage := (t.stages[k]?).getD default

/-- A skill of the player works at any place and rests for `wait` ticks after a use. -/
structure Skill where
  name : String
  effect : Effect
  spread : Spread := .ball 200
  wait : Nat
  deriving Repr, DecidableEq, Inhabited

/-- `count` enemies with `gap` ticks between them, `delay` ticks after the start of the wave. `foe` and `way` are positions in the lists of the game and of the map. Each pack has its own clock, so packs can overlap. -/
structure Pack where
  foe : Nat
  way : Nat := 0
  count : Nat := 1
  gap : Nat := 1
  delay : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- A map. `pads` are the places for towers. `growth` is the percent of health that each wave adds to the wave before, and `power` is the percent of the listed health. `offer` limits the towers, and an empty list allows all of them.
`stars` lists the lives that a player must keep for each star. -/
structure Field where
  name : String := ""
  ways : List Way := []
  pads : Array Cell
  waves : List (List Pack)
  gold : Nat
  lives : Nat := 20
  growth : Nat := 0
  power : Nat := 100
  offer : List Nat := []
  stars : List Nat := [1]
  /-- The first wave waits for the first tower and comes `rest` ticks after it. -/
  waits : Bool := false
  deriving Repr, DecidableEq, Inhabited

end Siege

/-- The rules of all maps. A sale returns `refund` percent of all prices of a tower. The player gets `clear` gold after each wave. The next wave comes `rest` ticks after the last enemy. A player who calls it before that gets `early` gold, and it comes after `ready` ticks.
No slow takes more than `slowest` percent of the speed. -/
structure Siege where
  foes : List Siege.Foe
  towers : List Siege.Tower
  skills : List Siege.Skill := []
  refund : Nat := 60
  clear : Nat := 0
  rest : Nat := 50
  early : Nat := 0
  ready : Nat := 10
  slowest : Nat := 80
  deriving Repr, DecidableEq, Inhabited

namespace Siege
def tower (g : Siege) (k : Nat) : Tower := (g.towers[k]?).getD default

/-! ## The state of a game -/

/-- `long` is the length of the first way of this enemy. `gone` counts from the start of the present way. -/
structure Walker where
  foe : Foe
  way : Way
  at_ : Cell
  gone : Nat := 0
  long : Nat := 0
  health : Nat
  full : Nat
  slow : Nat := 0
  until_ : Nat := 0
  ready : Nat := 0
  deriving Repr, Inhabited
/-- Centimeters to the goal. -/
def Walker.rest (w : Walker) : Nat := w.way.length-w.gone

/-- A tower on a pad. `boost` holds what auras give, and `reach` is the range with it. -/
structure Post where
  pad : Nat
  at_ : Cell
  tower : Nat
  level : Nat := 0
  stage : Stage
  spent : Nat
  ready : Nat := 0
  hurt : Nat := 0
  boost : Aura := {}
  reach : Nat := 0
  deriving Repr, Inhabited

inductive Act where
  | build (tower : Nat)
  /-- Change to this stage of the tree. -/
  | up (stage : Nat)
  | sell
  deriving Repr, DecidableEq, Inhabited
structure Order where
  pad : Nat
  act : Act
  deriving Repr, DecidableEq, Inhabited
/-- What a player can do in one tick. `call` asks for the next wave after the last enemy of this wave has entered. -/
inductive Command where
  | order (o : Order)
  | cast (skill : Nat) (at_ : Cell)
  | call
  deriving Repr, DecidableEq, Inhabited

/-- Orders of the player with their money. -/
inductive Deal where
  | built (pad tower price : Nat)
  | raised (pad stage price : Nat)
  | sold (pad back : Nat)
  /-- Not enough gold, no such pad or stage, or a tower that would close the last way. -/
  | refused (o : Order)
  deriving Repr, DecidableEq, Inhabited
def Deal.gold : Deal → Int | .built _ _ p | .raised _ _ p => -(p : Int) | .sold _ b => b | .refused _ => 0

inductive Event where
  | began (wave : Nat)
  | entered (foe : String)
  /-- `hits` counts the enemies, and `dealt` is the health that they lost. -/
  | shot (pad tower stage hits dealt : Nat)
  | cast (skill hits dealt : Nat)
  | slain (foe : String) (bounty : Nat)
  | leaked (foe : String) (cost : Nat)
  | struck (pad damage : Nat)
  | fell (pad : Nat)
  /-- The end of a wave. `gold` is the money before the reward. -/
  | cleared (wave gold reward : Nat)
  | won
  | lost
  deriving Repr, DecidableEq, Inhabited
/-- The gold that an event brings. -/
def Event.gain : Event → Nat | .slain _ b => b | .cleared _ _ r => r | _ => 0

/-- `land` is what the rules know about the ground, for example the distances in a maze. `begins` is the tick in which the present wave starts. `over` tells whether a finished game was won. -/
structure World (S : Type) where
  time : Nat := 0
  gold : Nat
  lives : Nat
  wave : Nat := 0
  begins : Nat
  queue : List (Nat × Foe × Nat)
  /-- The waves that come later. -/
  later : List (List (Nat × Foe × Nat))
  walkers : Array Walker := #[]
  posts : Array Post := #[]
  /-- The tick from which each skill can be used. -/
  skills : Array Nat
  casts : List (Nat × Cell) := []
  called : Bool := false
  /-- No tower stood yet, and the first wave waits for one. -/
  waits : Bool := false
  land : S
  over : Option Bool := none
  deriving Repr, Inhabited

/-- The parts of a game that a designer writes as functions. `S` is the type of the knowledge about the ground.
* `survey` reads the ground from the pads and the towers on them. With `live` it runs again after each change of the towers, and enemies then take a new way with `again`.
* `enter` gives the way of a new enemy from a gate. An enemy without a way does not enter.
* `fits` and `again` protect the game from a closed way: an order is refused if `fits` is false or if an enemy on the ground has no way.
* `hurt` is the health that an effect takes. `merge` joins a running slow with a new one, in this order.
* `rank` compares enemies for a tower. The greatest number is the target, and the oldest enemy wins a tie. -/
structure Rules (S : Type) where
  survey : List (Nat × Tower) → S
  enter : S → Nat → Foe → Option Way
  live : Bool := false
  fits : S → Bool := fun _ => true
  again : S → Foe → Cell → Option Way := fun _ _ _ => none
  hurt : Foe → Effect → Nat := fun f e => if e.damage = 0 then 0 else max 1 (e.damage*f.takes e.harm/100)
  merge : Nat → Nat → Nat := max
  rank : Post → Walker → Int := fun p w => match p.stage.aim with
    | .first => -(w.rest : Int)
    | .last => w.rest
    | .strong => w.health
    | .weak => -(w.health : Int)
    | .near => -(p.at_.far w.at_ : Int)

/-- Centimeters in one tick. A slow never stops an enemy that can walk. -/
def pace (speed slow slowest : Nat) : Nat := if speed = 0 then 0 else max 1 (speed*(100-min slow slowest)/100)
theorem pace_pos {speed slow slowest : Nat} (h : 0 < speed) : 0 < pace speed slow slowest := by unfold pace; split <;> omega
/-- No slow takes more than the limit of the rules. -/
theorem pace_least {speed slow slowest : Nat} : speed*(100-slowest)/100 ≤ pace speed slow slowest := by
  unfold pace
  split
  · simp_all
  · exact Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))) (Nat.le_max_right ..)

variable {S : Type}

/-- The enemies of a wave with their ticks, in the order of the ticks. -/
def spawns (g : Siege) (f : Field) (k : Nat) (wave : List Pack) : List (Nat × Foe × Nat) :=
  (wave.flatMap fun p => match g.foes[p.foe]? with
    | none => []
    | some foe => (List.range p.count).map fun i => (p.delay+i*p.gap,{foe with health := foe.health*f.power*(100+f.growth)^k/100^(k+1)},p.way)).mergeSort fun a b => a.1 ≤ b.1

def start (g : Siege) (r : Rules S) (f : Field) : World S :=
  let waves := f.waves.zipIdx.map fun (w,k) => g.spawns f k w
  {gold := f.gold, lives := f.lives, begins := g.rest, queue := waves.headD [], later := waves.drop 1, skills := (g.skills.map fun _ => 0).toArray, land := r.survey [], waits := f.waits
   over := if f.waves.isEmpty then some true else none}

end Gamelib.Siege
