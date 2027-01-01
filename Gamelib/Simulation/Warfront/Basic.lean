import Gamelib.Core.Spawn
import Gamelib.Space.FlatGround.Cells
import Gamelib.Simulation.Siege.Basic
import Gamelib.Simulation.Condition
import Gamelib.Verification.Balance.Players

/-! The parts of a real-time battle of armies: kinds of units and buildings, attacks, moods, powers, orders and the ground. The brief gives all names and numbers.
`Warfront.Tick` plays them. Lengths are centimeters, all numbers are whole, and the designer chooses the length of a tick. -/

namespace Gamelib.Warfront
open Lab (Dice)

/-- A place on the ground in centimeters. -/
abbrev Spot := Siege.Cell
/-- The place after a walk of `step` centimeters from `a` to `b`. Both directions round alike, so exchanged sides stay equal. -/
def Spot.toward (a b : Spot) (step : Nat) : Spot :=
  let d := a.far b
  if d ≤ step then b else (a.1+((b.1-a.1)*step).tdiv d,a.2+((b.2-a.2)*step).tdiv d)
/-- The place after a walk of `step` centimeters straight away from `b`. -/
def Spot.away (a b : Spot) (step : Nat) : Spot :=
  let d := a.far b
  if d = 0 then a else (a.1+((a.1-b.1)*step).tdiv d,a.2+((a.2-b.2)*step).tdiv d)

/-! ## Units -/

/-- An attack. The words for damage and layers are free.
* `every` is the time between the starts of two strikes, and `wind` the time from the start to the shot. A body that dies or is held in that time does not shoot.
* `range` and `least` count from edge to edge. `flies` is the speed of the shot for each tick, and zero hits at once. A shot follows its target. With `homes := false` it flies to the place that the target had, and its `splash` hits whatever stands there.
* `splash` is a radius around the target. The other bodies in it take `edge` percent. `count` targets are hit by one strike.
* `luck` is the chance to hit in percent. `gives` lists moods with their ticks. The striker gets `drains` percent of the damage as health. -/
structure Attack where
  damage : Nat
  harm : String := ""
  every : Nat := 10
  wind : Nat := 0
  range : Nat := 0
  least : Nat := 0
  flies : Nat := 0
  homes : Bool := true
  splash : Nat := 0
  edge : Nat := 100
  count : Nat := 1
  layers : List String := ["ground"]
  luck : Nat := 100
  gives : List (String × Nat) := []
  drains : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- The bodies that an act reaches. The focus is the target of the body or the place of an order. `foes` and `allies` stand around the body itself, and `burst` and `rally` are the foes and the allies around the focus. -/
inductive Area where
  | self | focus | foes (radius : Nat) | allies (radius : Nat) | burst (radius : Nat) | rally (radius : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- One thing that a power does. `leap` moves the body to the focus, at most this far, and `back` moves it away. `taunt` makes the foes in the area strike this body. `own` calls the function `Rules.own` of the design with this word. -/
inductive Act where
  | hurt (damage : Nat) (harm : String) (area : Area)
  | heal (health : Nat) (area : Area)
  | give (mood : String) (ticks : Nat) (area : Area)
  | call (kind : String) (count : Nat)
  | leap (most : Nat)
  | back (most : Nat)
  | shove (distance : Nat) (area : Area)
  | taunt (ticks : Nat) (area : Area)
  | own (word : String)
  deriving Repr, DecidableEq, Inhabited

/-- When a body uses a power by itself. `target` needs a target within the range of the power. `hurt` needs health below this percent, and `ally` an ally within the range whose health is below this percent, who is then the focus. `strike` comes with each such number of strikes.
`order` waits for a command of the player. -/
inductive Moment where
  | target | hurt (percent : Nat) | ally (percent : Nat) | crowd (count radius : Nat) | strike (count : Nat) | death | always | order
  deriving Repr, DecidableEq, Inhabited

/-- A power rests for `cool` ticks after a use and costs `fuel`. The body stands still for `busy` ticks. -/
structure Power where
  name : String
  acts : List Act
  moment : Moment := .target
  range : Nat := 0
  cool : Nat := 0
  fuel : Nat := 0
  busy : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Fuel for powers. A body starts with `start`, holds up to `most`, and gains some with each own strike, with each hit that it takes and after each `every` ticks. -/
structure Tank where
  start : Nat := 0
  most : Nat := 0
  strike : Nat := 0
  hurt : Nat := 0
  every : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- A shield takes damage before the health. After `wait` ticks without damage it gains `gain` points in each tick. -/
structure Shield where
  points : Nat
  wait : Nat := 0
  gain : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Which foe a body takes: the nearest one, or the one with the least or the greatest health. -/
inductive Aim where | near | weak | strong deriving Repr, DecidableEq, Inhabited

/-- A kind of unit, building or hero.
* `plate` takes this number from each hit, and at least one point of damage stays. `hide` is the word that `Rules.passes` compares with the harm of an attack.
* The body uses the first of its attacks that can hit the target. A body without a speed never moves, and `firm` also stops pushes. A `ghost` does not push and is not pushed.
* `prefers` lists tags. Foes with one of them come first, and with `only` no other foe is a target.
* A body with a `veil` is seen only from this distance, except by a body that `finds`.
* `worth` is the price as one number for all comparisons of armies. A body with a `life` is gone after this number of ticks. `heals` holds ticks and health that comes back. -/
structure Kind where
  name : String
  health : Nat
  plate : Nat := 0
  hide : String := ""
  shield : Option Shield := none
  layer : String := "ground"
  speed : Nat := 0
  radius : Nat := 40
  sight : Nat := 700
  attacks : List Attack := []
  powers : Array Power := #[]
  tank : Tank := {}
  aim : Aim := .near
  prefers : List String := []
  only : Bool := false
  tags : List String := []
  worth : Nat := 0
  life : Nat := 0
  heals : Option (Nat × Nat) := none
  firm : Bool := false
  ghost : Bool := false
  veil : Nat := 0
  finds : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- A lasting change by a level, a study, a trait or an item. `health`, `deals`, `speed` and `pace` are percent, and two boosts multiply. `range` and `plate` add up. -/
structure Boost where
  health : Nat := 100
  deals : Nat := 100
  speed : Nat := 100
  pace : Nat := 100
  range : Nat := 0
  plate : Nat := 0
  deriving Repr, DecidableEq, Inhabited
def Boost.also (a b : Boost) : Boost := if a = {} then b else if b = {} then a else
  {health := a.health*b.health/100,deals := a.deals*b.deals/100,speed := a.speed*b.speed/100,pace := a.pace*b.pace/100,range := a.range+b.range,plate := a.plate+b.plate}

/-! ## Ground -/

/-- A field of battle. `rocks` are rectangles with a corner, a width and a depth, and nobody who walks enters them. They stop no shot and no view. `lanes` are ways as corners, from the first side to the second one. `cell` is the grain for ways around rocks. -/
structure Ground where
  wide : Nat
  deep : Nat
  rocks : List (Int × Int × Nat × Nat) := []
  lanes : Array (Array Spot) := #[]
  cell : Nat := 100
  deriving Repr, DecidableEq, Inhabited

namespace Ground
variable (g : Ground)
def inside (p : Spot) : Bool := 0 ≤ p.1 && 0 ≤ p.2 && p.1 ≤ g.wide && p.2 ≤ g.deep
def clamp (p : Spot) : Spot := (max 0 (min g.wide p.1),max 0 (min g.deep p.2))
/-- The same place after an exchange of the sides: a half turn around the middle. -/
def turned (p : Spot) : Spot := (g.wide-p.1,g.deep-p.2)
/-- The corners of a lane in the direction of a side. -/
def way (lane : Nat) (back : Bool) : Array Spot := let l := g.lanes.getD lane #[]; if back then l.reverse else l
/-- The number of the next corner for a body that enters the lane at `p`: the end of the line that is the nearest one to `p`. -/
def leg (lane : Nat) (back : Bool) (p : Spot) : Nat :=
  let l := (g.way lane back).toList
  let detours := (l.zip (l.drop 1)).map fun (a,b) => a.far p+p.far b-a.far b
  match detours.zipIdx.foldl (fun (best : Option (Nat × Nat)) x => if best.all (x.1 < ·.1) then some x else best) none with
  | some (_,i) => i+1
  | none => 0
end Ground

/-! ## The state of a battle -/

/-- What a body does.
* `go` walks and strikes nobody. `push` walks and fights each foe in sight. After the arrival the body guards this place.
* `lane` follows a way and fights, and `back` turns the way around. `hold` stands and strikes in range.
* `hunt` attacks one body, and `follow` walks behind one and fights near it. Both become `push` to the present place if that body is gone. -/
inductive Order where
  | go (to : Spot) | push (to : Spot) | lane (lane : Nat) (back : Bool) | hold | hunt (id : Nat) | follow (id : Nat) (gap : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The body that does damage: its number, kind and side. -/
structure Source where
  id : Nat
  kind : Nat
  side : Nat
  deriving Repr, Inhabited, DecidableEq

/-- One unit or building in the battle. `kind` is a position in the kinds and `side` the owner. `gear` is the boost of this body alone, and `boost` joins it with the boosts of the side. Times are ticks of the battle. -/
structure Body where
  id : Nat
  kind : Nat
  side : Nat
  at_ : Spot
  health : Nat
  full : Nat
  shield : Nat := 0
  gear : Boost := {}
  boost : Boost := {}
  order : Order := .hold
  /-- The next corner of the lane. -/
  leg : Nat := 0
  /-- The next place on a way around rocks. -/
  via : Option Spot := none
  target : Option Nat := none
  /-- A foe that forces this body to strike it, and the end of the force. -/
  bait : Option (Nat × Nat) := none
  /-- The next strike can start at this tick. -/
  ready : Nat := 0
  /-- A strike that has started: the tick of its shot, the attack and the target. -/
  swing : Option (Nat × Nat × Nat) := none
  busy : Nat := 0
  strikes : Nat := 0
  moods : List (Condition.Active Source) := []
  /-- The ticks at which the powers are ready again. -/
  cools : Array Nat := #[]
  fuel : Nat := 0
  hurtAt : Nat := 0
  born : Nat := 0
  deriving Repr, Inhabited, DecidableEq

def Body.source (b : Body) : Source := ⟨b.id,b.kind,b.side⟩

/-- Damage on its way to one body in this tick. `pass` is the percent that the hide lets through. -/
structure Hit where
  to : Nat
  damage : Nat
  pass : Nat
  by_ : Source
  gives : List Condition := []
  drains : Nat := 0
  deriving Repr, Inhabited, DecidableEq

/-- A shot in the air. -/
structure Shot where
  lands : Nat
  by_ : Source
  attack : Nat
  damage : Nat
  to : Nat
  at_ : Spot
  deriving Repr, Inhabited, DecidableEq

/-- The end of a body. `by_` is missing if its life was over. -/
structure Fall where
  time : Nat
  who : Source
  at_ : Spot
  by_ : Option Source
  deriving Repr, Inhabited, DecidableEq

/-- A battle at one tick. `teams` holds the team of each side, and sides of one team are allies. `bodies` stand in the order of their numbers.
`dealt` counts damage by side, kind and kind of the victim, and `healed` counts health by side and kind. `first` is the tick of the first damage that each side did. -/
structure World where
  time : Nat := 0
  dice : Dice := .ofSeed 0
  teams : Array Nat
  bodies : Array Body := #[]
  shots : Array Shot := #[]
  hits : Array Hit := #[]
  /-- The bodies that a mood killed in this tick, with the givers of the mood. -/
  doomed : List (Nat × Source) := []
  next : Nat := 0
  boosts : Array Boost
  /-- Known distances to a cell, for ways around rocks. -/
  maps : Array (Option (Array Nat)) := #[]
  dealt : Array Nat
  healed : Array Nat
  falls : Array Fall := #[]
  first : Array (Option Nat)
  deriving Inhabited

/-- The position of a body with this number. -/
def World.find? (w : World) (id : Nat) : Option Nat := go w.bodies 64 0 w.bodies.size
where
  go (l : Array Body) : Nat → Nat → Nat → Option Nat
    | 0,_,_ => none
    | n+1,low,high =>
      if low < high then
        let mid := (low+high)/2
        match l[mid]? with
        | none => none
        | some b => if b.id = id then some mid else if b.id < id then go l n (mid+1) high else go l n low mid
      else none
def World.body? (w : World) (id : Nat) : Option Body := (w.find? id).bind (w.bodies[·]?)
def World.modify (w : World) (id : Nat) (f : Body → Body) : World := match w.find? id with
  | some i => {w with bodies := w.bodies.modify i f}
  | none => w
def World.ofSide (w : World) (side : Nat) : List Body := w.bodies.toList.filter (·.side = side)
def World.foes (w : World) (a b : Nat) : Bool := w.teams.getD a a != w.teams.getD b b

/-- The rules of a battle. `moods` holds the statuses that attacks and powers give by name. The attack or the power sets their ticks. `passes harm hide` is the percent of damage that passes. Bodies in one of the `flying` layers cross rocks. A body looks for a new target each `beat` ticks. `own` is the function for `Act.own`: it gets the word, the body and the focus. -/
structure Rules where
  kinds : Array Kind
  moods : Array Condition := #[]
  passes : String → String → Nat := fun _ _ => 100
  flying : List String := ["air"]
  beat : Nat := 4
  own : String → World → Body → Spot → World := fun _ w _ _ => w

instance : Inhabited Rules := ⟨{kinds := #[]}⟩
def Rules.kind (r : Rules) (name : String) : Nat := (r.kinds.findIdx? (·.name == name)).getD r.kinds.size

/-- An attack with the percent of its damage that passes for each kind. Zero stands for a kind that it cannot hit. -/
structure Weapon extends Attack where
  pass : Array Nat
  moods : List Condition
  deriving Inhabited

/-- Rules and a ground with tables that make a tick fast. Make it with `Rules.on`. -/
structure War extends FlatGround.Cells where
  rules : Rules
  ground : Ground
  weapons : Array (Array Weapon)
  /-- `able[a][b]`: a body of kind `a` has an attack for the kind `b`, and its wishes allow `b`. -/
  able : Array (Array Bool)
  /-- `liked[a][b]`: the kind `b` has a tag that `a` prefers. -/
  liked : Array (Array Bool)
  flies : Array Bool
  deriving Inhabited

/-- Prepare a battle. A cell that a rock touches is closed. -/
def Rules.on (r : Rules) (g : Ground) : War :=
  -- Each battle reads its own copy, so battles at the same time do not wait for each other.
  let (r,g) := anew (r,g)
  let pass (a : Attack) (k : Kind) := if a.layers.contains k.layer then r.passes a.harm k.hide else 0
  let liked (k o : Kind) := k.prefers.any o.tags.contains
  {rules := r,ground := g,toCells := .build g.wide g.deep g.rocks g.cell,flies := r.kinds.map (r.flying.contains ·.layer),
   weapons := r.kinds.map fun k => (k.attacks.map fun a =>
     {a with pass := r.kinds.map (pass a),moods := a.gives.filterMap fun (n,t) => (r.moods.find? (·.name == n)).map ({· with ticks := t})}).toArray,
   able := r.kinds.map fun k => r.kinds.map fun o => (k.attacks.any fun a => 0 < pass a o) && (!k.only || liked k o),
   liked := r.kinds.map fun k => r.kinds.map (liked k)}

namespace War
variable (g : War)
@[inline] def kind (k : Nat) : Kind := match g.rules.kinds[k]? with | some x => x | none => default
def size : Nat := g.rules.kinds.size
def nameOf (b : Body) : String := (g.kind b.kind).name


/-- A battle without bodies. Without `teams`, each side is alone. -/
def empty (sides : Nat) (dice : Dice := .ofSeed 0) (teams : Array Nat := Array.range sides) : World :=
  let n := g.size
  {teams,dice,boosts := .replicate (sides*n) {},dealt := .replicate (sides*n*n) 0,healed := .replicate (sides*n) 0,first := .replicate sides none,
   maps := g.toCells.maps}

/-- Add a body. An unknown kind adds nothing. The answer holds the number of the body. -/
def add (w : World) (kind side : Nat) (at_ : Spot) (order : Order := .push at_) (gear : Boost := {}) : World × Option Nat :=
  match g.rules.kinds[kind]? with
  | none => (w,none)
  | some k =>
    let boost := (w.boosts.getD (side*g.size+kind) {}).also gear
    let full := max 1 (k.health*boost.health/100)
    let at_ := g.ground.clamp at_
    let leg := match order with | .lane l back => g.ground.leg l back at_ | _ => 0
    let b : Body := {id := w.next,kind,side,at_,health := full,full,shield := k.shield.elim 0 (·.points),gear,boost,order,leg,fuel := min k.tank.start k.tank.most,born := w.time,
                     cools := k.powers.map fun p => if p.moment matches .always then w.time+p.cool else 0}
    ({w with bodies := w.bodies.push b,next := w.next+1},some b.id)

/-- Give a side a boost for some kinds, for example after a study. Bodies on the field get it too and keep their part of the health. -/
def raise (w : World) (side : Nat) (kinds : Nat → Bool) (boost : Boost) : World :=
  let boosts := (Array.range g.size).foldl (fun a k => if kinds k then a.modify (side*g.size+k) (·.also boost) else a) w.boosts
  let bodies := w.bodies.map fun b => if b.side = side && kinds b.kind then
      let all := (boosts.getD (side*g.size+b.kind) {}).also b.gear
      let full := max 1 ((g.kind b.kind).health*all.health/100)
      {b with boost := all,full,health := max 1 (b.health*full/max 1 b.full)}
    else b
  {w with boosts,bodies}

/-- Set the boost of one body, for example after a new level or an item. The body gains the health that is new. -/
def equip (w : World) (id : Nat) (gear : Boost) : World := w.modify id fun b =>
  let boost := (w.boosts.getD (b.side*g.size+b.kind) {}).also gear
  let full := max 1 ((g.kind b.kind).health*boost.health/100)
  {b with gear,boost,full,health := max 1 (b.health+full-b.full)}

/-- The price of a body, in proportion to its health. -/
def worthOf (b : Body) : Nat := (g.kind b.kind).worth*b.health/max 1 b.full
/-- The worth of the army of a side. -/
def army (w : World) (side : Nat) (counts : Kind → Bool := fun k => 0 < k.speed && !k.attacks.isEmpty) : Nat :=
  w.bodies.foldl (fun n b => if b.side = side && counts (g.kind b.kind) then n+g.worthOf b else n) 0

/-- A body of kind `b` at `at_` is seen by this body. -/
def sees (b : Body) (kind : Nat) (at_ : Spot) : Bool :=
  let (k,o) := (g.kind b.kind,g.kind kind)
  let reach := if o.veil = 0 || k.finds then k.sight else min k.sight o.veil
  b.at_.within at_ (reach+k.radius+o.radius)
/-- The own bodies, the allies and the foes that one of them sees. -/
def seen (w : World) (side : Nat) : Array Body :=
  let eyes := w.bodies.filter fun b => !w.foes b.side side
  -- The place and the two reaches of each eye: the usual one, and the one for a kind with a veil.
  let xs := eyes.map (·.at_.1)
  let ys := eyes.map (·.at_.2)
  let far := eyes.map fun e => let k := g.kind e.kind; k.sight+k.radius
  let spots (x y : Int) (r : Nat) : Nat → Bool := let rec go : Nat → Bool
    | 0 => false
    | n+1 =>
      let q := far[n]!+r
      let dx := (xs[n]!-x).natAbs
      if q < dx then go n else
      let dy := (ys[n]!-y).natAbs
      if dy ≤ q && dx*dx+dy*dy ≤ q*q then true else go n
    go
  w.bodies.filter fun b => !w.foes b.side side ||
    let k := g.kind b.kind
    if k.veil = 0 then spots b.at_.1 b.at_.2 k.radius eyes.size else eyes.any fun e => g.sees e b.kind b.at_
end War
end Gamelib.Warfront
