import Gamelib.Core.Decimal
import Gamelib.Core.Dice
import Gamelib.Space.Blockout.Shape

/-! One world for all kinds of games. It holds tables that every rule can read: things with their places, bodies, sides, meters, goods, ties and knowledge, the areas
of water and air, and what happened in the last tick. No rule owns a table, so a rule never needs to know which other rules the game uses.

A thing can be a person, a crate, a ship, a wall, a guild or a card. A thing without parts has no body and takes no room. Lengths are meters, masses are kilograms, times are
seconds and angles are degrees. The third axis points up. Values are floating-point numbers. -/

namespace Gamelib

namespace World
open Blockout (Vec Frame Shape)

/-- The number of a thing. It never changes, and a removed thing keeps its number. -/
abbrev Id := Nat

/-- One solid piece of a body. `frame` is its place in the body. `grip` is one on normal ground and near zero on ice. `bounce` is the part of the speed that a hard contact gives back: the larger one of both
parts counts, and then the `damp` of both, which is low on sand and grass. -/
structure Part where
  shape : Shape
  frame : Frame := {}
  grip : Float := 1
  bounce : Float := 0
  damp : Float := 1
  /-- The velocity of the surface in the axes of the body, for example of a conveyor. -/
  belt : Vec := {}
  deriving Repr, BEq, Inhabited

/-- An amount with limits, for example health, air, fuel or charge. -/
structure Meter where
  value : Float
  most : Float
  least : Float := 0
  deriving Repr, BEq, Inhabited

/-- What carries a thing: the number of the other thing, the direction up from its surface and the velocity of the surface. -/
structure Support where
  on : Id
  normal : Vec
  velocity : Vec := {}
  deriving Repr, BEq, Inhabited

/-- How a fixed thing moves on its own. Times are seconds.
* `turn` turns around an axis through `pivot`, which is an offset from the start.
* `swing` moves like a pendulum up to `angle` on both sides.
* `path` visits offsets from the start at equal times and returns to the first one. -/
inductive Drive where
  | still
  | turn (axis : Vec) (rate : Float) (pivot : Vec := {}) (phase : Float := 0)
  | swing (axis : Vec) (angle period : Float) (pivot : Vec := {}) (phase : Float := 0)
  | path (stops : Array Vec) (period : Float) (phase : Float := 0)
  deriving Repr, BEq, Inhabited

/-- One row of the world.

`mass` zero means that no force moves the thing, for example land. `frame` is the place of the center of mass and the directions of the axes.
An `upright` thing does not tip over. `legs` is the height between the ground and the lowest part of a walking body: the body floats over steps and bumps that are lower.
Things with `solid = false` pass through others, but they still touch them. `on` fixes the thing to another one at a place of its frame: it then adds its mass to the carrier, and what it runs into
stops the carrier. Two things with a tie `through` above zero pass through each other, for example a door and its frame.

`side` is the group that the thing belongs to. `stats` are numbers that the kind gives, such as the speed of a walk. Read them with `World.stat`, because rules can change them for a time.
`meters` are amounts that go up and down. `goods` are counted things that it holds. `ties` are feelings or treaties toward other things, by their axis. `facts` is what it knows. -/
structure Thing where
  name : String
  kind : String := ""
  side : String := ""
  parts : Array Part := #[]
  mass : Float := 0
  frame : Frame := {}
  velocity : Vec := {}
  /-- Radians per second around each axis of the world. -/
  spin : Vec := {}
  drive : Drive := .still
  upright : Bool := false
  legs : Float := 0
  solid : Bool := true
  on : Option (Id × Frame) := none
  stats : List (String × Float) := []
  meters : List (String × Meter) := []
  goods : List (String × Nat) := []
  ties : List (Id × String × Float) := []
  facts : List (String × String) := []
  /-- The laws write the rest. -/
  start : Frame := {}
  support : Option Support := none
  size : Float := 0
  inertia : Vec := ⟨1,1,1⟩
  gone : Bool := false
  deriving Repr, BEq, Inhabited

/-- Long waves on a surface. `toward` is the heading in degrees. -/
structure Wave where
  height : Float
  length : Float
  toward : Float := 0
  phase : Float := 0
  deriving Repr, BEq, Inhabited

/-- A box of water, air, gas or anything else that fills a place. `density` is kilograms per cubic meter and lifts what is in it. `flow` is its velocity.
`drag` is the part of a relative speed that a body of the same density loses in one second. Rules can give the area a meaning with its `kind`, for example `water`, `fire` or `goal`. -/
structure Area where
  name : String
  kind : String
  at_ : Vec
  size : Vec
  density : Float := 0
  flow : Vec := {}
  drag : Float := 0
  waves : List Wave := []
  deriving Repr, BEq, Inhabited

/-- What somebody wants to do in this tick. Players, computer players and language models write orders, and rules carry them out. `aim` is a direction or a way. `what` names a tool,
a good or a text. -/
structure Order where
  who : Id
  verb : String
  aim : Vec := {}
  target : Option Id := none
  what : String := ""
  amount : Float := 1
  deriving Repr, BEq, Inhabited

/-- Something that happened in the last tick. Sounds, effects, goals and reports read events. -/
structure Event where
  kind : String
  who : Option Id := none
  whom : Option Id := none
  at_ : Vec := {}
  amount : Float := 0
  what : String := ""
  deriving Repr, BEq, Inhabited

/-- Two bodies that met in the last tick. The normal points to `a`. `force` is the impulse, in newton seconds. `speed` is the speed of the approach.
`pa` and `pb` are the numbers of the parts that met first. -/
structure Touch where
  a : Id
  b : Id
  at_ : Vec
  normal : Vec
  force : Float := 0
  speed : Float := 0
  pa : Nat := 0
  pb : Nat := 0
  deriving Repr, BEq, Inhabited

/-- A blow, a shot, a fall or a fire that takes `amount` from the target. `push` is an impulse in newton seconds.

With an `origin` the harm comes from one side, and the target can meet it: the stat `immune` avoids it, `parry` turns it away, and `guard` stops a part of it, from 0 to 1. A guard and a parry work only
toward the side where the target looks. `breaks` goes through both. `stops` names the only kinds of guards that stop the hit, by the stats `guard:KIND`. Without an `origin` the harm comes from all
sides, and only the stat `immune:KIND` avoids it. `spare` leaves the target at least one point. `cause` names the order, the shot or the tool. -/
structure Hit where
  source : Option Id := none
  target : Id
  amount : Float
  kind : String := ""
  at_ : Vec := {}
  push : Vec := {}
  origin : Option Vec := none
  breaks : Bool := false
  stops : List String := []
  spare : Bool := false
  cause : String := ""
  deriving Repr, BEq, Inhabited

/-- A change of a stat for the next tick: `(stat + plus) * times`. -/
structure Mark where
  who : Id
  stat : String
  times : Float := 1
  plus : Float := 0
  deriving Repr, BEq, Inhabited

/-- Harm that is on its way and that others can see: a shot in flight, the windup of a blow, a falling rock, the ground before a blast. The one who deals the harm writes a new row in each tick.
It lies within `radius` meters around `at_`, moves with `velocity` and hurts after `due` seconds, or at once when it touches with `due` zero. Computer players dodge it and warnings show it. -/
structure Threat where
  at_ : Vec
  velocity : Vec := {}
  radius : Float
  due : Float := 0
  source : Option Id := none
  kind : String := ""
  amount : Float := 0
  deriving Repr, BEq, Inhabited

/-- Something that one holder gives to another one. Without `source` the goods are new, and without `target` they are used up. -/
structure Gift where
  source : Option Id
  target : Option Id
  good : String
  count : Nat := 1
  deriving Repr, BEq, Inhabited

/-- What a rule wants to change. Rules never change the world themselves. The world collects the changes of all rules and carries them out together, so each rule sees the same world.
* `push` is a force in newtons at a place, or at the center of mass.
* `kick` changes the velocity at once.
* `place` moves a thing to a frame and stops it. `face` turns an upright thing to a heading in degrees.
* `fill` adds to a meter, and `meter` gives a thing a meter.
* `deal` moves all its gifts, or none of them if somebody has too little.
* `pay` is a deal that carries out the other changes only if the deal was possible.
* `threat` tells of harm that is on its way.
* `parts` gives a thing another body, `legs` another height of the legs, and `solid` lets others pass through it or not.
* `stat` changes a number of the kind for good, or takes it away. `mass` changes the mass. `tick` changes the length of a step from the next one on.
* `fix` fastens a thing to another one where it is now, and `free` loosens it.
* `spawn` adds a thing. An event `born` tells its number.
* `later` carries out a change after some seconds. -/
inductive Change where
  | push (who : Id) (force : Vec) (at_ : Option Vec := none)
  | kick (who : Id) (velocity : Vec)
  | place (who : Id) (frame : Frame)
  | face (who : Id) (heading : Float)
  | order (o : Order)
  | hit (h : Hit)
  | mark (m : Mark)
  | fill (who : Id) (meter : String) (amount : Float)
  | meter (who : Id) (name : String) (m : Option Meter)
  | deal (gifts : List Gift)
  | pay (gifts : List Gift) (after : Array Change)
  | parts (who : Id) (parts : Array Part)
  | solid (who : Id) (solid : Bool)
  | legs (who : Id) (legs : Float)
  | threat (t : Threat)
  | stat (who : Id) (stat : String) (value : Option Float)
  | mass (who : Id) (mass : Float)
  | tick (seconds : Float)
  | tie (who whom : Id) (axis : String) (amount : Float)
  | learn (who : Id) (fact value : String)
  | side (who : Id) (side : String)
  | drive (who : Id) (d : Drive)
  | fix (who on : Id)
  | free (who : Id)
  | spawn (t : Thing)
  | remove (who : Id)
  | area (a : Area)
  | dry (area : String)
  | event (e : Event)
  | later (seconds : Float) (c : Change)
  deriving Inhabited, BEq

/-- A round thing that pulls everything toward its center, for example a planet. `gravity` is the pull at the distance `radius`, and it becomes weaker with the square of the distance, but not stronger
inside of the radius. It ends at the distance `reach`. -/
structure Well where
  at_ : Vec
  radius : Float
  gravity : Float := 9.8
  reach : Float := 1e18
  deriving Repr, BEq, Inhabited

end World

/-- The state of a game. `tick` is the length of a step. `soak` lists the meters that a hit empties, in order.
`gravity` pulls down the third axis, and `wells` pull toward their centers in addition. Up is always the direction against the whole pull, so people walk around a small planet.
`strangers` says whether two sides without an agreement are enemies.
`orders`, `events`, `touches`, `hits`, `threats` and `marks` belong to the last tick only. -/
structure World where
  things : Array World.Thing := #[]
  areas : Array World.Area := #[]
  gravity : Float := 9.8
  wells : List World.Well := []
  strangers : Bool := true
  tick : Float := 1/40
  seed : Nat := 0
  soak : List String := ["shield","health"]
  steps : Nat := 0
  orders : Array World.Order := #[]
  events : Array World.Event := #[]
  touches : Array World.Touch := #[]
  hits : Array World.Hit := #[]
  threats : Array World.Threat := #[]
  marks : Array World.Mark := #[]
  /-- Changes that wait for a time. -/
  waiting : Array (Float × World.Change) := #[]
  /-- The time and the step of the last change of `tick`. -/
  epoch : Float × Nat := (0,0)
  /-- The things without a body, for example guilds and nations. The laws keep this list. -/
  heads : Array World.Id := #[]
  deriving Inhabited

namespace World
open Blockout (Vec Frame Shape)

def time (w : World) : Float := w.epoch.1 + (w.steps - w.epoch.2).real*w.tick

/-- The acceleration by gravity at a place. -/
def pull (w : World) (p : Vec) : Vec := w.wells.foldl (init := ⟨0,0,-w.gravity⟩) fun g v =>
  let d := v.at_ - p
  let n := d.length
  if n < 1e-9 || v.reach < n then g else g + d.scale (v.gravity/n*(let k := v.radius/max v.radius n; k*k))

/-- The direction up at a place: against the pull. Without any pull it is the third axis. -/
def up (w : World) (p : Vec) : Vec := if w.wells.isEmpty then Vec.up else let g := w.pull p; if g.length < 1e-9 then Vec.up else (-g).unit

/-- The part of a direction along the ground. -/
@[inline] def level (up v : Vec) : Vec := if up == Vec.up then v.flat else v - up.scale (v.dot up)

/-- The number of ticks that cover some seconds, at least one. -/
def ticks (w : World) (seconds : Float) : Nat := max 1 (Blockout.parts (seconds/w.tick - 1e-6))

def Thing.at_ (t : Thing) : Vec := t.frame.at_

/-- The distance from the center of mass down to the lowest point of an upright body, with its legs. -/
def Thing.stand (t : Thing) : Float := t.parts.foldl (fun m p => max m (t.legs + match p.shape with
  | .capsule _ h | .cylinder _ h => h/2 - p.frame.at_.z
  | .ball r => r - p.frame.at_.z
  | .box s => s.z/2 - p.frame.at_.z
  | .hills .. => 0)) 0

/-- The lowest point of an upright body. -/
def Thing.foot (t : Thing) : Vec := t.frame.at_ - t.frame.ez.scale t.stand

/-- A ball around the center of mass that holds the whole body. -/
def Thing.reach (t : Thing) : Float := if 0 < t.size then t.size else t.parts.foldl (fun m p => max m (p.frame.at_.length + p.shape.reach)) 0

@[inline] def thing? (w : World) (i : Id) : Option Thing := w.things[i]?.filter (!·.gone)

/-- The things that are still in the world, with their numbers. -/
def all (w : World) : Array (Id × Thing) := w.things.zipIdx.filterMap fun (t,i) => if t.gone then none else some (i,t)

def find? (w : World) (name : String) : Option Id := w.things.findIdx? fun t => !t.gone && t.name == name

/-- The number that the kind of a thing gives, without the marks. -/
def Thing.base (t : Thing) (stat : String) (other : Float := 0) : Float := ((t.stats.find? (·.1 == stat)).map (·.2)).getD other

/-- A stat with all marks of the last tick. `other` is the value for a thing that does not have the stat. -/
def stat (w : World) (i : Id) (stat : String) (other : Float := 0) : Float := match w.thing? i with
  | none => 0
  | some t =>
    let (plus,times) := w.marks.foldl (fun (p,k) m => if m.who == i && m.stat == stat then (p + m.plus,k*m.times) else (p,k)) (0,1)
    (t.base stat other + plus)*times

def Thing.meter? (t : Thing) (name : String) : Option Meter := (t.meters.find? (·.1 == name)).map (·.2)
def Thing.level (t : Thing) (name : String) : Float := ((t.meter? name).map (·.value)).getD 0
def Thing.count (t : Thing) (good : String) : Nat := ((t.goods.find? (·.1 == good)).map (·.2)).getD 0
def Thing.fact? (t : Thing) (fact : String) : Option String := (t.facts.find? (·.1 == fact)).map (·.2)
def Thing.tie (t : Thing) (whom : Id) (axis : String) : Float := ((t.ties.find? fun (i,a,_) => i == whom && a == axis).map (·.2.2)).getD 0

/-- The speed of time for one thing. A mark on `pace` slows it down or stops it, for example at a hard blow. -/
def pace (w : World) (i : Id) : Float := max 0 (w.stat i "pace" 1)

/-- The thing without a body that stands for a side: the one whose name is the side. -/
def head? (w : World) (side : String) : Option Id := if side == "" then none else w.heads.find? fun i => (w.thing? i).any (·.name == side)

/-- Two things are against each other. Their own ties on the axis `peace` count first, then the ties between the things that stand for their sides. Without a tie, things of two different
sides are enemies. A thing without a side is nobody's enemy. -/
def hostile (w : World) (i j : Id) : Bool := i != j && match w.thing? i,w.thing? j with
  | some a,some b =>
    let own := if a.ties.isEmpty then 0 else a.tie j "peace"
    if own != 0 then own < 0 else if a.side == b.side || a.side == "" || b.side == "" then false else
      let pact := if w.heads.isEmpty then 0 else ((w.head? a.side).bind fun s => (w.head? b.side).bind fun o => (w.thing? s).map (·.tie o "peace")).getD 0
      if pact == 0 then w.strangers else pact < 0
  | _,_ => false

/-- The first order of somebody with this verb. -/
@[irreducible] def order? (w : World) (i : Id) (verb : String) : Option Order := w.orders.find? fun o => o.who == i && o.verb == verb

/-- Dice for one rule in one tick. Each rule has its own dice, so a further rule does not change the rolls of the others. -/
def dice (w : World) (rule : String) : Lab.Dice :=
  .ofSeed ((Lab.scramble (.ofNat w.seed ^^^ rule.hash)).toNat + w.steps*0x100000001)

/-- The height of the surface of an area at a place and a time. Waves move with the speed of deep water. -/
def Area.surface (a : Area) (gravity time : Float) (p : Vec) : Float :=
  a.waves.foldl (init := a.at_.z + a.size.z/2) fun z v =>
    let k := 6.283185307179586/v.length
    let way := p.dot (Vec.heading v.toward)
    z + v.height/2*(k*way - (gravity*k).sqrt*time + Angle.radians v.phase).sin

/-- The place lies inside the area, below its surface. -/
def Area.holds (a : Area) (gravity time : Float) (p : Vec) : Bool :=
  (p.x - a.at_.x).abs ≤ a.size.x/2 && (p.y - a.at_.y).abs ≤ a.size.y/2 && a.at_.z - a.size.z/2 ≤ p.z && p.z ≤ a.surface gravity time p

/-- The areas of a kind at a place. -/
def areasAt (w : World) (kind : String) (p : Vec) : Array Area := w.areas.filter fun a => a.kind == kind && a.holds w.gravity w.time p

end World
end Gamelib
