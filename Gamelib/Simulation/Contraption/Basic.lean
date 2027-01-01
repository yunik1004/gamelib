import Gamelib.Core.Angle

/-! The data of a game in which the player builds a machine: kinds of parts, a build on a grid of square cells, a plan of commands, a world and a mission.

All lengths are meters, masses kilograms, times seconds and forces newtons. A place has a coordinate `x` to the right and `y` up. An angle grows to the left, against the clock. -/

namespace Gamelib.Contraption

/-! ## Vectors -/

/-- A place, a speed or a force in the plane. -/
structure Vec where
  x : Float := 0
  y : Float := 0
  deriving Repr, BEq, Inhabited

namespace Vec
/-- The sum. -/
@[inline] def add (a b : Vec) : Vec := ⟨a.x+b.x,a.y+b.y⟩
/-- The difference. -/
@[inline] def sub (a b : Vec) : Vec := ⟨a.x-b.x,a.y-b.y⟩
/-- The product with a number. -/
@[inline] def scale (a : Vec) (k : Float) : Vec := ⟨a.x*k,a.y*k⟩
/-- The product of the lengths along each other. -/
@[inline] def dot (a b : Vec) : Float := a.x*b.x+a.y*b.y
/-- The turning effect of `b` at the place `a`. -/
@[inline] def cross (a b : Vec) : Float := a.x*b.y-a.y*b.x
/-- The length. -/
@[inline] def size (a : Vec) : Float := (a.x*a.x+a.y*a.y).sqrt
/-- A quarter turn to the left. -/
@[inline] def left (a : Vec) : Vec := ⟨-a.y,a.x⟩
/-- Turn by the angle with the cosine `r.x` and the sine `r.y`. -/
@[inline] def turn (a r : Vec) : Vec := ⟨a.x*r.x-a.y*r.y,a.x*r.y+a.y*r.x⟩
/-- Turn back by the same angle. -/
@[inline] def back (a r : Vec) : Vec := ⟨a.x*r.x+a.y*r.y,a.y*r.x-a.x*r.y⟩
/-- The vector with the length one. A zero vector stays zero. -/
@[inline] def unit (a : Vec) : Vec := let n := a.size; if n < 1e-12 then {} else a.scale (1/n)
instance : Add Vec := ⟨add⟩
instance : Sub Vec := ⟨sub⟩
end Vec

/-- The nearest number to `x` from `low` to `high`. -/
@[inline] def between (low high x : Float) : Float := if x < low then low else if high < x then high else x

/-! ## Parts -/

/-- A side of a part before the part is turned. The order goes to the left, so a quarter turn adds one. -/
inductive Side where | right | up | left | down
  deriving Repr, DecidableEq, Inhabited

namespace Side
/-- The four sides, to the left. -/
def all : List Side := [.right,.up,.left,.down]
/-- The number of quarter turns from the right side. -/
def index : Side → Nat | .right => 0 | .up => 1 | .left => 2 | .down => 3
/-- The side after `n` quarter turns from the right. -/
def of (n : Nat) : Side := match n%4 with | 0 => .right | 1 => .up | 2 => .left | _ => .down
/-- The side after `n` quarter turns to the left. -/
def turned (s : Side) (n : Nat) : Side := of (s.index+n)
/-- The other side. -/
def opposite (s : Side) : Side := s.turned 2
/-- The direction in cells. -/
def step : Side → Int × Int | .right => (1,0) | .up => (0,1) | .left => (-1,0) | .down => (0,-1)
/-- The direction as a vector. -/
def vec (s : Side) : Vec := ⟨s.step.1.real,s.step.2.real⟩
theorem turned_zero (s : Side) : s.turned 0 = s := by cases s <;> rfl
theorem turned_add (s : Side) (m n : Nat) : (s.turned m).turned n = s.turned (m+n) := by
  have key : ∀ k, (of k).index = k%4 := by
    intro k; unfold of; have : k%4 < 4 := Nat.mod_lt _ (by decide)
    split <;> simp_all [index]
    omega
  simp only [turned,key]
  unfold of; congr 1; omega
end Side

/-- Something that a tank holds and an engine or a motor burns. -/
structure Fuel where
  name : String
  /-- The mass of one unit. A charge has none. -/
  weight : Float := 0
  /-- The work that one unit can do in joules. -/
  energy : Float
  deriving Repr, BEq, Inhabited

/-- An engine pushes its part toward the side `up` of the part. -/
structure Engine where
  thrust : Float
  burns : String
  /-- Units in a second at full power. The speed of a jet is `thrust` divided by the mass that leaves in a second. -/
  flow : Float
  /-- A propeller: the thrust is multiplied by the density of the air and falls to zero at this speed. So it is greater than `thrust` in air with a density above one. -/
  top : Option Float := none
  /-- The greatest slope of the thrust to the side. The pilot uses it to turn the machine. -/
  swivel : Float := 0
  /-- The flame needs a free way: no part touches the side `down`, except one that opens a joint. -/
  flame : Bool := false
  deriving Repr, BEq, Inhabited

/-- A motor turns the wheel or the hinge of its part. The torque falls to zero at the greatest turning speed. A motor takes the fuel for its work and nothing else. -/
structure Motor where
  /-- Newton meters at rest. -/
  torque : Float
  /-- Radians in a second. -/
  top : Float
  burns : String
  deriving Repr, BEq, Inhabited

/-- One side of a part that moves: a hinge, or a slide along the direction of this side. -/
structure Link where
  side : Side
  slides : Bool := false
  /-- Newtons for a meter, or newton meters for a radian. The spring rests in the pose of the build. -/
  spring : Float := 0
  /-- Newton seconds for a meter, or newton meter seconds for a radian. -/
  damping : Float := 0
  /-- The way to a stop on both sides, in meters or in radians. Zero means no stop. -/
  travel : Float := 0
  deriving Repr, BEq, Inhabited

/-- A kind of part. It fills `wide` times `tall` cells. -/
structure Kind where
  name : String
  cost : Nat := 0
  /-- The mass without the contents of the tank. -/
  mass : Float
  wide : Nat := 1
  tall : Nat := 1
  /-- A wheel. It turns freely around its middle, and its width is its diameter. -/
  round : Bool := false
  /-- The force in newtons that one edge of a cell holds in a joint. A joint takes the smaller value of its two parts. -/
  strength : Float
  /-- The attachment points: each edge of a cell on these sides. -/
  ports : List Side := Side.all
  /-- The area times the drag number for wind along the width and along the height. A wing has a small first and a large second number. This gives lift and drag, and it never adds energy. -/
  drag : Vec := {}
  /-- The slope of the wing in its part. Its front points up if the slope is positive. -/
  tilt : Float := 0
  /-- The greatest slope that the pilot adds to steer. -/
  flap : Float := 0
  /-- A share of the grip of the ground. -/
  grip : Float := 1
  engine : Option Engine := none
  motor : Option Motor := none
  /-- The content and the units of a full tank. -/
  tank : Option (String × Float) := none
  link : Option Link := none
  /-- The joints on this side open on a command, and a spring gives both halves this impulse in newton seconds. -/
  frees : Option (Side × Float) := none
  /-- The acceleration in meters per second squared at which the part cracks. Weight at rest counts as the gravity of the world. -/
  bears : Option Float := none
  deriving Repr, BEq, Inhabited

/-- A part at a place of the grid. `x` and `y` name its cell at the bottom left after the turn. `turn` counts quarter turns to the left. `key` names the command that moves it. -/
structure Placed where
  kind : String
  x : Int
  y : Int
  turn : Nat := 0
  key : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The parts and materials of a game. -/
structure Shop where
  kinds : List Kind
  fuels : List Fuel := []
  /-- The length of a cell. -/
  cell : Float := 0.5
  deriving Repr, BEq, Inhabited

namespace Shop
/-- Find a kind by its name. -/
def kind? (s : Shop) (name : String) : Option Kind := s.kinds.find? (·.name == name)
/-- Find a fuel by its name. -/
def fuel? (s : Shop) (name : String) : Option Fuel := s.fuels.find? (·.name == name)
/-- The cost of all parts. -/
def costOf (s : Shop) (l : List Placed) : Nat := (l.map fun p => ((s.kind? p.kind).map (·.cost)).getD 0).sum
/-- The mass of a part with a full tank. -/
def fullMass (s : Shop) (k : Kind) : Float := k.mass + match k.tank with | some (n,a) => a*((s.fuel? n).map (·.weight)).getD 0 | none => 0
/-- The mass of all parts with full tanks. -/
def massOf (s : Shop) (l : List Placed) : Float := l.foldl (fun m p => m + ((s.kind? p.kind).map s.fullMass).getD 0) 0
end Shop

/-- The size in cells after the turn. -/
def Kind.sizeAt (k : Kind) (turn : Nat) : Nat × Nat := if turn%2 = 0 then (k.wide,k.tall) else (k.tall,k.wide)

/-- The parts whose joints touch: the first cell edge on the shared line, the number of shared edges and the side of the first part. Both parts need a port on their side. -/
def touching? (a b : Placed) (ka kb : Kind) : Option (Side × Int × Nat) :=
  let (aw,ah) := ka.sizeAt a.turn
  let (bw,bh) := kb.sizeAt b.turn
  let overlap (p q : Int) (m n : Nat) : Int × Nat := let low := max p q; (low,(min (p+m) (q+n) - low).toNat)
  let ports (s : Side) : Bool := ka.ports.any (·.turned a.turn == s) && kb.ports.any (·.turned b.turn == s.opposite)
  let found (s : Side) (r : Int × Nat) : Option (Side × Int × Nat) := if 0 < r.2 && ports s then some (s,r) else none
  if a.x+aw = b.x then found .right (overlap a.y b.y ah bh) else if b.x+bw = a.x then found .left (overlap a.y b.y ah bh)
  else if a.y+ah = b.y then found .up (overlap a.x b.x aw bw) else if b.y+bh = a.y then found .down (overlap a.x b.x aw bw) else none

/-! ## Commands -/

/-- What the pilot and the mission know about the machine. The places and speeds belong to the cargo. -/
structure View where
  time : Float := 0
  /-- Seconds since the last order. -/
  since : Float := 0
  at_ : Vec := {}
  vel : Vec := {}
  /-- The height above the level zero, or above the surface of a round world. -/
  height : Float := 0
  /-- The speed away from the ground and the speed along it. -/
  rise : Float := 0
  along : Float := 0
  /-- The lowest and the highest point of the free flight around a round world. Both are zero in a flat one. A path that leaves for ever has the highest point `1e18`. -/
  low : Float := 0
  high : Float := 0
  /-- The points at which the machine with the cargo touches the ground. Pieces that fell off do not count. -/
  touches : Nat := 0
  /-- Keys of engines and motors without fuel. -/
  dry : List Nat := []
  /-- Joints that broke, and whether a fragile part cracked. A joint that opens on a command does not count. -/
  breaks : Nat := 0
  cracked : Bool := false
  deriving Repr, Inhabited

/-- One command. It waits for the command before it and then for its condition. -/
structure Order where
  after : View → Bool
  /-- New levels of keys. A motor takes a level from minus one to one, an engine from zero to one, and a free joint opens above one half. -/
  sets : List (Nat × Float) := []
  /-- The wanted direction of the upper side of the machine, in degrees to the right of the vertical. Swivels and flaps turn the machine to it. -/
  aim : Option Float := none
  deriving Inhabited

/-- The commands of one start. A person gives them with keys, and a program with a clock. -/
structure Plan where
  orders : List Order := []
  /-- Seconds between a condition and its command. -/
  late : Float := 0
  /-- How hard the pilot turns to the aim and against the turning speed. -/
  gain : Float := 4
  calm : Float := 3
  deriving Inhabited

namespace Order
/-- An order that acts at once. -/
def begin_ (sets : List (Nat × Float)) (aim : Option Float := none) : Order := {after := fun _ => true,sets,aim}
/-- An order at a time after the start. -/
def at_ (time : Float) (sets : List (Nat × Float)) (aim : Option Float := none) : Order := {after := fun v => time ≤ v.time,sets,aim}
/-- An order some seconds after the one before it. -/
def wait (time : Float) (sets : List (Nat × Float)) (aim : Option Float := none) : Order := {after := fun v => time ≤ v.since,sets,aim}
/-- An order at a height. -/
def above (height : Float) (sets : List (Nat × Float)) (aim : Option Float := none) : Order := {after := fun v => height ≤ v.height,sets,aim}
/-- An order at a place to the right. -/
def beyond (x : Float) (sets : List (Nat × Float)) (aim : Option Float := none) : Order := {after := fun v => x ≤ v.at_.x,sets,aim}
/-- An order when an engine or a motor with this key has no fuel. -/
def dry (key : Nat) (sets : List (Nat × Float)) (aim : Option Float := none) : Order := {after := fun v => v.dry.contains key,sets,aim}
end Order

/-- A machine with its commands. -/
structure Build where
  parts : List Placed
  plan : Plan := {}
  deriving Inhabited

/-! ## Worlds and missions -/

/-- A straight piece of ground. The solid lies on the right of the way from `a` to `b`, so ground goes from left to right. -/
structure Edge where
  a : Vec
  b : Vec
  grip : Float := 1
  deriving Repr, BEq, Inhabited

/-- The gravity, the air and the ground. -/
structure World where
  gravity : Float := 10
  /-- The radius of a round world. Its top is the place zero, and the gravity falls with the square of the distance from its middle. A world without a radius has only its edges as ground. -/
  radius : Option Float := none
  /-- The density of the air at a height. -/
  air : Float → Float := fun _ => 0
  wind : Vec := {}
  ground : List Edge := []
  /-- The push of the ground for each meter of depth, its damping and its friction. -/
  stiff : Float := 200000
  damping : Float := 5000
  grip : Float := 0.8
  /-- A point that is deeper than this below an edge is no longer in the ground. -/
  deep : Float := 3
  deriving Inhabited

/-- Ground through these points from left to right. A step is a pair of points above each other. -/
def terrain (points : List (Float × Float)) (grip : Float := 1) : List Edge := (points.zip (points.drop 1)).map fun (a,b) => {a := ⟨a.1,a.2⟩,b := ⟨b.1,b.2⟩,grip}

/-- A task: a cargo, the open parts, the money and the goal. -/
structure Mission where
  name : String
  world : World
  /-- The kind that the mission is about, such as a parcel. Each build needs exactly one. -/
  cargo : String
  /-- The place of the bottom left corner of the grid. -/
  start : Vec := {}
  /-- The room for the machine in cells. -/
  room : Nat × Nat := (12,12)
  /-- The open kinds with their greatest number. The cargo needs no entry. -/
  opens : List (String × Nat)
  budget : Nat
  /-- The greatest mass at the start. -/
  weight : Option Float := none
  /-- The mission is done when this holds for `holds` seconds without a break. -/
  goal : View → Bool
  holds : Float := 0
  /-- The mission ends at once. A cracked part and the time limit also end it. -/
  fails : View → Bool := fun _ => false
  limit : Float := 60
  /-- The mission also ends when the cargo has been slower than five centimeters per second for this time, so nobody waits for a machine that lies still. -/
  still : Option Float := some 4
  /-- How near a state is to the goal, from zero to one. The builders of `Bench.search` climb this number. -/
  near : View → Float
  deriving Inhabited

end Gamelib.Contraption
