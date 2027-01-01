import Gamelib.Core.Decimal
import Gamelib.Core.Grouping.Lookup
import Gamelib.Space.Blockout.Shape

/-! What a level consists of: solids that stand still, follow a path, turn or react to forces, the body of a player, and the state of both during a run. -/

namespace Gamelib.Blockout

/-- How a solid moves. Rates are degrees per second and masses are kilograms.
* `spin` turns around an axis through `pivot`, which is an offset from the center.
* `swing` moves like a pendulum up to `angle` on both sides.
* `path` visits offsets from the start at equal times and returns to the first one.
* `hinge` turns freely around an axis through its center. Loads tilt it up to `limit`.
  `spring` pulls it back, in newton meters per degree.
* `free` falls, rolls and collides. It returns to its start after each `every` seconds. -/
inductive Drive where
  | still
  | spin (axis : Vec) (rate : Float) (pivot : Vec := {}) (phase : Float := 0)
  | swing (axis : Vec) (angle period : Float) (pivot : Vec := {}) (phase : Float := 0)
  | path (stops : Array Vec) (period : Float) (phase : Float := 0)
  | hinge (mass : Float) (axis : Vec) (limit : Float) (spring : Float := 0)
  | free (mass : Float) (every : Float) (phase : Float := 0) (velocity : Vec := {})
  deriving Repr, BEq, Inhabited

/-- What a touch of a player does. Players and bodies pass through an item, a warp and a portal.
* `item` disappears when a player takes it. It gives `armor`, and each point absorbs one touch of a
  solid that hurts. It also gives `flight` seconds in the air. A jump input in the air uses them.
* `ride` is an animal that multiplies the speed and the jump of the player. A touch of a solid that
  hurts removes the animal and not the player.
* `warp` moves the player to a place and stops the player.
* `portal` is a box whose third axis points out of its opening. A player or a free solid whose center enters the
  opening from the front leaves the opening of the solid `to`. The speed keeps its size and turns with the
  openings. Two portals that name each other work in both directions. `Solid.portal` places one.
* `cloud` carries a player who falls onto its top. The player can jump up through it. Bodies fall
  through it and it does not hide anything.
* `vine` lets a player who touches it climb with the jump input. -/
inductive Kind where
  | block
  | item (armor : Nat := 0) (flight : Float := 0)
  | ride (speed jump : Float)
  | warp (to : Vec)
  | portal (to : String)
  | cloud
  | vine
  deriving Repr, BEq, Inhabited

/-- A player can stand on this kind. -/
def Kind.stands (k : Kind) : Bool := k == .block || k == .cloud

/-- A box area for a goal or a checkpoint. -/
structure Zone where
  at_ : Vec
  size : Vec
  deriving Repr, BEq, Inhabited

/-- One solid. `turns` lists rotations around the world axes through the center, in order.
`grip` is one on normal ground and near zero on ice. `launch` throws a player who touches it,
in meters per second. A box throws only from its top and along its own axis, so turn a box to throw to the side. A turn, a swing or a path starts after
`wait` seconds. The solid disappears `gone` seconds after the start of the level. With `hurts` each
contact knocks the player down. If `launch` is set too, a contact from above is a stomp. It throws the
player up and removes the solid. `belt` is the speed of a conveyor in meters per second. The solid
disappears `breaks` seconds after the first touch of a player. It also disappears when all solids
named in `needs` have disappeared, so a door can need a key or a switch. A player can carry a
free solid with `toss` and throws it with this speed. A thrown solid removes enemies that have
`launch` and breaks solids that have `breaks`.

A solid with `pressed` is away while a player or a free solid stands on each solid named there, for example a door
with a plate in the floor. It comes back when a plate is empty, but not into a player or a free solid.

`cap` is the greatest speed of a hinge or of a free solid in meters per second. The turn at its farthest point has the
same limit. A free solid whose center leaves `pen` returns to its start. With both, `Trail.bars` can prove that
nobody uses the solid to get past an obstacle. -/
structure Solid where
  name : String
  shape : Shape
  at_ : Vec
  turns : List (Vec × Float) := []
  drive : Drive := .still
  grip : Float := 1
  launch : Float := 0
  hurts : Bool := false
  wait : Float := 0
  gone : Option Float := none
  kind : Kind := .block
  belt : Vec := {}
  breaks : Option Float := none
  needs : List String := []
  pressed : List String := []
  toss : Option Float := none
  cap : Option Float := none
  /-- A loose solid that leaves this zone comes back to its start. Without it, a crate in a gap is lost, and the player can be stuck. -/
  pen : Option Zone := none
  deriving Repr, BEq, Inhabited

/-- The sides of the solid stay upright, so it pushes a player to the side only with its movement to the side. -/
def Solid.upright (s : Solid) : Bool :=
  (s.shape matches .box _) && s.turns.isEmpty && !(s.drive matches .spin ..) && !(s.drive matches .swing ..)

/-- The solid reacts to forces. -/
def Solid.reacts (s : Solid) : Bool := s.drive matches .hinge .. | .free ..

/-- A box around its middle point. -/
def Solid.box (name : String) (at_ size : Vec) : Solid := {name, shape := .box size, at_}

/-- A box from its ends along the three axes. Without heights it is a floor of one meter whose top lies at zero. -/
def Solid.slab (name : String) (x0 x1 y0 y1 : Float) (z0 : Float := -1) (z1 : Float := 0) : Solid :=
  .box name ⟨(x0+x1)/2,(y0+y1)/2,(z0+z1)/2⟩ ⟨x1-x0,y1-y0,z1-z0⟩

/-- A portal with an opening of `width` and `height` around `at_`. `out` points out of the opening. -/
def Solid.portal (name to : String) (at_ out : Vec) (width : Float := 1.2) (height : Float := 2) : Solid :=
  let n := out.unit
  {name, shape := .box ⟨width,height,0.1⟩, at_, kind := .portal to
   turns := [(⟨1,0,0⟩,Angle.degrees (max (-1) (min 1 n.z)).acos),(⟨0,0,1⟩,if n.flat.length < 1e-6 then 0 else Angle.degrees (n.y.atan2 n.x) + 90)]}

def Zone.holds (z : Zone) (p : Vec) : Bool :=
  let d := p - z.at_
  d.x.abs ≤ z.size.x/2 && d.y.abs ≤ z.size.y/2 && d.z.abs ≤ z.size.z/2

/-- The size and movement of a player. Speeds are meters per second. `slope` is the steepest
ground on which the player can stand. A solid that hits the player faster than `sturdy` knocks
the player down for `down` seconds. -/
structure Runner where
  radius : Float := 0.35
  height : Float := 1.6
  mass : Float := 60
  speed : Float := 6
  accel : Float := 50
  airAccel : Float := 18
  /-- How fast the speed above `speed` fades in the air. `none` means `airAccel`. With a small number a player keeps
  the speed from a fall, a launch or a portal, and an input ahead or to the side only turns it. -/
  drag : Option Float := none
  /-- The speed upward at the start of a jump. Zero means that the body cannot jump. -/
  jump : Float := 7
  slope : Float := 45
  sturdy : Float := 3.5
  down : Float := 0.8
  /-- The rate of climb in flight, in water and on a vine. -/
  fly : Float := 4
  deriving Repr, BEq, Inhabited

end Blockout

/-- A level built from solids. A player below `floor` has fallen. After `calm` seconds the floor
rises by `rise` meters per second, like slime that fills a tower. In a zone of `pools` the player
sinks slowly and swims up with the jump input. `tick` is the length of one
step in seconds. -/
structure Blockout where
  solids : Array Blockout.Solid
  runner : Blockout.Runner := {}
  floor : Float := -5
  rise : Float := 0
  calm : Float := 0
  gravity : Float := 18
  tick : Float := 0.025
  pools : List Blockout.Zone := []
  deriving Repr, BEq, Inhabited

namespace Blockout
open Angle (radians)

def Solid.start (s : Solid) : Frame :=
  s.turns.foldl (fun f (axis,angle) => f.turn s.at_ axis angle) {at_ := s.at_}

/-- Solids that are away lie this far below the level. -/
def sunken : Vec := ⟨0,0,100000⟩

/-- The place of a solid at a time. Solids that react to forces return their start. -/
def Solid.pose (s : Solid) (time : Float) : Frame :=
  let f := if s.gone.any (· ≤ time) then {s.start with at_ := s.at_ - sunken} else s.start
  let time := max 0 (time - s.wait)
  match s.drive with
  | .spin axis rate pivot phase => f.turn (f.at_+pivot) axis (rate*time + phase)
  | .swing axis angle period pivot phase =>
    f.turn (f.at_+pivot) axis (angle * (radians (360*(time/period) + phase)).sin)
  | .path stops period phase =>
    let u := (time + phase)/period
    let k := (u - u.floor) * stops.size.real
    let i := k.floor.toUInt64.toNat
    let a := stops.getD (i % stops.size) {}
    let b := stops.getD ((i+1) % stops.size) {}
    {f with at_ := f.at_ + a + (b-a).scale (k - k.floor)}
  | _ => f

/-- The state of a solid that reacts to forces. -/
structure Body where
  frame : Frame
  velocity : Vec := {}
  /-- Radians per second around each axis of the world. -/
  spin : Vec := {}
  /-- The tilt of a hinge in degrees. -/
  tilt : Float := 0
  deriving Repr, BEq, Inhabited

/-- `ground` is the normal of the ground under the player. `base` is the velocity of that
ground. `down` counts the seconds before the player can act again. -/
structure Player where
  /-- The lowest point of the body. -/
  at_ : Vec
  velocity : Vec := {}
  ground : Option Vec := none
  base : Vec := {}
  grip : Float := 1
  down : Float := 0
  hits : Nat := 0
  /-- Touches of hurting solids that the player can still absorb. -/
  armor : Nat := 0
  /-- Seconds of safety after an absorbed touch. -/
  safe : Float := 0
  /-- Seconds of flight that remain. -/
  flight : Float := 0
  /-- The factors of speed and jump from an animal. -/
  ride : Option (Float × Float) := none
  facing : Vec := ⟨1,0,0⟩
  /-- The solid that the player carries. -/
  held : Option Nat := none
  /-- The normal and the solid of a steep surface that the player touches. -/
  wall : Option (Vec × Nat) := none
  /-- The player is in water or touches a vine. -/
  floats : Bool := false
  /-- Solids with their own movement that pressed deep into the player and have not left the body yet. They do not push. -/
  inside : List Nat := []
  deriving Repr, BEq, Inhabited

/-- The solids that react to forces after a number of steps. -/
structure World where
  steps : Nat := 0
  bodies : Array (Option Body)
  /-- Solids that a player has moved since their last start. -/
  touched : List Nat := []
  /-- Solids that a stomp, a touch or an item has removed. -/
  removed : List Nat := []
  /-- Solids that break, with the step at which they disappear. -/
  cracked : List (Nat × Nat) := []
  /-- Solids that players carry. They touch nothing until the throw. -/
  held : List Nat := []
  /-- Solids in `removed` that nobody took: their `gone` time passed, or a need disappeared. -/
  expired : List Nat := []
  /-- Solids with `pressed` that are away now. -/
  open_ : List Nat := []
  /-- Pairs of a free solid and a plate under it. -/
  loads : List (Nat × Nat) := []
  /-- Plates under a player, and open doors around a player, in this step. -/
  treads : List Nat := []
  /-- The impulses of the last step at the contacts of two solids: along the normal and sideways. A resting stack starts
  from them, so the next step needs few passes. -/
  pushes : Array (Nat × Nat × Vec × Float × Vec) := #[]
  /-- Pairs of a body and a solid with its own movement that pressed deep into the body and has not left it yet. -/
  inside : List (Nat × Nat) := []
  deriving Repr, BEq, Inhabited

/-- The solid touches nothing now, because it was removed or because its plates are pressed. -/
def World.absent (w : World) (i : Nat) : Bool := w.removed.contains i || w.open_.contains i

/-- What a player does during a step: a direction with a length up to one, and a jump. With `hold`
the player takes a solid with `toss` within reach and carries it. The player throws it when `hold` ends. -/
structure Input where
  move : Vec := {}
  jump : Bool := false
  hold : Bool := false
  deriving Repr, BEq, Inhabited

/-- Problems in the numbers of a level. -/
inductive Issue where
  /-- The size of the solid is not positive, or a number of its size or place is not finite. -/
  | badShape (name : String)
  | badDrive (name : String)
  | badRunner
  | sameName (name : String)
  /-- `needs` or `pressed` of the solid names itself or no solid. -/
  | badNeed (name : String)
  /-- The solid is not a box at rest, or it leads to a solid that is no portal. -/
  | badPortal (name : String)
  deriving Repr, BEq

variable (g : Blockout)

def issues : List Issue :=
  let pos (x : Float) := 0 < x && x.isFinite
  let real (v : Vec) := (v.x+v.y+v.z).isFinite
  let shape : Shape → Bool
    | .box s => pos s.x && pos s.y && pos s.z
    | .cylinder r h => pos r && pos h
    | .capsule r h => pos r && 2*r ≤ h
    | .ball r => pos r
    | .hills c h => pos c && 2 ≤ h.size && (h.all fun row => row.size == (h[0]?.map (·.size)).getD 0 && 2 ≤ row.size)
  let axis (v : Vec) := 1e-6 < v.length
  let drive (s : Solid) : Bool := !((s.gone.isSome || 0 < s.wait) && s.reacts) && match s.drive with
    | .still => true
    | .spin a .. => axis a
    | .swing a _ p .. => axis a && pos p
    | .path stops p _ => 0 < stops.size && pos p && stops.all real
    | .hinge m a l k => pos m && axis a && 0 ≤ l && 0 ≤ k && !(s.shape matches .hills ..)
    -- A disc is not a row of balls, so it cannot roll freely here.
    | .free m e .. => pos m && pos e && match s.shape with
      | .hills .. => false
      | .cylinder r h => 2*r ≤ h
      | _ => true
  let known (s : Solid) : Bool := real s.belt && s.turns.all (fun (a,x) => real a && x.isFinite) &&
    [s.grip,s.launch,s.wait,s.gone.getD 0,s.breaks.getD 0,s.toss.getD 0].all (·.isFinite) && match s.drive with
      | .still | .path .. => true
      | .spin a r p f => real a && r.isFinite && real p && f.isFinite
      | .swing a x _ p f => real a && x.isFinite && real p && f.isFinite
      | .hinge _ a l k => real a && l.isFinite && k.isFinite
      | .free _ _ b v => b.isFinite && real v
  let drive (s : Solid) : Bool := known s && drive s && (s.pressed.isEmpty || !s.reacts) && (s.toss.isNone || s.drive matches .free ..) &&
    s.cap.all (fun v => pos v && s.reacts) && s.pen.all fun z => (s.drive matches .free ..) && z.holds s.at_
  let r := g.runner
  let names := g.solids.toList.map (·.name)
  (g.solids.toList.flatMap fun s => (if shape s.shape && real s.at_ then [] else [.badShape s.name]) ++
    (if drive s then [] else [.badDrive s.name])) ++
  (repeatedValues names).map .sameName ++
  (g.solids.toList.filterMap fun s =>
    if (s.needs ++ s.pressed).all fun n => n != s.name && names.contains n then none else some (.badNeed s.name)) ++
  (g.solids.toList.filterMap fun s => match s.kind with
    | .portal to => if s.drive == .still && (s.shape matches .box _) && g.solids.any (fun o => o.name == to && o.kind matches .portal _)
        then none else some (.badPortal s.name)
    | _ => none) ++
  (if pos r.radius && 2*r.radius ≤ r.height && pos r.mass && pos r.speed && 0 ≤ r.jump && r.jump.isFinite &&
      pos g.gravity && pos g.tick && [r.accel,r.airAccel,r.slope,r.sturdy,r.down,r.fly].all (·.isFinite) && r.drag.all (fun k => 0 ≤ k && k.isFinite) then [] else [.badRunner])

def begin_ : World where
  bodies := g.solids.map fun s => match s.drive with
    | .free _ _ _ v => some {frame := s.start,velocity := v}
    | .hinge .. => some {frame := s.start}
    | _ => none

/-- The number of a solid. -/
def index? (name : String) : Option Nat := g.solids.findIdx? (·.name == name)

/-- Remove solids and all solids that need only removed ones. -/
def remove (removed : List Nat) (more : List Nat) : List Nat := Id.run do
  let mut out := more.foldl (fun l i => if l.contains i then l else i :: l) removed
  for _ in g.solids do
    let gone := out.filterMap fun i => (g.solids[i]?).map (·.name)
    let next := g.solids.zipIdx.toList.filterMap fun (s,i) =>
      if !s.needs.isEmpty && !out.contains i && s.needs.all gone.contains then some i else none
    if next.isEmpty then break
    out := next ++ out
  return out

/-- The level after some solids have disappeared. Use it for a map of the ground behind a door. -/
def without (names : List String) : Blockout :=
  let out := g.remove [] (names.filterMap g.index?)
  let kept := g.solids.zipIdx.filterMap fun (s,i) => if out.contains i then none else some s
  -- A need that is already met disappears too.
  {g with solids := kept.map fun s => {s with needs := s.needs.filter fun n => kept.any (·.name == n)}}

def time (w : World) : Float := w.steps.real * g.tick

/-- Items that disappeared with their needs. A player has not taken them. `taken` lists the items that a player touched. -/
def lost (before after taken : List Nat) : List Nat :=
  after.filter fun i => !before.contains i && !taken.contains i && (g.solids[i]?).any fun s => !s.kind.stands && !s.needs.isEmpty

/-- Remove the solids that break at this step. A solid whose `gone` time has passed counts as removed if another solid needs it. -/
def settle (w : World) : World :=
  if w.cracked.isEmpty && g.solids.all (·.gone.isNone) then w else
  let late := g.solids.zipIdx.toList.filterMap fun (s,i) =>
      if s.gone.any (· ≤ g.time w) && !w.removed.contains i && g.solids.any (·.needs.contains s.name) then some i else none
  let due := (w.cracked.filterMap fun (i,at_) => if at_ ≤ w.steps then some i else none) ++ late
  if due.isEmpty then w else
  let removed := g.remove w.removed due
  {w with
    removed, cracked := w.cracked.filter (fun (i,_) => !due.contains i)
    expired := late ++ g.lost w.removed removed late ++ w.expired}

/-- The height of a fall after some steps. -/
def floorAt (steps : Nat) : Float := g.floor + g.rise * max 0 (steps.real*g.tick - g.calm)

/-- A copy that shares no object with the original. Tasks that share the counters of one object wait for each other. -/
def copy (g : Blockout) : Blockout :=
  let shape : Shape → Shape
    | .box s => .box (s + {})
    | .cylinder r h => .cylinder (r+0) (h+0)
    | .capsule r h => .capsule (r+0) (h+0)
    | .ball r => .ball (r+0)
    | .hills c h => .hills c (h.map fun row => row.map (· + 0))
  let drive : Drive → Drive
    | .spin x r p f => .spin (x + {}) r (p + {}) f
    | .swing x n q p f => .swing (x + {}) n q (p + {}) f
    | .path l p f => .path (l.map (· + {})) p f
    | .hinge m x l s => .hinge m (x + {}) l s
    | .free m e f v => .free m e f (v + {})
    | .still => .still
  {g with solids := g.solids.map fun s => {s with
    name := s.name ++ "",shape := shape s.shape,at_ := s.at_ + {},turns := s.turns.map fun (x,n) => (x + {},n+0),drive := drive s.drive,belt := s.belt + {}}}

end Blockout
end Gamelib
