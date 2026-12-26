import Gamelib.Core.Grouping.Distinct
import Gamelib.Space.Blockout.Shape

/-! Build a level from solid shapes that stand still, follow a path, turn or react to forces. -/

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
in meters per second. A turn, a swing or a path starts after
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
  pen : Option Zone := none
  deriving Repr, BEq, Inhabited

/-- The sides of the solid stay upright, so it pushes a player to the side only with its movement to the side. -/
def Solid.upright (s : Solid) : Bool :=
  (s.shape matches .box _) && s.turns.isEmpty && !(s.drive matches .spin ..) && !(s.drive matches .swing ..)

/-- A box around its middle point. -/
def Solid.box (name : String) (at_ size : Vec) : Solid := {name, shape := .box size, at_}

/-- A portal with an opening of `width` and `height` around `at_`. `out` points out of the opening. -/
def Solid.portal (name to : String) (at_ out : Vec) (width : Float := 1.2) (height : Float := 2) : Solid :=
  let n := out.unit
  let degrees (x : Float) := x*180/3.141592653589793
  {name, shape := .box ⟨width,height,0.1⟩, at_, kind := .portal to
   turns := [(⟨1,0,0⟩,degrees (max (-1) (min 1 n.z)).acos),(⟨0,0,1⟩,if n.flat.length < 1e-6 then 0 else degrees (n.y.atan2 n.x) + 90)]}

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

def Solid.start (s : Solid) : Frame :=
  s.turns.foldl (fun f (axis,angle) => f.turn s.at_ axis angle) {at_ := s.at_}

/-- The place of a solid at a time. Solids that react to forces return their start. -/
def Solid.pose (s : Solid) (time : Float) : Frame :=
  let f := if s.gone.any (· ≤ time) then {s.start with at_ := s.at_ - ⟨0,0,100000⟩} else s.start
  let time := max 0 (time - s.wait)
  match s.drive with
  | .spin axis rate pivot phase => f.turn (f.at_+pivot) axis (rate*time + phase)
  | .swing axis angle period pivot phase =>
    f.turn (f.at_+pivot) axis (angle * (radians (360*(time/period) + phase)).sin)
  | .path stops period phase =>
    let u := (time + phase)/period
    let k := (u - u.floor) * stops.size.toFloat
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
  let reacts (s : Solid) : Bool := s.drive matches .hinge .. || s.drive matches .free ..
  let drive (s : Solid) : Bool := !((s.gone.isSome || 0 < s.wait) && reacts s) && match s.drive with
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
  let drive (s : Solid) : Bool := known s && drive s && (s.pressed.isEmpty || !reacts s) && (s.toss.isNone || s.drive matches .free ..) &&
    s.cap.all (fun v => pos v && reacts s) && s.pen.all fun z => (s.drive matches .free ..) && z.holds s.at_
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

def time (w : World) : Float := w.steps.toFloat * g.tick

/-- Items that disappeared with their needs. A player has not taken them. `taken` lists the items that a player touched. -/
def lost (before after taken : List Nat) : List Nat :=
  after.filter fun i => !before.contains i && !taken.contains i && (g.solids[i]?).any fun s => !s.kind.stands && !s.needs.isEmpty

/-- Remove the solids that break at this step. A solid whose `gone` time has passed counts as removed if another solid needs it. -/
def settle (w : World) : World :=
  let late := g.solids.zipIdx.toList.filterMap fun (s,i) =>
      if s.gone.any (· ≤ g.time w) && !w.removed.contains i && g.solids.any (·.needs.contains s.name) then some i else none
  let due := (w.cracked.filterMap fun (i,at_) => if at_ ≤ w.steps then some i else none) ++ late
  if due.isEmpty then w else
  let removed := g.remove w.removed due
  {w with
    removed, cracked := w.cracked.filter (fun (i,_) => !due.contains i)
    expired := late ++ g.lost w.removed removed late ++ w.expired}

/-- The height of a fall after some steps. -/
def floorAt (steps : Nat) : Float := g.floor + g.rise * max 0 (steps.toFloat*g.tick - g.calm)

/-- Everything that a contact test needs for one step. `next` is the place after the step. -/
structure Scene where
  solid : Solid
  now : Frame
  next : Frame
  reach : Float
  index : Nat
  moves : Bool

/-- Solids that never move need only one computation. -/
def Scene.fixed (g : Blockout) : Array Scene := g.solids.zipIdx.map fun (s,i) =>
  let f := s.start
  ⟨s,f,f,s.shape.reach,i,s.drive != .still || s.gone.isSome⟩

def scene (fixed : Array Scene) (w : World) : Array Scene :=
  let t := g.time w
  fixed.map fun c => if !c.moves then c else match (w.bodies[c.index]?).join with
    | some b => {c with now := b.frame,next := b.frame}
    | none => {c with now := c.solid.pose t,next := c.solid.pose (t+g.tick)}

/-- The velocity of the surface at a point of the world. -/
def Scene.surface (g : Blockout) (w : World) (c : Scene) (p : Vec) : Vec :=
  c.solid.belt + if !c.moves then {} else match (w.bodies[c.index]?).join with
  | some b => b.velocity + b.spin.cross (p - b.frame.at_)
  | none => (c.next.toWorld (c.now.toLocal p) - p).scale (1/g.tick)

/-- The directions of an opening: out of it, along it and up along it. An opening in a floor uses its first axis for the last one. -/
private def opening (f : Frame) : Vec × Vec × Vec :=
  let up := Vec.up - f.ez.scale f.ez.z
  let u := if up.length < 0.01 then f.ex else up.unit
  (f.ez,u.cross f.ez,u)

/-- Turn a direction that goes into the opening `a` so that it leaves the opening `b`. -/
private def through (a b : Frame) (v : Vec) : Vec :=
  let (n,s,u) := opening a
  let (n',s',u') := opening b
  u'.scale (v.dot u) - s'.scale (v.dot s) - n'.scale (v.dot n)

/-- The portals that lead somewhere now, with their exits. -/
private def portals (scene : Array Scene) (w : World) : Array (Scene × Scene) := scene.filterMap fun c => match c.solid.kind with
  | .portal to => if w.absent c.index then none else
    (scene.find? fun o => o.solid.name == to && (o.solid.kind matches .portal _) && !w.absent o.index).map (c,·)
  | _ => none

/-- The center of a body enters the opening of a portal within `move`. `wide` is the way from the center to the edge of the body. -/
private def Scene.enters (c : Scene) (center move : Vec) (wide : Vec → Float) : Bool := match c.solid.shape with
  | .box size =>
    let p := c.next.toLocal center
    let q := c.next.toLocal (center + move)
    let n := c.next.ez
    move.dot n < 0 && 0 < p.z && q.z ≤ size.z/2 + wide (-n) &&
      -- The place where the edge of the body meets the opening.
      let k := max 0 (min 1 ((p.z - size.z/2 - wide (-n))/(p.z - q.z)))
      (p.x + k*(q.x-p.x)).abs ≤ size.x/2 && (p.y + k*(q.y-p.y)).abs ≤ size.y/2
  | _ => false

/-- The center of a body that has just left an opening. -/
private def Scene.leaves (o : Scene) (wide : Vec → Float) : Vec :=
  let half := match o.solid.shape with | .box size => size.z/2 | _ => 0
  o.next.at_ + o.next.ez.scale (half + wide o.next.ez + 0.02)

/-- Contact of a ball with a solid. The normal points to the ball and the depth is positive. -/
def Scene.touch (c : Scene) (f : Frame) (p : Vec) (r : Float) : Option (Float × Vec) :=
  let d := p - f.at_
  let far := c.reach + r
  if far*far < d.dot d then none else
  let (gap,n) := c.solid.shape.gap (f.toLocal p)
  if gap < r then some (r-gap,f.dir n) else none

/-- All contacts of a body in frame `f` with a solid in frame `e`: the points, the directions to the body and the depths.
Two boxes meet with their faces and edges. Otherwise the balls or corners of one shape touch the other. `move` is the relative velocity. -/
def Scene.meet (c : Scene) (f : Frame) (o : Scene) (e : Frame) (move : Vec) : Array (Vec × Vec × Float) :=
  let d := f.at_ - e.at_
  let far := c.reach + o.reach
  if far*far < d.dot d then #[] else
  match c.solid.shape,o.solid.shape with
  | .box a,.box b => match boxContact a f b e move with
    | some (n,_,points) => points.map fun (p,depth) => (p,n,depth)
    | none => #[]
  | s,r =>
    let mine := s.probes.toArray.filterMap fun (q,r) =>
      let p := f.toWorld q
      (o.touch e p r).map fun (depth,n) => (p - n.scale (r - depth/2),n,depth)
    -- The balls of a flat cylinder are larger than the cylinder, so it uses points on its rims.
    let its : List (Vec × Float) := match r with
      | .cylinder k h => if 2*k ≤ h then r.probes else
        [-h/2,h/2].flatMap fun z => (⟨0,0,z⟩,0) :: (List.range 8).map fun (i : Nat) =>
          let a := i.toFloat*0.7853981633974483; (⟨k*a.cos,k*a.sin,z⟩,0)
      | _ => r.probes
    if !(s matches .box _) then mine else
      -- Land can also touch the box between its corners: at an edge or with a peak.
      let mine := mine ++ match s,r with
        | .box a,.hills cell _ => (a.along (cell/2)).toArray.filterMap fun q =>
          let p := f.toWorld q
          (o.touch e p 0).map fun (depth,n) => (p + n.scale (depth/2),n,depth)
        | _,_ => #[]
      let its := its ++ match r with
        | .hills cell h => (Shape.peaks cell h (e.toLocal f.at_) c.reach).map (·,0)
        | _ => []
      mine ++ its.toArray.filterMap fun (q,r) =>
        let p := e.toWorld q
        (c.touch f p r).map fun (depth,n) => (p - n.scale (r - depth/2),-n,depth)

/-- The solid follows its own movement, and nothing stops it. -/
private def Scene.guided (o : Scene) : Bool := o.solid.drive matches .spin .. | .swing .. | .path ..

/-- The first contacts with a guided solid that meets the body during one step. The solid moves in parts. The depth
corrects the way of the body, because its new speed acts for the whole step. -/
private def Scene.sweep (g : Blockout) (t : Float) (c : Scene) (f : Frame) (o : Scene) (move : Vec) : Array (Vec × Vec × Float) :=
  let way := o.next.toWorld (o.now.toLocal f.at_) - f.at_
  if way.length ≤ 0.02 || c.reach + o.reach + way.length < (o.next.at_ - f.at_).length then #[] else
  let parts := min 64 (way.length/min 0.25 (o.solid.shape.thin/2)).ceil.toUInt64.toNat
  ((List.range' 1 parts).findSome? fun k =>
    let k := k.toFloat/parts.toFloat
    let l := (c.meet f o (o.solid.pose (t + g.tick*k)) move).filter fun (_,n,depth) => 0 < depth && 0 < way.dot n && move.dot n < 0
    if l.isEmpty then none else some (l.map fun (p,n,depth) => (p,n,depth - k*way.dot n))).getD #[]

/-- Of two free bodies the lower rank looks for the contacts, so the order of the solids does not matter. Balls find the
contacts with a box, and a box finds those with a flat cylinder. -/
private def Shape.rank : Shape → Nat
  | .box _ => 1
  | .cylinder r h => if 2*r ≤ h then 0 else 2
  | _ => 0

/-- Drop the contacts of a ball with the hidden edge of a next tile. Such an edge is not above the surface of another
contact of the same ball. The shallowest contact goes first, so one contact always stays. A box has its own rule in
`boxContact`. -/
private def Shape.level (s : Shape) (l : Array (α × Vec × Vec × Float)) : Array (α × Vec × Vec × Float) :=
  let r : Float := match s with | .box _ => 0 | _ => (s.probes.head?.map (·.2)).getD 0
  if r ≤ 0 || l.size < 2 then l else
    -- The point on the other surface and the center of the ball.
    let spot := fun ((_,p,n,depth) : α × Vec × Vec × Float) => (p + n.scale (depth/2),p + n.scale (r - depth/2))
    let order := (l.zipIdx.qsort fun (a,_) (b,_) => a.2.2.2 < b.2.2.2).map (·.2)
    let gone := order.foldl (init := []) fun gone i =>
      let hidden := (l[i]?).any fun a => l.zipIdx.any fun (b,j) => j != i && !gone.contains j &&
        let ((at_,mid),(top,mid')) := (spot a,spot b)
        -- With the center inside the other solid the nearest face can be the wrong one.
        b.2.2.2 < r && (mid - mid').length < 1e-6 && a.2.2.1.dot b.2.2.1 < 0.99999 && (at_ - top).dot b.2.2.1 < 0.001
      if hidden then i :: gone else gone
    l.zipIdx.filterMap fun (a,i) => if gone.contains i then none else some a

/-- Keep the speed and the turn of a body below `cap`. -/
private def Solid.tame (s : Solid) (b : Body) : Body := match s.cap with
  | none => b
  | some cap =>
    let v := b.velocity.length
    let w := b.spin.length * s.shape.reach
    {b with velocity := if cap < v then b.velocity.scale (cap/v) else b.velocity
            spin := if cap < w then b.spin.scale (cap/w) else b.spin}

/-- Apply an impulse at a point of the world. -/
private def push (s : Solid) (b : Body) (p j : Vec) : Body := match s.drive with
  | .free m .. =>
    let i := s.shape.inertia
    let t := (p - b.frame.at_).cross j
    let f := b.frame
    {b with
      velocity := b.velocity + j.scale (1/m)
      spin := b.spin + f.ex.scale (t.dot f.ex/(m*i.x)) + f.ey.scale (t.dot f.ey/(m*i.y)) +
        f.ez.scale (t.dot f.ez/(m*i.z))}
  | .hinge m axis .. =>
    let a := axis.unit
    let i := s.shape.inertia
    let k := s.start.toLocal (s.at_ + a)
    let turn := m*(i.x*k.x*k.x + i.y*k.y*k.y + i.z*k.z*k.z)
    {b with spin := b.spin + a.scale (((p - b.frame.at_).cross j).dot a/turn)}
  | _ => b

private def pointSpeed (b : Body) (p : Vec) : Vec := b.velocity + b.spin.cross (p - b.frame.at_)

/-- How much one unit of impulse along `n` changes the speed of the point along `n`. -/
private def ease (s : Solid) (b : Body) (p n : Vec) : Float :=
  (pointSpeed (push s b p n) p - pointSpeed b p).dot n

/-- Removed solids lie this far below the level. -/
private def depth : Vec := ⟨0,0,100000⟩

/-- Touched solids and all solids that can reach them. A body next to a removed solid can lose its support, so it counts too.
So does a body next to a place that a touched solid has left, because `calm` still shows the solid there.
`sunk` lists the solids that `scene` already shows at `depth`. -/
private def Scene.active (scene : Array Scene) (sunk : List Nat) (w calm : World) : List Nat := Id.run do
  let holes := scene.filter fun c => (w.removed.contains c.index || w.open_.contains c.index != calm.open_.contains c.index) && c.solid.kind == .block
  let left := w.touched.filterMap fun i => do
    let c ← scene[i]?
    let old ← (calm.bodies[i]?).join
    let new ← (w.bodies[i]?).join
    if w.held.contains i || 0.01 < (old.frame.at_ - new.frame.at_).length then some (old.frame.at_,c.reach) else none
  let mut out := w.touched
  for c in scene do
    if let some b := (w.bodies[c.index]?).join then
      if !out.contains c.index && (left.any (fun (p,r) => (p - b.frame.at_).length < c.reach + r + 0.5) ||
          holes.any fun o => o.index != c.index && (o.now.at_ + (if sunk.contains o.index then depth else {}) - b.frame.at_).length < c.reach + o.reach + 0.5) then out := c.index :: out
  for _ in scene do
    let more := scene.toList.filterMap fun c =>
      if out.contains c.index then none else do
        let b ← (w.bodies[c.index]?).join
        guard (out.any fun i => (scene[i]?).any fun o =>
          let d := (((w.bodies[i]?).join.map (·.frame)).getD o.now).at_ - b.frame.at_
          d.length < c.reach + o.reach + 0.5)
        return c.index
    if more.isEmpty then break
    out := out ++ more
  return out

/-- Bodies that stand on plates: pairs of a free solid and a plate. -/
private def loaded (plates : Array Scene) (w : World) (c : Scene) : List (Nat × Nat) :=
  if !(c.solid.drive matches .free ..) || w.held.contains c.index || w.removed.contains c.index then [] else
  match (w.bodies[c.index]?).join with
  | none => []
  | some b => plates.toList.filterMap fun o =>
    if o.index == c.index || w.absent o.index then none else
      let e := ((w.bodies[o.index]?).join.map (·.frame)).getD o.next
      if (c.meet {b.frame with at_ := b.frame.at_ - ⟨0,0,0.03⟩} o e {}).any fun (_,n,depth) => 0 < depth && 0.7 < n.z then some (c.index,o.index) else none

/-- The solids that a door with `pressed` names. -/
private def plates (scene : Array Scene) : Array Scene :=
  let names := g.solids.toList.flatMap (·.pressed)
  if names.isEmpty then #[] else scene.filter fun c => names.contains c.solid.name

/-- Open the doors whose plates are pressed, and shut the others when nothing is in their way. -/
private def latch (scene : Array Scene) (old w : World) : World :=
  if g.solids.all (·.pressed.isEmpty) then w else
  let down := w.treads ++ w.loads.map (·.2)
  let open_ := scene.toList.filterMap fun d => if d.solid.pressed.isEmpty then none else
    let ready := d.solid.pressed.all fun n => (g.index? n).any down.contains
    let shut := d.solid.pose (g.time w)
    let caught := old.open_.contains d.index && (w.treads.contains d.index || scene.any fun c =>
      (c.solid.drive matches .free ..) && !w.held.contains c.index && !w.removed.contains c.index &&
        ((w.bodies[c.index]?).join.any fun b => (c.meet b.frame d shut {}).any fun (_,_,depth) => 0 < depth))
    if ready || caught then some d.index else none
  {w with open_,treads := []}

/-- Advance the solids that react to forces. Contacts use Coulomb friction, and each hard contact bounces with a quarter of its speed. There is no wind and no rolling resistance, so a round solid
on a flat floor rolls on without an end. `calm` gives the solids
after this step if no player touches them. Then the step computes only the touched ones and those next to a removed or a moved solid.
A fast body moves until its first contact and not through a thin solid. The check of this way includes the turn. A fast thin solid takes the bodies on its way along. -/
def stepBodies (scene : Array Scene) (w : World) (calm : Option World := none) : World := Id.run do
  let dt := g.tick
  let old := w
  let sunk := w.removed ++ w.open_
  let w := g.settle w
  let mut bodies := w.bodies
  if bodies.all (·.isNone) then return g.latch scene old {w with steps := w.steps+1}
  let mut touched := w.touched
  let mut active := scene
  if let some calm := calm then
    let live := if touched.isEmpty && w.removed.isEmpty && w.open_ == calm.open_ then [] else Scene.active scene sunk w calm
    if live.isEmpty then return g.latch scene old {calm with removed := w.removed,cracked := w.cracked,held := w.held,expired := w.expired,treads := w.treads}
    touched := live
    active := scene.filter fun c => live.contains c.index
    bodies := calm.bodies.mapIdx fun i b => if live.contains i then w.bodies.getD i b else b
  let t := g.time w
  active := active.filter fun c => !w.absent c.index
  -- The solids that a body can touch.
  let firm := scene.filter fun o => o.solid.kind == .block && !w.absent o.index && !w.held.contains o.index
  for c in active do
    if let some b := (bodies[c.index]?).join then
      match c.solid.drive with
      | .free _ every phase v =>
        -- Return to the start when a new period begins.
        let k (t : Float) := ((t+phase)/every).floor
        if k t != k (t-dt) && 0 < w.steps then
          bodies := bodies.set! c.index (some {frame := c.solid.start,velocity := v})
          touched := touched.filter (· != c.index)
        else bodies := bodies.set! c.index (some {b with velocity := b.velocity - ⟨0,0,g.gravity*dt⟩})
      | .hinge _ axis _ spring =>
        let a := axis.unit
        -- The spring gives a torque around the axis.
        let i := c.solid.shape.inertia
        let k := c.solid.start.toLocal (c.solid.at_ + a)
        let m := match c.solid.drive with | .hinge m .. => m | _ => 1
        let turn := m*(i.x*k.x*k.x + i.y*k.y*k.y + i.z*k.z*k.z)
        bodies := bodies.set! c.index (some {b with
          spin := (b.spin - a.scale (spring*b.tilt*dt/turn)).scale 0.98})
      | _ => pure ()
  -- A free body that enters a portal leaves the other one at once.
  let gates := portals scene w
  if !gates.isEmpty then
    for c in active do
      if let (.free ..,some b) := (c.solid.drive,(bodies[c.index]?).join) then
        if !w.held.contains c.index then
          let wide (f : Frame) (n : Vec) : Float := c.solid.shape.probes.foldl (fun m (q,r) => max m ((f.dir q).dot n + r)) 0
          if let some (a,o) := gates.find? fun (a,_) => a.enters b.frame.at_ (b.velocity.scale dt) (wide b.frame) then
            let turn := through a.next o.next
            let f := {b.frame with ex := turn b.frame.ex,ey := turn b.frame.ey,ez := turn b.frame.ez}
            bodies := bodies.set! c.index (some {b with
              frame := {f with at_ := o.leaves (wide f)},velocity := turn b.velocity,spin := turn b.spin})
  -- The velocity of a body relative to a solid without the last pull of the gravity, which a support takes away.
  let closing (bodies : Array (Option Body)) (b : Body) (o : Scene) : Vec :=
    b.velocity - match (bodies[o.index]?).join with
      | some r => if o.solid.drive matches .free .. then pointSpeed r b.frame.at_ else pointSpeed r b.frame.at_ - ⟨0,0,g.gravity*dt⟩
      | none => o.surface g {w with bodies := bodies} b.frame.at_ - ⟨0,0,g.gravity*dt⟩
  -- Contacts of the free bodies, found once per step.
  let mut contacts : Array (Nat × Option Nat × Scene × Vec × Vec × Float) := #[]
  let mut swept : List (Nat × Nat) := []
  let mut inside : List (Nat × Nat) := []
  for c in active do
    if (c.solid.drive matches .free ..) && !w.held.contains c.index then
      if let some b := (bodies[c.index]?).join then
        let mut found : Array ((Option Nat × Scene) × Vec × Vec × Float) := #[]
        for o in firm do
          let rival := (bodies[o.index]?).join
          -- Two free bodies meet once.
          if o.index != c.index && !((o.solid.drive matches .free ..) && active.any (·.index == o.index) &&
              (o.solid.shape.rank < c.solid.shape.rank || o.solid.shape.rank == c.solid.shape.rank && o.index < c.index)) then
            let move := closing bodies b o
            -- A guided solid counts at the start of the step, as the body does. Then look for a meeting during the step.
            let still := c.meet b.frame o ((rival.map (·.frame)).getD (if o.guided then o.now else o.next)) move
            -- A guided solid that pressed deep into the body does not push it until it has left the body.
            let fast := (o.surface g w b.frame.at_).length + (b.velocity + ⟨0,0,g.gravity*dt⟩).length + b.spin.length*c.reach
            let old := w.inside.contains (c.index,o.index)
            let deep := o.guided && still.any fun (_,_,depth) => 0.1 + fast*dt < depth || old && 0 < depth
            if deep then inside := (c.index,o.index) :: inside
            let still := if deep then #[] else still
            let crossed := if !o.guided || deep || !still.isEmpty then #[] else Scene.sweep g t c b.frame o move
            if !crossed.isEmpty then swept := (c.index,o.index) :: swept
            for (p,n,depth) in still ++ crossed do
              found := found.push ((rival.map fun _ => o.index,o),p,n,depth)
        -- A moving solid cannot press a body into a still one. The body then stays inside the moving one.
        let fixed := found.filterMap fun ((_,o),_,n,_) => if o.solid.drive matches .still then some n else none
        found := found.filter fun ((_,o),_,n,depth) => !(o.guided && (0.02 < depth || swept.contains (c.index,o.index)) && fixed.any (·.dot n < -0.5))
        contacts := contacts ++ (c.solid.shape.level found).map fun ((other,o),rest) => (c.index,other,o,rest)
  -- A thrown solid removes enemies and breaks walls.
  let mut removed := w.removed
  let mut cracked := w.cracked
  let hits := contacts.toList.flatMap fun (i,other,o,_,n,_) =>
    (i,o,n) :: ((other.bind fun _ => scene[i]?).map fun c => (o.index,c,-n)).toList
  for (i,o,n) in hits do
    if (g.solids[i]?).any (·.toss.isSome) && ((bodies[i]?).join.any fun b => b.velocity.dot n < -3) then
      if o.solid.hurts && 0 < o.solid.launch && !removed.contains o.index then removed := g.remove removed [o.index]
      if o.solid.breaks.isSome && !cracked.any (fun (k,at_) => k == o.index && at_ ≤ w.steps+1) then
        cracked := (o.index,w.steps+1) :: cracked.filter (·.1 != o.index)
  -- Each contact keeps its total impulse, so later passes can take back a part of it. Change the
  -- order in every other pass and step, so that no side of a body has an advantage.
  let speedAt (bodies : Array (Option Body)) (i : Nat) (other : Option Nat) (o : Scene) (p : Vec) : Vec :=
    let under := match other.bind fun j => (bodies[j]?).join with
      | some r => pointSpeed r p
      | none => o.surface g {w with bodies := bodies} p
    ((bodies[i]?).join.map fun b => pointSpeed b p - under).getD {}
  -- A hard contact bounces with a quarter of its speed. A body may still close a small gap.
  let bounce := contacts.map fun (i,other,o,p,n,depth) =>
    let vn := (speedAt bodies i other o p).dot n
    if vn < -2 then -vn/4 else if swept.contains (i,o.index) then 0 else min 0 (depth/dt)
  let mut total : Array (Float × Vec) := contacts.map fun _ => (0,{})
  -- The answer of each contact to an impulse along its normal does not change during the passes.
  let answer (i : Nat) (other : Option Nat) (o : Scene) (p n : Vec) : Float :=
    (match g.solids[i]?,(bodies[i]?).join with | some s,some b => ease s b p n | _,_ => 0) +
    ((other.bind fun j => (bodies[j]?).join).map fun r => ease o.solid r p n).getD 0
  let along := contacts.map fun (i,other,o,p,n,_) => answer i other o p n
  -- Start from the impulses of the last step at the same places.
  for h : k in [0:contacts.size] do
    let (i,other,o,p,n,_) := contacts[k]
    if let some (_,_,_,jn,side) := w.pushes.find? fun (a,b,q,_) => a == i && b == o.index && (p-q).length < 0.02 then
      if let (some s,some b) := (g.solids[i]?,(bodies[i]?).join) then
        let j := n.scale jn + side
        total := total.set! k (jn,side)
        bodies := bodies.set! i (some (push s b p j))
        if let some k := other then
          if let some r := (bodies[k]?).join then bodies := bodies.set! k (some (push o.solid r p (-j)))
  -- Bodies that touch each other, also over other bodies, form a group. Solve each group on its own.
  let mut group := Array.range g.solids.size
  for (i,other,_) in contacts do
    if let some j := other then
      let (a,b) := (group.getD i i,group.getD j j)
      if a != b then group := group.map fun x => if x == b then a else x
  let members := contacts.zipIdx.foldl (init := Array.replicate g.solids.size #[]) fun m ((i,_),k) => m.modify (group.getD i i) (·.push k)
  for these in members do
    let mut change : Float := 1
    for pass in [0:200] do
      -- Stop when a whole pass changes no speed by more than this.
      if change < 0.0005 then break
      change := 0
      for m in [0:these.size] do
        let k := these.getD (if (pass+w.steps) % 2 = 0 then m else these.size-1-m) 0
        let some (i,other,o,p,n,_) := contacts[k]? | continue
        let some s := g.solids[i]? | continue
        let some b := (bodies[i]?).join | continue
        let rival := other.bind fun j => (bodies[j]?).join
        let inv := along.getD k 1
        let v := speedAt bodies i other o p
        let (jn,side) := total.getD k (0,{})
        let jn' := max 0 (jn + (bounce.getD k 0 - v.dot n) / inv)
        let slip := v - n.scale (v.dot n)
        let speed := slip.length
        let want := if speed < 1e-6 then side else side - slip.scale (1 / answer i other o p (slip.scale (1/speed)))
        -- Two free bodies use the smaller grip, so their order does not matter.
        let grip := if o.solid.drive matches .free .. then min s.grip o.solid.grip else o.solid.grip
        let most := 0.6*grip*jn'
        let side' := if want.length ≤ most then want else want.unit.scale most
        let j := n.scale (jn'-jn) + (side' - side)
        total := total.set! k (jn',side')
        change := max change (j.length * inv)
        bodies := bodies.set! i (some (push s b p j))
        if let (some k,some r) := (other,rival) then bodies := bodies.set! k (some (push o.solid r p (-j)))
  -- The deepest contact of two free bodies tells their sides. Contacts on the opposite side would lift both.
  let apart := contacts.filter fun (i,_,o,_,n,depth) => !(o.solid.drive matches .free ..) ||
    contacts.all fun (i',_,o',_,n',depth') => !(i' == i && o'.index == o.index && depth < depth' && n.dot n' < -0.5)
  -- Move, then remove most of the overlap.
  for c in active do
    if let some b := (bodies[c.index]?).join then
      let b := c.solid.tame b
      match c.solid.drive with
      | .free .. =>
        let rate := b.spin.length
        let way := b.velocity.scale dt
        -- A body can move this far without a check, because its center then stays outside of the solid.
        let free := max 0.02 (min 0.1 (c.solid.shape.thin/2))
        -- The frame after a part of the step, with the same part of the turn.
        let after (share : Float) : Frame :=
          let f := {b.frame with at_ := b.frame.at_ + way.scale share}
          if rate < 1e-6 then f else (f.turn f.at_ b.spin (share*rate*dt*180/3.141592653589793)).tidy
        let far := way.length + rate*c.reach*dt
        -- After a stop at a guided solid the body moves with it for the rest of the step.
        let (share,carry) : Float × Vec := if far ≤ free then (1,{}) else
          let others := firm.filterMap fun o => if o.index == c.index || (swept ++ inside).contains (c.index,o.index) then none else
            let e := ((bodies[o.index]?).join.map (·.frame)).getD (if o.guided then o.now else o.next)
            if c.reach + o.reach + way.length + (o.next.at_ - o.now.at_).length < (e.at_ - b.frame.at_).length then none else
              let move := closing bodies b o
              some (o,e,move,(c.meet b.frame o e move).foldl (init := none) fun m (_,_,depth) =>
                if depth ≤ 0 then m else some (max (m.getD 0) (depth + max 0.005 (min (free - depth) (o.solid.shape.thin/2)))))
          let parts := parts (far/free) 1000
          -- Stop at a new contact, and before a contact becomes much deeper. A movement along a surface goes on. A body
          -- always moves one part, so the next step can find a second contact with the same solid.
          let part := (List.range' 1 parts).findSome? fun k =>
            let f := after (k.toFloat/parts.toFloat)
            let all := others.flatMap fun (o,e,move,most) =>
              -- A guided solid moves for the same part of the step.
              let e := if o.guided then o.solid.pose (t + dt*k.toFloat/parts.toFloat) else e
              (c.meet f o e move).map fun (p,n,depth) => ((most,if o.guided then o.surface g {w with bodies} p else {}),p,n,depth)
            (c.solid.shape.level all).findSome? fun ((most,under),p,n,depth) =>
              if most.getD 0 < depth && (b.velocity + b.spin.cross (p - f.at_) - under).dot n*dt < -0.02 then some (if most.isSome && 1 < k then k-1 else k,under) else none
          match part with
          | some (k,under) => let share := k.toFloat/parts.toFloat; (share,under.scale (dt*(1-share)))
          | none => (1,{})
        let f := after share
        -- The gravity acts only during the part of the step that the body moves. Otherwise a stop would add energy.
        let b := {b with velocity := b.velocity + Vec.up.scale (g.gravity*dt*(1-share))}
        let shift := apart.foldl (init := ({} : Vec)) fun s (i,other,o,_,n,depth) =>
          -- Of two free bodies the upper one moves. Bodies side by side share the movement.
          let pair := o.solid.drive matches .free ..
          let (part,n) : Float × Vec := if !pair then (if i == c.index then 1 else 0,n)
            else if n.z.abs < 0.5 then (0.5,if i == c.index then n else -n)
            else if n.z < 0 then (if other == some c.index then 1 else 0,-n) else (if i == c.index then 1 else 0,n)
          if i != c.index && other != some c.index then s else
            -- A solid that crosses the body in one step takes it along the whole way.
            let part := if swept.contains (i,o.index) then part else part*0.6
            let crossed := swept.contains (i,o.index)
            let more := part*(if crossed then depth else max 0 (depth-0.005)) - s.dot n
            if (0 < more || crossed) && 0 < part then s + n.scale more else s
        -- The shift stops at a still solid, so it does not move a body through a floor.
        let shift := shift + carry
        let steps := parts (shift.length/free) 1000
        let shift := if steps = 0 then shift else
          let calm := firm.filter fun o => (o.solid.drive matches .still) && (o.next.at_ - f.at_).length < c.reach + o.reach + shift.length
          let deep (f : Frame) (o : Scene) := (c.meet f o o.next {}).foldl (fun m (_,n,depth) => if n.dot shift < 0 then max m depth else m) 0
          let most := calm.map (deep f)
          let go (k : Nat) := {f with at_ := f.at_ + shift.scale (k.toFloat/steps.toFloat)}
          let last := ((List.range' 1 steps).find? fun k => (calm.zip most).any fun (o,m) => max 0.02 m + 0.001 < deep (go k) o).getD (steps+1) - 1
          shift.scale (last.toFloat/steps.toFloat)
        let f := {f with at_ := f.at_ + shift}
        bodies := bodies.set! c.index (some (match c.solid.drive with
          | .free _ _ _ v => if c.solid.pen.any (!·.holds f.at_) then c.solid.tame {frame := c.solid.start,velocity := v} else {b with frame := f}
          | _ => {b with frame := f}))
      | .hinge _ axis limit _ =>
        let a := axis.unit
        let rate := b.spin.dot a
        let want := b.tilt + rate*dt*180/3.141592653589793
        let tilt := if want < -limit then -limit else if limit < want then limit else want
        bodies := bodies.set! c.index (some {b with
          tilt := tilt, spin := if tilt == want then a.scale rate else {}
          frame := c.solid.start.turn c.solid.at_ axis tilt})
      | _ => pure ()
  let pushes := contacts.zipWith (bs := total) fun (i,_,o,p,_) (jn,side) => (i,o.index,p,jn,side)
  let w := {w with steps := w.steps+1,bodies,touched,removed,cracked,pushes,inside,expired := g.lost w.removed removed [] ++ w.expired}
  let plates := g.plates scene
  if plates.isEmpty then return w
  let rest := (calm.map fun calm => calm.loads.filter fun (i,_) => !active.any (·.index == i)).getD []
  return g.latch scene old {w with loads := active.toList.flatMap (loaded plates w) ++ rest}

/-- Advance one player against the solids. The bodies feel the weight and the push of the
player. Give the scene of the same step. A fast player moves in several parts, so a thin solid stops a fall from any height. -/
def stepPlayer (scene : Array Scene) (w : World) (p : Player) (input : Input) : Player × World := Id.run do
  let mut ride := p.ride
  let r := match p.ride with
    | some (speed,jump) => {g.runner with speed := g.runner.speed*speed,jump := g.runner.jump*jump}
    | none => g.runner
  let dt := g.tick
  let mut bodies := w.bodies
  let mut touched := w.touched
  let mut removed := w.removed
  let mut cracked := w.cracked
  let mut armor := p.armor
  let mut stings := false
  let able := p.down ≤ 0
  let want := if able then
      let m := input.move.flat
      let n := m.length
      (if 1 < n then m.scale (1/n) else m).scale r.speed
    else {}
  let mut v := p.velocity
  -- Steer relative to the ground, along its slope.
  match p.ground with
  | some n =>
    let goal := p.base + (want - n.scale (want.dot n))
    let d := goal - v
    let d := d - n.scale (d.dot n)
    let most := r.accel*p.grip*dt*(if able then 1 else 0.2)
    v := v + (if d.length ≤ most then d else d.unit.scale most)
  | none =>
    do
      let d := (want - v).flat
      let most := r.airAccel*dt
      -- Without an input the player keeps the speed in the air. Speed above the own speed fades.
      let fast := v.flat.length - r.speed
      if r.drag.isSome && 0 < fast then
        let drag := r.drag.getD 0
        -- An input against the speed brakes. Another input turns the speed, and only the drag makes it smaller.
        let u := if able && 1e-6 < want.length then v + (if d.length ≤ most then d else d.unit.scale most) else v
        let low := v.flat.length - min (drag*dt) fast
        let brakes := able && want.dot v < 0
        v := if brakes then u else ⟨0,0,u.z⟩ + u.flat.unit.scale (if able && 1e-6 < want.length then max low u.flat.length else low)
      else if able && 1e-6 < want.length then v := v + (if d.length ≤ most then d else d.unit.scale most)
      else if 0 < fast then v := v - v.flat.unit.scale (min most fast)
  if input.jump && able && p.ground.isSome then v := {v with z := r.jump + max 0 p.base.z}
  match p.ground with
  -- On walkable ground the weight presses into the ground, so the player does not slide.
  | some n => if input.jump && able then v := v - ⟨0,0,g.gravity*dt⟩
              else if 0.2 < p.grip then v := v - n.scale (g.gravity*dt) else v := v - ⟨0,0,g.gravity*dt⟩
  | none => v := v - ⟨0,0,g.gravity*dt⟩
  let mut flight := p.flight
  if input.jump && able && p.ground.isNone && 0 < flight then
    flight := max 0 (flight-dt)
    v := {v with z := max v.z (min r.fly (v.z + 3*g.gravity*dt))}
  if p.floats then
    if input.jump && able then v := {v with z := max v.z (min r.fly (v.z + 3*g.gravity*dt))}
    else v := {v with z := max v.z (-1.5)}
  let facing := if 1e-6 < want.length then want.unit else p.facing
  let mut at_ := p.at_
  -- In one part the player moves at most by the radius, so the center of the body stays above a floor that it meets.
  -- The way of a solid near the player counts too.
  let ways := scene.map fun c => if !c.guided then 0 else
    let way := (c.next.toWorld (c.now.toLocal at_) - at_).length
    if c.reach + r.height + 0.5 + way + v.length*dt < (c.next.at_ - at_).length then 0 else way
  let parts := max 1 (parts ((v.length*dt + ways.foldl max 0)/r.radius) 1000)
  let part := dt/parts.toFloat
  let mut ground : Option Vec := none
  let mut base : Vec := {}
  let mut grip : Float := 1
  let mut blow : Float := 0
  let mut wall : Option (Vec × Nat) := none
  let steep := (radians r.slope).cos
  let mid : Float := r.height/2
  let levels : List Float := if (4:Float)*r.radius < r.height then [r.radius,mid,r.height-r.radius] else [r.radius,r.height-r.radius]
  -- Only solids near the player matter in this step.
  let close := scene.filter fun c =>
    let far := c.reach + r.height + 0.5 + v.length*(dt-part)
    let d := at_ + v.scale part - c.next.at_
    d.dot d ≤ far*far && !w.absent c.index
  -- A solid that players can carry does not block them. Otherwise a player could climb on a thrown solid.
  let near := close.filter fun c => c.solid.kind.stands && c.solid.toss.isNone && p.held != some c.index
  -- Guided solids come first, so the still ones have the last word.
  let near := near.filter (·.guided) ++ near.filter (!·.guided)
  -- A guided solid that is deep in the body when the step begins does not push the player until it has left the body.
  let inside := near.toList.filterMap fun c => if !c.guided || r.height < (c.now.at_ - (at_ + ⟨0,0,mid⟩)).length - c.reach then none else
    let long := r.height - 2*r.radius
    let count := max 1 (min 40 (2*long/(max 0.02 c.solid.shape.thin)).ceil.toUInt64.toNat)
    let gap : Float := (List.range (count+1)).foldl (fun m (k : Nat) =>
      min m (c.solid.shape.gap (c.now.toLocal (at_ + ⟨0,0,r.radius + long*k.toFloat/count.toFloat⟩))).1) 1e9
    let most : Float := if p.inside.contains c.index then r.radius else r.radius/2
    if gap < most then some c.index else none
  let mut settled := false
  let mut past := at_
  let mut came := v
  let mut most : Float := 0
  let mut pressed := false
  let mut pushed := false
  let mut thrown := false
  let gates := portals scene w
  let mut turned := facing
  let wide (n : Vec) : Float := r.radius + (mid-r.radius)*n.z.abs
  for pass in [0:3*parts] do
    if pass % 3 = 0 then
      past := at_
      came := v
      most := v.length*part + ways.foldl max 0/parts.toFloat + 0.05
      pressed := false
      -- A player who enters a portal stays upright and leaves the other one at once.
      if let some (a,o) := gates.find? fun (a,_) => a.enters (at_ + ⟨0,0,mid⟩) (v.scale part) wide then
        at_ := o.leaves wide - ⟨0,0,mid⟩
        v := through a.next o.next v
        let ahead := (through a.next o.next facing).flat
        if 0.1 < ahead.length then turned := ahead.unit
        ground := none
        wall := none
        thrown := true
        break
      at_ := at_ + v.scale part
      settled := false
    if settled then continue
    let mut clear := true
    for c in near do
      let body := (bodies[c.index]?).join
      let f := match body with
        | some b => b.frame
        | none => if !c.guided || pass/3+1 = parts then c.next else c.solid.pose (g.time w + part*(pass/3+1).toFloat)
      for h in levels do
        let q := at_ + ⟨0,0,h⟩
        if let some (depth,n) := c.touch f q r.radius then
          -- Only the feet of a falling player meet a cloud.
          if c.solid.kind == .cloud && !(h == r.radius && 0.7 < n.z && depth < 0.3 &&
            (v - c.surface g w (q - n.scale r.radius)).z ≤ 0.01) then continue
          if inside.contains c.index then
            if c.solid.hurts then stings := true
            continue
          if c.guided then
            pressed := true
            pushed := true
          clear := false
          at_ := at_ + n.scale depth
          -- The contact before this one can have pushed the same body.
          let body := (bodies[c.index]?).join
          let spot := q - n.scale (r.radius - depth)
          let under := match body with
            | some b => pointSpeed b spot
            | none => c.surface g w spot
          let before := v
          let vn := (v - under).dot n
          if vn < 0 then
            if n.z < 0.7 then blow := max blow (under.dot n)
            match body with
            | some b =>
              let j := -vn / (1/r.mass + ease c.solid b spot n)
              v := v + n.scale (j/r.mass)
              bodies := bodies.set! c.index (some (c.solid.tame (push c.solid b spot (n.scale (-j)))))
              if !touched.contains c.index then touched := c.index :: touched
            | none => v := v - n.scale vn
          let stomp := 0 < c.solid.launch && 0.5 < n.z
          if c.solid.hurts && stomp && !removed.contains c.index then removed := g.remove removed [c.index]
          if c.solid.hurts && !stomp then stings := true
          if let some s := c.solid.breaks then
            if !cracked.any (·.1 == c.index) then
              cracked := (c.index,w.steps + (s/dt).round.toUInt64.toNat) :: cracked
          if 0 < c.solid.launch && (stomp || !c.solid.hurts) then
            thrown := true
            -- A stomp throws the player straight up, and the top of a box throws along its own axis.
            if c.solid.hurts then v := {before with z := c.solid.launch + max 0 under.z}
            else
              let top := (c.solid.shape matches .box _) && 0.5 < n.dot f.ez
              let axis := if top then f.ez else n
              if top then v := before
              v := v + axis.scale (c.solid.launch - (v - under).dot axis)
          else if steep ≤ n.z then
            ground := some n
            base := under
            grip := c.solid.grip
          else if -0.3 < n.z then wall := some (n,c.index)
    if clear then settled := true
    if clear || pass % 3 = 2 then
      -- A push of a guided solid is not longer than the movement of this part.
      let way := at_ - past
      let long := pressed && most < way.length
      if long then at_ := past + way.unit.scale most
      -- A movement that ends deeper in a still solid does not take place. Nothing presses a player through a floor.
      if long || !clear then
        -- A body in a cloud is not deep in a solid. Otherwise a player in a cloud could go into the wall behind it.
        let deep (p : Vec) := near.foldl (init := (0 : Float)) fun m c => if !(c.solid.drive matches .still) then m else
          levels.foldl (fun m h => match c.touch c.next (p + ⟨0,0,h⟩) r.radius with
            | some (depth,n) => if c.solid.kind == .cloud && !(h == r.radius && 0.7 < n.z && depth < 0.3) then m else max m depth
            | none => m) m
        let now := deep at_
        let old := deep past
        if 0.05 < now && old < now then
          -- Keep the part of the movement that does not go deeper.
          let way := at_ - past
          let free (d : Vec) := deep (past + d) ≤ max 0.05 (old + 1e-6)
          let up : Vec := ⟨0,0,came.z*part⟩
          -- The player can also slide along each still wall.
          let along := near.toList.flatMap fun c => if !(c.solid.drive matches .still) then [] else
            levels.filterMap fun h => (c.touch c.next (past + ⟨0,0,h⟩) r.radius).bind fun (_,n) =>
              if n.flat.length < 0.1 then none else
                let n := n.flat.unit
                some (came.flat.scale part - n.scale (came.scale part |>.dot n))
          let ways : List Vec := (if 0 < came.z then [came.scale part,up] else []) ++ [way.flat,came.flat.scale part] ++ along ++ [⟨0,0,way.z⟩]
          let d := (ways.find? free).getD {}
          at_ := past + d
          -- Walls that hold a falling player stop the fall. They are no ground, so the player cannot climb by jumps.
          if v.z < 0 && d.z == 0 then v := {v with z := 0}
  let facing := turned
  -- A guided solid that squeezes a player out does not make the player faster than the solid.
  if pushed && !thrown then
    let push := near.foldl (init := (0 : Float)) fun m c => if !c.guided then m else
      let way := c.next.toWorld (c.now.toLocal p.at_) - p.at_
      max m ((if c.solid.upright then way.flat.length else way.length) + c.solid.belt.length*dt)
    -- The gravity can still make a player who slides faster.
    let quick := max (p.velocity.flat.length + g.gravity*dt) (r.speed + push/dt)
    if quick < v.flat.length then v := v - v.flat + v.flat.unit.scale quick
    let way := (at_ - p.at_).flat
    if quick*dt + 0.05 < way.length then at_ := at_ - way + way.unit.scale (quick*dt + 0.05)
  -- Armor absorbs the touch of a solid that hurts.
  let mut safe := max 0 (p.safe-dt)
  if stings && p.safe ≤ 0 && p.down ≤ 0 then
    if ride.isSome then
      ride := none
      safe := 1.5
    else if 0 < armor then
      armor := armor-1
      safe := 1.5
    else blow := max blow (r.sturdy+1)
  let mut taken := []
  let mut floats := g.pools.any (·.holds (at_ + ⟨0,0,mid⟩))
  for c in close do
    if !c.solid.kind.stands && levels.any fun h => (c.touch c.next (at_ + ⟨0,0,h⟩) r.radius).isSome then
      match c.solid.kind with
      | .item more time =>
        armor := armor + more
        flight := flight + time
        taken := c.index :: taken
        removed := g.remove removed [c.index]
      | .ride speed jump =>
        ride := some (speed,jump)
        taken := c.index :: taken
        removed := g.remove removed [c.index]
      | .warp to =>
        at_ := to
        v := {}
        ground := none
        wall := none
      | .vine => floats := true
      | .portal _ | .block | .cloud => pure ()
  let struck := r.sturdy < blow && p.down ≤ 0
  if struck then
    v := v + ⟨0,0,blow*0.4⟩
    ground := none
  -- Take, carry or throw a solid.
  let mut held := p.held
  let chest := at_ + ⟨0,0,mid⟩
  if struck || !input.hold then
    if let some i := held then
      if let (some s,some b) := (g.solids[i]?,(bodies[i]?).join) then
        bodies := bodies.set! i (some {b with velocity := v + facing.scale (s.toss.getD 0)})
      held := none
  else if held.isNone && able then
    held := (close.find? fun c => c.solid.toss.isSome && !w.held.contains c.index &&
      ((bodies[c.index]?).join.any fun b => (b.frame.at_ - chest).length < c.reach + r.radius + 0.8)).map (·.index)
  if let some i := held then
    if let (some s,some b) := (g.solids[i]?,(bodies[i]?).join) then
      let place := chest + facing.scale (r.radius + s.shape.reach + 0.05)
      bodies := bodies.set! i (some {b with frame := {b.frame with at_ := place},velocity := v,spin := {}})
      if !touched.contains i then touched := i :: touched
  -- Plates under the player, and open doors that would shut on the player.
  let mut treads := w.treads
  if g.solids.any (!·.pressed.isEmpty) then
    for c in g.plates scene do
      if !treads.contains c.index && !w.absent c.index && ((c.touch c.next (at_ + ⟨0,0,r.radius⟩) (r.radius+0.03)).any fun (_,n) => 0.7 < n.z) then
        treads := c.index :: treads
    for i in w.open_ do
      if let some c := scene[i]? then
        if !treads.contains i && levels.any fun h => (c.touch (c.solid.pose (g.time w + dt)) (at_ + ⟨0,0,h⟩) r.radius).isSome then treads := i :: treads
  return (⟨at_,v,ground,base,grip,if struck then r.down else max 0 (p.down-dt),p.hits + (if struck then 1 else 0),armor,safe,flight,ride,facing,held,wall,floats,inside⟩,
    {w with bodies,touched,removed,cracked,treads,expired := g.lost w.removed removed taken ++ w.expired,held := if held == p.held then w.held else held.toList ++ w.held.filter (some · != p.held)})

/-- One step of the level without players. All runs of a search share it. -/
structure Beat where
  scene : Array Scene
  calm : World
  deriving Inhabited

/-- Beats from the start of the clock. -/
def beats (count : Nat) : Array Beat := Id.run do
  let fixed := Scene.fixed g
  let mut w := g.begin_
  let mut out := #[]
  for _ in [0:count] do
    let scene := g.scene fixed w
    w := g.stepBodies scene w
    out := out.push ⟨scene,w⟩
  return out

/-- The scene of a world whose touched solids differ from the beat. -/
def Beat.at_ (b : Beat) (w : World) : Array Scene :=
  let scene := w.touched.foldl (fun scene i => match (w.bodies[i]?).join with
    | some body => scene.modify i fun c => {c with now := body.frame,next := body.frame}
    | none => scene) b.scene
  -- Removed solids and open doors lie far below the level.
  (w.removed ++ w.open_.filter fun i => !w.removed.contains i).foldl (fun scene i => scene.modify i fun c =>
    let f := {c.now with at_ := c.now.at_ - depth}
    {c with now := f,next := f}) scene

/-- Advance the level and one player by one step. -/
def step (beat : Beat) (w : World) (p : Player) (input : Input) : World × Player :=
  let scene := beat.at_ w
  let (p,w') := g.stepPlayer scene w p input
  (g.stepBodies scene w' (some beat.calm),p)

end Blockout
end Gamelib
