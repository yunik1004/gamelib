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

/-- What a touch of a player does. Players and bodies pass through an item and a warp.
* `item` disappears when a player takes it. It gives `armor`, and each point absorbs one touch of a
  solid that hurts. It also gives `flight` seconds in the air. A jump input in the air uses them.
* `ride` is an animal that multiplies the speed and the jump of the player. A touch of a solid that
  hurts removes the animal and not the player.
* `warp` moves the player to a place and stops the player.
* `cloud` carries a player who falls onto its top. The player can jump up through it. Bodies fall
  through it and it does not hide anything.
* `vine` lets a player who touches it climb with the jump input. -/
inductive Kind where
  | block
  | item (armor : Nat := 0) (flight : Float := 0)
  | ride (speed jump : Float)
  | warp (to : Vec)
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
  toss : Option Float := none
  cap : Option Float := none
  pen : Option Zone := none
  deriving Repr, BEq, Inhabited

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
  deriving Repr, BEq, Inhabited

/-- What a player does during a step: a direction with a length up to one, and a jump. With `hold`
the player takes a solid with `toss` within reach and carries it. The player throws it when `hold` ends. -/
structure Input where
  move : Vec := {}
  jump : Bool := false
  hold : Bool := false
  deriving Repr, BEq, Inhabited

/-- Problems in the numbers of a level. -/
inductive Issue where
  | badShape (name : String)
  | badDrive (name : String)
  | badRunner
  | sameName (name : String)
  /-- A solid needs a name that no other solid has. -/
  | badNeed (name : String)
  deriving Repr, BEq

variable (g : Blockout)

def issues : List Issue :=
  let pos (x : Float) := 0 < x && x.isFinite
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
    | .path stops p _ => 0 < stops.size && pos p
    | .hinge m a l k => pos m && axis a && 0 ≤ l && 0 ≤ k && !(s.shape matches .hills ..)
    -- A disc is not a row of balls, so it cannot roll freely here.
    | .free m e .. => pos m && pos e && match s.shape with
      | .hills .. => false
      | .cylinder r h => 2*r ≤ h
      | _ => true
  let drive (s : Solid) : Bool := drive s && (s.toss.isNone || s.drive matches .free ..) &&
    s.cap.all (fun v => pos v && reacts s) && s.pen.all fun z => (s.drive matches .free ..) && z.holds s.at_
  let r := g.runner
  let names := g.solids.toList.map (·.name)
  (g.solids.toList.flatMap fun s => (if shape s.shape then [] else [.badShape s.name]) ++
    (if drive s then [] else [.badDrive s.name])) ++
  (names.eraseDups.filterMap fun n => if 1 < names.count n then some (.sameName n) else none) ++
  (g.solids.toList.filterMap fun s =>
    if s.needs.all fun n => n != s.name && names.contains n then none else some (.badNeed s.name)) ++
  (if pos r.radius && 2*r.radius ≤ r.height && pos r.mass && pos r.speed && pos r.jump &&
      pos g.gravity && pos g.tick then [] else [.badRunner])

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

/-- Remove the solids that break at this step. -/
def settle (w : World) : World :=
  if w.cracked.isEmpty then w else
  let due := w.cracked.filterMap fun (i,at_) => if at_ ≤ w.steps then some i else none
  if due.isEmpty then w else
  {w with removed := g.remove w.removed due,cracked := w.cracked.filter fun (i,_) => !due.contains i}

def time (w : World) : Float := w.steps.toFloat * g.tick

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

/-- Contact of a ball with a solid. The normal points to the ball and the depth is positive. -/
def Scene.touch (c : Scene) (f : Frame) (p : Vec) (r : Float) : Option (Float × Vec) :=
  let d := p - f.at_
  let far := c.reach + r
  if far*far < d.dot d then none else
  let (gap,n) := c.solid.shape.gap (f.toLocal p)
  if gap < r then some (r-gap,f.dir n) else none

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

/-- Touched solids and all solids that can reach them. -/
private def Scene.active (scene : Array Scene) (w : World) : List Nat := Id.run do
  let mut out := w.touched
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

/-- Advance the solids that react to forces. Contacts use Coulomb friction. `calm` gives the solids
after this step if no player touches them. Then the step computes only the touched ones. -/
def stepBodies (scene : Array Scene) (w : World) (calm : Option World := none) : World := Id.run do
  let dt := g.tick
  let w := g.settle w
  let mut bodies := w.bodies
  if bodies.all (·.isNone) then return {w with steps := w.steps+1}
  let mut touched := w.touched
  let mut active := scene
  if let some calm := calm then
    if touched.isEmpty then return {calm with removed := w.removed,cracked := w.cracked}
    let live := Scene.active scene w
    touched := live
    active := scene.filter fun c => live.contains c.index
    bodies := calm.bodies.mapIdx fun i b => if live.contains i then w.bodies.getD i b else b
  let t := g.time w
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
  -- Contacts of the free bodies, found once per step.
  let mut contacts : Array (Nat × Option Nat × Scene × Vec × Vec × Float) := #[]
  for c in active do
    if let .free .. := c.solid.drive then
      if let some b := (bodies[c.index]?).join then
        for (q,r) in c.solid.shape.probes do
          let p := b.frame.toWorld q
          for o in scene do
            if o.index != c.index && o.solid.kind == .block then
              let f := ((bodies[o.index]?).join.map (·.frame)).getD o.next
              if let some (depth,n) := o.touch f p r then
                let other := if ((bodies[o.index]?).join).isSome then some o.index else none
                contacts := contacts.push (c.index,other,o,p - n.scale (r - depth/2),n,depth)
  -- A thrown solid removes enemies and breaks walls.
  let mut removed := w.removed
  let mut cracked := w.cracked
  for (i,_,o,_,n,_) in contacts do
    if (g.solids[i]?).any (·.toss.isSome) && ((bodies[i]?).join.any fun b => b.velocity.dot n < -3) then
      if o.solid.hurts && 0 < o.solid.launch && !removed.contains o.index then removed := g.remove removed [o.index]
      if o.solid.breaks.isSome && !cracked.any (·.1 == o.index) then cracked := (o.index,w.steps+1) :: cracked
  -- Each contact keeps its total impulse, so later passes can take back a part of it. Change the
  -- order in every other pass and step, so that no side of a body has an advantage.
  let speedAt (bodies : Array (Option Body)) (i : Nat) (other : Option Nat) (o : Scene) (p : Vec) : Vec :=
    let under := match other.bind fun j => (bodies[j]?).join with
      | some r => pointSpeed r p
      | none => o.surface g {w with bodies := bodies} p
    ((bodies[i]?).join.map fun b => pointSpeed b p - under).getD {}
  -- A hard contact bounces with a quarter of its speed.
  let bounce := contacts.map fun (i,other,o,p,n,_) =>
    let vn := (speedAt bodies i other o p).dot n
    if vn < -2 then -vn/4 else 0
  let mut total : Array (Float × Vec) := contacts.map fun _ => (0,{})
  let count := contacts.size
  for pass in [0:8] do
    for k in [0:count] do
      let k := if (pass+w.steps) % 2 = 0 then k else count-1-k
      let some (i,other,o,p,n,_) := contacts[k]? | continue
      let some s := g.solids[i]? | continue
      let some b := (bodies[i]?).join | continue
      let rival := other.bind fun j => (bodies[j]?).join
      let inv (n : Vec) := ease s b p n + (rival.map fun r => ease o.solid r p n).getD 0
      let v := speedAt bodies i other o p
      let (jn,side) := total.getD k (0,{})
      let jn' := max 0 (jn + (bounce.getD k 0 - v.dot n) / inv n)
      let slip := v - n.scale (v.dot n)
      let speed := slip.length
      let want := if speed < 1e-6 then side else side - slip.scale (1 / inv (slip.scale (1/speed)))
      let most := 0.6*o.solid.grip*jn'
      let side' := if want.length ≤ most then want else want.unit.scale most
      let j := n.scale (jn'-jn) + (side' - side)
      total := total.set! k (jn',side')
      bodies := bodies.set! i (some (push s b p j))
      if let (some k,some r) := (other,rival) then bodies := bodies.set! k (some (push o.solid r p (-j)))
  -- Move, then remove most of the overlap.
  for c in active do
    if let some b := (bodies[c.index]?).join then
      let b := c.solid.tame b
      match c.solid.drive with
      | .free .. =>
        let w := b.spin.length
        let f := {b.frame with at_ := b.frame.at_ + b.velocity.scale dt}
        let f := if w < 1e-6 then f else (f.turn f.at_ b.spin (w*dt*180/3.141592653589793)).tidy
        let shift := contacts.foldl (init := ({} : Vec)) fun s (i,_,_,_,n,depth) =>
          if i != c.index then s else
            let more := 0.6*(max 0 (depth-0.005)) - s.dot n
            if 0 < more then s + n.scale more else s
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
  return ⟨w.steps+1,bodies,touched,removed,cracked⟩

/-- Advance one player against the solids. The bodies feel the weight and the push of the
player. Give the scene of the same step. -/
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
      if able && 1e-6 < want.length then v := v + (if d.length ≤ most then d else d.unit.scale most)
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
  let mut at_ := p.at_ + v.scale dt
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
    let far := c.reach + r.height + 0.5
    let d := at_ - c.next.at_
    d.dot d ≤ far*far && !w.removed.contains c.index
  -- A solid that players can carry does not block them. Otherwise a player could climb on a thrown solid.
  let near := close.filter fun c => c.solid.kind.stands && c.solid.toss.isNone && p.held != some c.index
  for _ in [0:3] do
    let mut clear := true
    for c in near do
      let body := (bodies[c.index]?).join
      let f := (body.map (·.frame)).getD c.next
      for h in levels do
        let q := at_ + ⟨0,0,h⟩
        if let some (depth,n) := c.touch f q r.radius then
          -- Only the feet of a falling player meet a cloud.
          if c.solid.kind == .cloud && !(h == r.radius && 0.7 < n.z && depth < 0.3 &&
            (v - c.surface g w (q - n.scale r.radius)).z ≤ 0.01) then continue
          clear := false
          at_ := at_ + n.scale depth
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
    if clear then break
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
  let mut floats := g.pools.any (·.holds (at_ + ⟨0,0,mid⟩))
  for c in close do
    if !c.solid.kind.stands && levels.any fun h => (c.touch c.next (at_ + ⟨0,0,h⟩) r.radius).isSome then
      match c.solid.kind with
      | .item more time =>
        armor := armor + more
        flight := flight + time
        removed := g.remove removed [c.index]
      | .ride speed jump =>
        ride := some (speed,jump)
        removed := g.remove removed [c.index]
      | .warp to =>
        at_ := to
        v := {}
        ground := none
        wall := none
      | .vine => floats := true
      | .block | .cloud => pure ()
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
    held := (close.find? fun c => c.solid.toss.isSome &&
      ((bodies[c.index]?).join.any fun b => (b.frame.at_ - chest).length < c.reach + r.radius + 0.8)).map (·.index)
  if let some i := held then
    if let (some s,some b) := (g.solids[i]?,(bodies[i]?).join) then
      let place := chest + facing.scale (r.radius + s.shape.reach + 0.05)
      bodies := bodies.set! i (some {b with frame := {b.frame with at_ := place},velocity := v,spin := {}})
      if !touched.contains i then touched := i :: touched
  return (⟨at_,v,ground,base,grip,if struck then r.down else max 0 (p.down-dt),p.hits + (if struck then 1 else 0),armor,safe,flight,ride,facing,held,wall,floats⟩,
    {w with bodies,touched,removed,cracked})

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
  -- Removed solids lie far below the level.
  w.removed.foldl (fun scene i => scene.modify i fun c =>
    let f := {c.now with at_ := c.now.at_ - ⟨0,0,100000⟩}
    {c with now := f,next := f}) scene

/-- Advance the level and one player by one step. -/
def step (beat : Beat) (w : World) (p : Player) (input : Input) : World × Player :=
  let scene := beat.at_ w
  let (p,w') := g.stepPlayer scene w p input
  (g.stepBodies scene w' (some beat.calm),p)

end Blockout
end Gamelib
