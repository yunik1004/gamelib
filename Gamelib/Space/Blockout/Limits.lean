import Gamelib.Core.Decimal
import Gamelib.Space.Ascent
import Gamelib.Space.Blockout.Trek
import Gamelib.Space.Envelope

/-! Compute the limits of a blockout and prove that no input leads past an obstacle. -/

namespace Gamelib.Blockout

open Angle (radians)

/-- The part of a level that a proof covers. `low` and `high` are its corners. In a side view the player
keeps the second coordinate of the start. A fall of `drop` meters onto an edge can turn into speed along the
ground. The limits add the way that this speed gives. -/
structure Region where
  low : Vec
  high : Vec
  side : Bool := true
  cell : Float := 0.5
  drop : Float := 2
  deriving Repr, Inhabited

/-- One unit of an envelope is a micrometer. -/
def Region.unit : Float := 1000000
def Region.whole (x : Float) : Int := (x*unit).floor.toInt64.toInt
def Region.natural (x : Float) : Nat := (x*unit).ceil.toUInt64.toNat

open Region (whole natural)

namespace Region
variable (r : Region)
def key (p : Vec) : Envelope.Cell := let c := (natural r.cell : Int); (whole p.x/c,whole p.y/c,whole p.z/c)
def middle (k : Envelope.Cell) : Vec :=
  let at_ (i : Int) := (Float.ofInt i + 0.5)*r.cell
  ⟨at_ k.1,if r.side then r.low.y else at_ k.2.1,at_ k.2.2⟩
/-- Cells that the region holds. -/
def cells : List Envelope.Cell :=
  let (x0,y0,z0) := r.key r.low
  let (x1,y1,z1) := r.key r.high
  let span (a b : Int) := (List.range (b-a+1).toNat).map fun i : Nat => a + i
  (span x0 x1).flatMap fun x => (if r.side then [y0] else span y0 y1).flatMap fun y => (span z0 z1).map fun z => (x,y,z)
/-- The edge of the region without its bottom. A movement that leaves here counts as a success, so
the proof does not depend on the size of the region. `Trail.bars` adds the bottom if a player can fall through it. -/
def edge (k : Envelope.Cell) : Bool :=
  let (x0,y0,_) := r.key r.low
  let (x1,y1,z1) := r.key r.high
  k.1 == x0 || k.1 == x1 || k.2.2 == z1 || (!r.side && (k.2.1 == y0 || k.2.1 == y1))
end Region

/-- The reason why a level has no limits. -/
inductive Unbounded where
  /-- The solid gives flight or endless speed, is a portal, or `issues` reports its shape or its movement. -/
  | solid (name : String)
  /-- `issues` reports the body, the gravity or the tick. Or `airAccel` or `drag` is zero, so speed never fades. -/
  | runner
  /-- One tick of the fastest movement passes more than 100000 cells. -/
  | speed
  /-- The region needs finite corners and a positive cell. -/
  | region
  /-- The start or the target of a warp has no support. -/
  | start
  deriving Repr, BEq

private def period : Drive → Float
  | .spin _ rate .. => if rate == 0 then 0 else 360/rate.abs
  | .swing _ _ p .. | .path _ p _ => p
  | _ => 0

/-- The solid blocks the same place for the whole time. It does not move, open or break, and a stomp does not remove it. -/
private def Solid.shut (s : Solid) : Bool :=
  s.drive == .still && s.kind == .block && s.gone.isNone && s.breaks.isNone && s.needs.isEmpty && s.pressed.isEmpty && !(s.hurts && 0 < s.launch)

/-- False when a solid stays far outside the region. Such a solid does not matter, because a movement that leaves
the region ends the proof. -/
def Region.touches (r : Region) (body : Runner) (s : Solid) : Bool :=
  let way := match s.drive with
    | .path stops .. => stops.foldl (fun m v => max m v.length) 0
    | .spin _ _ v _ | .swing _ _ _ v _ => 2*v.length
    | .free .. => 1e9
    | _ => 0
  let far := s.shape.reach + way + 1 + body.height
  let inside (x low high : Float) : Bool := low - far ≤ x && x ≤ high + far
  inside s.at_.x r.low.x r.high.x && inside s.at_.z r.low.z r.high.z &&
    inside s.at_.y r.low.y (if r.side then r.low.y else r.high.y)

/-- The greatest speed of the surface of a solid that turns. A hinge gets its speed from a player who falls up to `drop` meters. -/
private def Solid.whirl (s : Solid) (gravity drop : Float) : Float := match s.drive with
  | .spin _ rate p _ => radians rate.abs * (s.shape.reach + p.length)
  | .swing _ angle time p _ => radians angle.abs * 6.2832/time * (s.shape.reach + p.length)
  | .hinge .. => s.cap.getD (2*gravity*(drop+1)).sqrt
  | .free .. => 2*s.cap.getD 0
  | _ => 0

/-- The places of a solid without weight in one period, each with the place one tick later. -/
private def Solid.visits (s : Solid) (dt : Float) : Array (Frame × Frame) :=
  if let .hinge _ axis limit _ := s.drive then
    -- Each tilt can occur at any time.
    (List.range 25).toArray.map fun i => let f := s.start.turn s.at_ axis (limit*(i.real-12)/12); (f,f)
  else
  let time := period s.drive
  -- A slow solid needs no more than 7200 places. A fast one on a path needs a place for each six centimeters.
  let apart := match s.drive with
    | .path stops .. =>
      let l := stops.toList
      let long := (l.zip (l.drop 1 ++ l.take 1)).foldl (fun m (a,b) => max m (b-a).length) 0.01
      min 0.05 (0.06*time/(long*stops.size.real))
    | _ => 0.05
  let count := if time == 0 then 1 else max 1 (parts (time/apart) 7200)
  let s' := {s with gone := none}
  let all := (List.range count).toArray.flatMap fun i =>
    let t := s.wait + time*i.real/count.real
    let (now,next) := (s'.pose t,s'.pose (t+dt))
    -- A player who jumps gets the speed that the solid had in the last tick. It counts where the solid slows down or turns back.
    let old := if time == 0 then now else s'.pose (t+time-dt)
    let same := {now with at_ := now.at_ + (now.at_ - old.at_)}
    if (next.at_ - now.at_).z + 1e-6 < (now.at_ - old.at_).z then #[(now,next),(now,same)] else #[(now,next)]
  -- Skip places near the last one unless the solid turns or rises faster.
  let turns := (s.drive matches .spin ..) || (s.drive matches .swing ..)
  all.foldl (init := #[]) fun out (a,b) => match out.back? with
    | some (c,d) => if !turns && (a.at_ - c.at_).length < 0.12 && (b.at_ - a.at_).z ≤ (d.at_ - c.at_).z + 1e-6 then out else out.push (a,b)
    | none => #[(a,b)]

/-! ## The limits of a trail -/

/-- The places of a solid in one period, each with the place one tick later. -/
private abbrev Visits := Array (Frame × Frame)

/-- The part of a level that matters for a region, with the greatest speeds in it. -/
private structure Site where
  r : Region
  /-- The level without the solids that `Region.touches` leaves out. -/
  g : Blockout
  /-- The runner with the greatest factors of all animals, counted from the start. -/
  body : Runner
  /-- The least change of the speed in the air. -/
  ease : Float
  /-- Solids that always block the same place. -/
  still : Array Scene
  /-- Solids without weight that move, break or open. -/
  moving : List (Solid × Visits)
  /-- Solids with weight that players do not carry. -/
  loose : List Solid
  /-- The greatest speed of a solid that carries the player, and the greatest flat speed of the player with all help. -/
  speed : Float
  run : Float

/-- A player can stomp this solid, so nobody stands on it. It pushes the player only at its own place. -/
private def Solid.stomps (s : Solid) : Bool := s.hurts && 0 < s.launch
/-- A launch of this solid goes straight up. Balls, cylinders and tilted boxes throw the player to the side too. -/
private def Solid.straight (s : Solid) : Bool := s.hurts || s.upright

/-- The greatest speed over the ground, and the greatest speed in all directions. -/
private def Visits.pace (v : Visits) (dt : Float) : Float := v.foldl (fun m (a,b) => max m ((b.at_ - a.at_).flat.length/dt)) 0
private def Visits.fastest (v : Visits) (dt : Float) : Float := v.foldl (fun m (a,b) => max m ((b.at_ - a.at_).length/dt)) 0

/-- Reject a region or a level for which the limits do not hold. A pair of portals gives a player who falls again and again any speed. A player can push a solid with weight again and again, so
only `cap` and `pen` limit it. -/
private def Trail.check (c : Trail) (r : Region) : Except Unbounded Unit := do
  -- Numbers that are not finite would give an endless list of cells.
  if !(0 < r.cell && (r.cell+r.drop+r.low.x+r.low.y+r.low.z+r.high.x+r.high.y+r.high.z).isFinite) then throw .region
  for i in c.level.issues do match i with
    | .badShape s | .badDrive s => throw (.solid s)
    | .badRunner => throw .runner
    | _ => pure ()
  let body := c.level.runner
  if !(0 < min body.airAccel (body.drag.getD body.airAccel)) then throw .runner
  for s in c.level.solids do
    if !r.touches body s then continue
    if s.kind matches .portal _ then throw (.solid s.name)
    if s.toss.isNone && ((s.drive matches .free ..) && (s.cap.isNone || s.pen.isNone) || (match s.kind with | .item _ f => 0 < f | _ => false)) then throw (.solid s.name)

/-- Collect the solids of the region and their greatest speeds. -/
private def Site.of (c : Trail) (r : Region) : Site :=
  let g := {c.level with solids := c.level.solids.filter (r.touches c.level.runner)}
  let dt := g.tick
  let (fast,high) := g.solids.foldl (init := ((1 : Float),(1 : Float))) fun (a,b) s => match s.kind with
    | .ride x y => (max a x,max b y)
    | _ => (a,b)
  let body := {g.runner with speed := g.runner.speed*fast,jump := g.runner.jump*high}
  let moving := (g.solids.toList.filter fun s => !s.shut && s.toss.isNone && !(s.drive matches .free ..)).map fun s => (s,s.visits dt)
  let loose := g.solids.toList.filter fun s => s.toss.isNone && s.drive matches .free ..
  let speed := moving.foldl (init := (0 : Float)) fun m (s,v) => if s.kind.stands && !s.stomps then max m (max (s.whirl g.gravity r.drop) (Visits.pace v dt)) else m
  let speed := loose.foldl (fun m s => max m (s.whirl g.gravity r.drop)) speed
  let belts := g.solids.foldl (fun m s => max m s.belt.flat.length) 0
  let side := g.solids.foldl (fun m s => if s.straight then m else max m s.launch) 0
  {r,g,body,moving,loose,speed,ease := min body.airAccel (body.drag.getD body.airAccel)
   still := (Scene.fixed g).filter fun c => c.solid.shut,run := body.speed + speed + belts + side}

namespace Site
variable (x : @& Site)

private def tick : Float := x.g.tick
private def whirl (s : Solid) : Float := s.whirl x.g.gravity x.r.drop
/-- Half of the longest way through a cell. -/
private def half : Float := x.r.cell*(if x.r.side then 0.7072 else 0.8661)
/-- The heights of the balls that stand for the body. -/
private def levels : List Float := [x.body.radius,x.body.height/2,x.body.height-x.body.radius]
/-- A player who lands in the next tick stops there, so the fall ends this number of meters early. -/
private def soon : Float := 0.5
/-- The distance from a solid at which a player in a cell can touch it. -/
private def span (s : Solid) : Float := s.shape.reach + x.half + x.body.radius + x.body.height

/-! ### Speeds of one contact -/

/-- The greatest upward speed after the contact with an edge. An edge turns a part of the run into height. -/
private def clip (speed : Float) : Float := (speed + (speed*speed + x.run*x.run).sqrt)/2 + 0.3

/-- The greatest upward speed after a launch. The edge of the solid turns a part of the run into height, also right after a jump. -/
private def toss (s : Solid) : Float := if s.straight then x.clip s.launch else ((List.range 21).map fun i : Nat =>
  let c := 0.5 + i.real/40
  x.clip (x.body.jump*(1-c*c) + c*s.launch + c*(1-c*c).sqrt*x.run)).foldl max 0

/-- The upward speed of a hit at a place where the solid hurts or strikes the player. -/
private def knock (s : Solid) (v : Visits) : Float :=
  let fast := v.fastest x.tick + x.whirl s + s.belt.length
  if s.kind.stands && (s.hurts || x.body.sturdy < fast) then 0.4*(max (x.body.sturdy+1) fast) else 0

/-- The solid touches a player whose feet are in the cell with the middle `p`. -/
private def touches (s : Solid) (now : Frame) (p : Vec) : Bool :=
  (p - now.at_).length ≤ x.span s + 0.2 && x.levels.any fun h => (s.shape.gap (now.toLocal (p + ⟨0,0,h⟩))).1 ≤ x.half + x.body.radius + x.r.cell/4

/-- The greatest upward speed that the solid at one place gives to a player whose feet are in the cell with the middle `p`. -/
private def lift (s : Solid) (now next : Frame) (p : Vec) : Float := Id.run do
  let body := x.body
  let cell := x.r.cell
  if (p - now.at_).length > x.span s + soon + 0.2 then return 0
  let levels := x.levels
  let within (far : Float) : Bool := levels.any fun h => (s.shape.gap (now.toLocal (p + ⟨0,0,h⟩))).1 ≤ far
  if s.kind == .vine then return if within (x.half + body.radius + 0.1) then body.fly + 0.5 else 0
  if !s.kind.stands then return 0
  if !within (x.half + body.radius + cell/4 + soon + 0.05) then return 0
  let push := if s.stomps || !s.upright then ((next.at_ - now.at_).flat.length)/x.tick else 0
  let rise := max 0 ((next.at_ - now.at_).z/x.tick) + x.whirl s + push
  let steep := (radians body.slope).cos - 0.15
  let rest := rise + 1.2*x.g.gravity*x.tick
  let launched := if 0 < s.launch then x.toss s + rise else 0
  let mut best : Float := 0
  let e := cell/2
  for dx in [-e,-e/2,0,e/2,e] do
    for dy in if x.r.side then [0] else [-e,0,e] do
      for dz in [-e,-e/2,0,e/2,e] do
        for h in levels do
          let (gap,n) := s.shape.gap (now.toLocal (p + ⟨dx,dy,dz+h⟩))
          let n := now.dir n
          if gap ≤ body.radius + cell/4 + soon && 0.02 < n.z && !(s.kind == .cloud && (h != body.radius || n.z < 0.6)) then
            best := max best rest
            if body.radius + cell/4 < gap then continue
            best := max best (max (if steep ≤ n.z then body.jump + rise else rise + x.clip body.jump) launched)
  return best

/-- The greatest upward speed in water at a cell, or zero outside. -/
private def swim (p : Vec) : Float :=
  let cell := x.r.cell
  if x.g.pools.any fun z => ({z with size := z.size + ⟨cell,cell,cell+0.1⟩} : Zone).holds (p + ⟨0,0,x.body.height/2⟩) then max x.body.jump (x.body.fly + 0.5) else 0

/-- The cells of the region up to `far` from a place. Only cells of the region can be free. -/
private def around (at_ far : Vec) : List Envelope.Cell :=
  let r := x.r
  let at_ := if r.side then {at_ with y := r.low.y} else at_
  let far := if r.side then {far with y := 0} else far
  let low := at_ - far
  let high := at_ + far
  ({r with low := ⟨max low.x r.low.x,max low.y r.low.y,max low.z r.low.z⟩
           high := ⟨min high.x r.high.x,min high.y r.high.y,min high.z r.high.z⟩} : Region).cells

end Site

/-! ### Cells -/

/-- The cells in which a player can be, the greatest upward way of one tick in the cells with support, and the cells in which something hits the player. `hard` is the greatest speed of a hit. -/
private structure Marks where
  free : Std.HashSet Envelope.Cell := ∅
  support : Std.HashMap Envelope.Cell Nat := ∅
  danger : Std.HashSet Envelope.Cell := ∅
  hard : Float := 0

private def Marks.hold (m : Marks) (k : Envelope.Cell) (way : Nat) : Marks := {m with support := m.support.insert k (max (m.support.getD k 0) way)}
private def Marks.hurt (m : Marks) (k : Envelope.Cell) : Marks := {m with danger := m.danger.insert k}

namespace Site
variable (x : @& Site)

/-- Mark one cell with the solids that never move. A cell deep in such a solid is not free. -/
private def rest (k : Envelope.Cell) (m : Marks) : Marks := Id.run do
  let p := x.r.middle k
  if p.z + x.r.cell/2 < x.g.floor then return m
  let near := x.still.filter fun c => (p - c.now.at_).length ≤ c.reach + x.body.height + 1
  if near.any fun c => x.levels.any fun h => (c.solid.shape.gap (c.now.toLocal (p + ⟨0,0,h⟩))).1 + x.half < x.body.radius - 0.15 then return m
  let mut m := {m with free := m.free.insert k}
  for c in near do
    let blow := x.knock c.solid #[]
    if 0 < blow && x.touches c.solid c.now p then m := {m with hard := max m.hard blow}.hurt k
  let best := near.foldl (fun m c => max m (x.lift c.solid c.now c.now p)) 0
  let best := max best (x.swim p)
  return if 0 < best then m.hold k (natural (best*x.tick)) else m

/-- A player who jumps on or beside a moving solid can touch its edge in the same tick. The edge then adds up to this upward speed. -/
private def nudge : Float := 0.75

/-- Mark the cells next to all places of a solid that moves. It never blocks a cell. -/
private def move (s : Solid) (v : Visits) (m : Marks) : Marks := Id.run do
  if !(s.kind.stands || s.kind == .vine) then return m
  let blow := x.knock s v
  let mut m := if 0 < blow then {m with hard := max m.hard blow} else m
  let far := x.span s + soon + 0.2
  let before := m.support
  for (now,next) in v do
    for k in x.around now.at_ ⟨far,far,far⟩ do
      if m.free.contains k then
        let p := x.r.middle k
        if let some up := before[k]? then
          if x.touches s now p || x.touches s now (p + ⟨0,0,x.body.jump*x.tick⟩) then m := m.hold k (up + natural (nudge*x.tick))
        if 0 < blow && x.touches s now p then m := m.hurt k
        let up := x.lift s now next p
        if 0 < up then m := m.hold k (natural ((up+nudge)*x.tick))
  return m

/-- Mark the cells next to the pen of a solid with weight, because the solid can be at any place of it. -/
private def roam (s : Solid) (m : Marks) : Marks := Id.run do
  let some pen := s.pen | return m
  let blow := x.knock s #[]
  let mut m := if 0 < blow then {m with hard := max m.hard blow} else m
  let far : Vec := pen.size.scale 0.5 + (Vec.mk 1 1 1).scale (x.span s + soon + 0.2)
  let up := natural ((max (x.clip x.body.jump) (if 0 < s.launch then x.toss s else 0) + x.whirl s)*x.tick)
  let near (p : Vec) (h : Float) : Bool := (Shape.gap (.box pen.size) (p + ⟨0,0,h⟩ - pen.at_)).1 ≤ s.shape.reach + x.half + x.body.radius + x.r.cell/4 + soon
  for k in x.around pen.at_ far do
    if m.free.contains k && x.levels.any (near (x.r.middle k)) then
      if 0 < blow then m := m.hurt k
      m := m.hold k up
  return m

/-- Mark the target of a warp. It stops the player there. -/
private def warp (s : Solid) (m : Marks) : Marks := match s.kind with
  | .warp to =>
    let k := x.r.key to
    let m := m.hold k (natural (x.g.gravity*x.tick*x.tick))
    {m with free := m.free.insert k}
  | _ => m

private def marks : Marks :=
  let m := x.r.cells.foldl (fun m k => x.rest k m) {}
  let m := x.moving.foldl (fun m (s,v) => x.move s v m) m
  let m := x.loose.foldl (fun m s => x.roam s m) m
  x.g.solids.foldl (fun m s => x.warp s m) m

/-- The greatest launch to the side. An upright box throws only from its top and straight up. -/
private def aside : Float := x.g.solids.foldl (fun m s => if !s.straight && s.kind.stands && 0 < s.launch then max m (s.launch + s.belt.length + x.speed) else m) 0

/-- The greatest speed of a sudden push to the side. A solid with a slope can squeeze the player with its whole speed. The player soon slows down again. -/
private def shove : Float := x.moving.foldl (init := x.aside) fun m (s,v) =>
  if s.stomps then max m (x.whirl s + v.pace x.tick)
  else if s.kind.stands && !s.upright then max m (v.fastest x.tick) else m

/-- The greatest way of a player whom a falling solid pushes aside at once. -/
private def crush : Float := x.loose.foldl (fun m s => max m (s.shape.reach + x.body.radius + 0.1)) 0

/-- The limits of all movements between the marked cells. -/
private def envelope (m : Marks) : Envelope :=
  let r := x.r
  let dt := x.tick
  let gravity := x.g.gravity
  let (shove,crush) := (x.shove,x.crush)
  let top := m.support.fold (fun m _ v => max m v) 0
  let pull := (whole (gravity*dt*dt)).toNat - 2
  -- After a hit the player is safe for this number of ticks.
  let rest := max 1 ((x.body.down/dt).floor.toUInt64.toNat - 1)
  let blow := natural (m.hard*dt)
  let {free,support,danger,..} := m
  { cell := natural r.cell, run := natural (x.run*dt), side := if r.side then 0 else natural (x.run*dt)
    rise := max top (natural ((x.clip x.body.jump + 1)*dt)) + blow + natural (x.speed*dt)
    fall := natural (((2*gravity*(max 1 (r.high.z-x.g.floor)) + 100).sqrt + x.speed)*dt)
    slip := natural (0.15 + gravity*r.drop/(4*x.ease) + shove*shove/(2*x.ease) + crush), jolt := natural (0.12 + crush + ((2*gravity*r.drop).sqrt/2 + shove)*dt), gravity := pull
    free := free.contains, support := support.get?
    danger := danger.contains, blow, fade := pull - (blow+rest-1)/rest }

end Site

/-- Compute limits that contain each run, also after hits. A solid that moves, breaks or opens never blocks the player,
but the player can jump from each place that it visits. A solid that players carry helps nobody. The computation
rejects levels with a bad shape, a bad drive or a bad body in `issues`. It rejects items that give flight. It also rejects other solids with weight unless they have `cap` and `pen`, because a player
can push them to any speed and to any place. It measures the solids at sample points and adds a margin, so compare it with runs of the engine by
`Trail.strays`. -/
def Trail.limits (c : Trail) (r : Region) : Except Unbounded Envelope := do
  c.check r
  let x := Site.of c r
  let e := x.envelope x.marks
  let passed (x : Nat) := 2*x/e.cell + 3
  if 100000 < passed (e.run+e.jolt) * passed e.wide * passed (e.fall+e.rise) then throw .speed
  return e

/-- Keep some doors shut for the whole run. Then the limits treat them as walls. -/
def shut (g : Blockout) (names : List String) : Blockout :=
  {g with solids := g.solids.map fun s => if names.contains s.name then {s with needs := [],pressed := []} else s}
def Trail.shut (c : Trail) (names : List String) : Trail := {c with level := c.level.shut names}
def Trek.shut (t : Trek) (names : List String) : Trek := {t with level := t.level.shut names}

/-- The answer of `Trail.bars`. -/
inductive Barrier where
  /-- No movement within the limits reaches the finish. -/
  | proved
  /-- The limits allow a way. They ignore much, so this is not a run. -/
  | open_ (at_ : Vec)
  | unbounded (why : Unbounded)
  | cutoff
  deriving Repr, BEq

/-- Cells that a proof must keep empty: the finish with a margin of half a cell, and the edges of the region. -/
def Trail.escapes (c : Trail) (r : Region) (k : Envelope.Cell) : Bool :=
  let zone : Zone := {c.finish with size := c.finish.size + ⟨r.cell,r.cell,r.cell⟩}
  -- If the region ends above the height of a fall, its bottom is an edge too.
  let bottom := (r.key r.low).2.2
  let deep := whole c.level.floor < bottom*natural r.cell
  r.edge k || (deep && k.2.2 == bottom) || zone.holds (r.middle k)

/-- The start and the targets of all warps. A player who takes a warp starts again at its target. -/
def Trail.origins (c : Trail) (r : Region) : List Vec :=
  c.start :: c.level.solids.toList.filterMap fun s => match s.kind with
    | .warp to => if r.touches c.level.runner s then some to else none
    | _ => none

def Trail.closes (c : Trail) (r : Region) (e : Envelope) : Barrier :=
  if (e.support (r.key c.start)).isNone then .unbounded .start else
  -- The limits and the region must use the same cells.
  if e.cell ≠ natural r.cell then .cutoff else
  let origins := (c.origins r).map r.key
  let away := origins.find? fun k =>
    let (a,b) := (r.key r.low,r.key r.high)
    k.1 < a.1 || b.1 < k.1 || k.2.1 < a.2.1 || b.2.1 < k.2.1 || k.2.2 < a.2.2 || b.2.2 < k.2.2
  if let some k := away then .open_ (r.middle k) else
  match origins.findSome? fun k => match e.survey k (c.escapes r) with
    | .proved => none
    | .found k => some (.open_ (r.middle k))
    | .unsupported => some (.unbounded .start)
    | .cutoff => some .cutoff with
  | some out => out
  | none => .proved

/-- Prove that nobody reaches the finish of a trail, whatever the inputs are. The proof ignores marks and
items to take. It covers hits too. -/
def Trail.bars (c : Trail) (r : Region) : Barrier :=
  match c.limits r with
  | .error e => .unbounded e
  | .ok e => c.closes r e

/-- A run with a guard. `states` holds the movements within the limits that fit the run, and `origin` is the place
where they begin. `broken` is the first tick at which the guard sent the player back, with the place. -/
structure Guarded where
  world : World
  player : Player
  origin : Vec
  states : List Envelope.State
  ticks : Nat := 0
  broken : Option (Nat × Vec) := none

namespace Guarded
variable (c : Trail) (r : Region) (e : Envelope)

/-- The states of a player at rest. -/
def rest (p : Vec) : List Envelope.State := e.rest (r.key p) (whole p.x) (whole p.y) (whole p.z)
def home (w : World) (ticks : Nat) (broken : Option (Nat × Vec)) : Guarded :=
  {world := w,player := {at_ := c.start},origin := c.start,states := rest r e c.start,ticks,broken}

/-- One tick of the engine and of the guard. After a fall, and after a tick that breaks the limits, the player
returns to the start. In a side view the player keeps the second coordinate. -/
def tick (s : Guarded) (now : Beat × Input) : Guarded :=
  let (w,q) := c.level.step now.1 s.world s.player now.2
  let n := s.ticks+1
  match (c.origins r).find? fun to => !(rest r e to).isEmpty && (q.at_ - to).length < 1e-6 && 1 < (s.player.at_ - to).length with
  | some to => {s with world := w,player := {q with at_ := to},origin := to,states := rest r e to,ticks := n}
  | none =>
    if q.at_.z < c.level.floor then home c r e w n s.broken else
    let q := if r.side then {q with at_ := {q.at_ with y := s.player.at_.y},velocity := {q.velocity with y := 0}} else q
    match e.track s.states (s.player.hits < q.hits) (whole q.at_.x) (whole q.at_.y) (whole q.at_.z) with
    | [] => home c r e w n (s.broken.or (some (s.ticks,q.at_)))
    | t :: more => {s with world := w,player := q,states := t :: more,ticks := n}

/-- Play inputs with the guard. -/
def run (inputs : List Input) : Guarded :=
  ((c.level.beats inputs.length).toList.zip inputs).foldl (tick c r e) (home c r e c.level.begin_ 0 none)

/-- The states begin at an origin, keep the limits and stand where the player stands. -/
private def Good (s : Guarded) : Prop := s.origin ∈ c.origins r ∧ s.states ≠ [] ∧ ∀ t ∈ s.states, e.Motion (r.key s.origin) t ∧
  t.x = whole s.player.at_.x ∧ t.y = whole s.player.at_.y ∧ t.z = whole s.player.at_.z

private theorem home_good (h : rest r e c.start ≠ []) (w : World) (n : Nat) (b : Option (Nat × Vec)) : Good c r e (home c r e w n b) :=
  ⟨List.mem_cons_self,h,fun _ mem => e.rest_motion mem⟩

private theorem tick_good (h : rest r e c.start ≠ []) {s : Guarded} (now : Beat × Input) (good : Good c r e s) : Good c r e (tick c r e s now) := by
  unfold tick
  simp only
  split
  · rename_i to found
    have ok := List.find?_some found
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at ok
    exact ⟨List.mem_of_find?_eq_some found,ok.1.1,fun _ mem => e.rest_motion mem⟩
  · split
    · exact home_good c r e h ..
    · split
      · exact home_good c r e h ..
      · rename_i eq
        exact ⟨good.1,by simp,fun x mem => e.track_motion (fun s mem => (good.2.2 s mem).1) (eq ▸ mem)⟩

/-- After every list of inputs, the player stands in no cell of `escapes`. So no input leads to the finish. This statement
holds for the engine with the guard, for every physics of the solids and for every rounding of its numbers. -/
theorem never_escapes (proof : c.closes r e = .proved) (stand : (rest r e c.start).isEmpty = false) (inputs : List Input) :
    c.escapes r (r.key (run c r e inputs).player.at_) = false := by
  have stand : rest r e c.start ≠ [] := by simpa using stand
  have good : ∀ (l : List (Beat × Input)) (s : Guarded), Good c r e s → Good c r e (l.foldl (tick c r e) s) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons a l ih => exact fun s h => ih _ (tick_good c r e stand a h)
  obtain ⟨mem,some_,all⟩ := good ((c.level.beats inputs.length).toList.zip inputs) _ (home_good c r e stand c.level.begin_ 0 none)
  change (run c r e inputs).origin ∈ _ at mem
  change (run c r e inputs).states ≠ [] at some_
  change ∀ t ∈ (run c r e inputs).states, e.Motion (r.key (run c r e inputs).origin) t ∧ t.x = whole (run c r e inputs).player.at_.x ∧
    t.y = whole (run c r e inputs).player.at_.y ∧ t.z = whole (run c r e inputs).player.at_.z at all
  obtain ⟨t,here⟩ := List.exists_mem_of_ne_nil _ some_
  obtain ⟨motion,x,y,z⟩ := all t here
  unfold Trail.closes at proof
  split at proof
  · cases proof
  split at proof
  · cases proof
  · rename_i same
    simp only at proof
    split at proof
    · cases proof
    · split at proof
      · rename_i out found
        subst proof
        obtain ⟨k,_,h⟩ := List.exists_of_findSome?_eq_some found
        split at h <;> simp at h
      · rename_i none_
        have h := List.findSome?_eq_none_iff.mp none_ _ (List.mem_map_of_mem mem)
        split at h
        · rename_i ok
          have := e.survey_proved ok motion
          simp only [Decidable.not_not] at same
          simpa only [Envelope.State.at_,Region.key,x,y,z,same] using this
        all_goals cases h
end Guarded

/-- Play a script with the guard and find the first tick that breaks the limits. `none` means that the guard never acts, so
the run is the same as without it. -/
def Trail.strays (c : Trail) (r : Region) (e : Envelope) (script : List Hold) : Option (Nat × Vec) :=
  (Guarded.run c r e (script.flatMap fun h => List.replicate h.steps h.input)).broken

/-- Inputs of a player who presses the buttons at random. -/
def mash (seed count : Nat) (side : Bool := true) (hold : Nat := 10) : List Hold := Id.run do
  let mut s : UInt64 := .ofNat (seed+1)
  let mut out := #[]
  for _ in [0:count] do
    s := draw s
    let a := (s >>> 40).toNat
    let turn := if side then (if a % 4 = 0 then 180 else 0) else (a % 360).real
    let move := if a % 7 = 0 then {} else Frame.spin Vec.up turn ⟨1,0,0⟩
    out := out.push ⟨{move,jump := (a/7) % 2 = 0},hold⟩
  return out.toList

/-- Nobody gets past the obstacle: `bars` gives a proof, and `runs` random runs of the engine stay within the
limits of this proof. The best try of a search stays within them too. The edge of the region counts as a way past the obstacle, so a region that is too small gives `false`. -/
def Trail.barred (c : Trail) (r : Region) (runs : Nat := 100) : Bool :=
  (c.limits r).toOption.any fun e => c.closes r e == .proved && ((List.range runs).all fun k => (c.strays r e (mash k 60 r.side)).isNone) &&
    match c.run? {width := 16, decisions := 60, clean := false, angles := if r.side then [0,180] else [0,60,120,180,240,300]} with
    | .stuck script _ =>
      -- In a side view the player cannot turn aside.
      (c.strays r e (script.map fun h => if r.side then {h with input.move.y := 0} else h)).isNone
    -- The search ignores the region, but nobody may reach the finish.
    | .found _ => false

/-- Limits of the height on open land in millimeters. The highest top of a solid stands for all ground, without the
solids in `smooth`. Winds end one meter and the rest of their speed above their zones. The answer is `none` if a solid
moves, throws the player or gives flight. -/
def Trek.ascent (t : Trek) : Option Ascent :=
  let mm (x : Float) : Int := (x*1000).ceil.toInt64.toInt
  let g := t.level
  let k := t.stamina
  let calm (s : Solid) : Bool := s.drive == .still && s.launch == 0 && s.belt == {} &&
    !(s.kind matches .ride .. || s.kind matches .portal _ || s.kind == .vine || (match s.kind with | .item _ f => 0 < f | _ => false))
  if !(g.solids.all calm && g.pools.isEmpty && 0 < k.climbCost && 0 < g.gravity) then none else
  let top := (Scene.fixed g).foldl (init := t.water.getD (-1e6)) fun m c =>
    if t.smooth.contains c.solid.name then m else max m (match c.solid.kind,c.solid.shape with
      | .warp to,_ => to.z
      | _,.hills _ h => h.foldl (fun m row => row.foldl (fun m z => if z.isFinite then max m (c.now.at_.z + z) else m) m) m
      | _,_ => c.now.at_.z + c.solid.shape.reach)
  let wind := t.winds.foldl (fun m w => max m (w.zone.at_.z + w.zone.size.z/2 + 1 + w.speed*w.speed/(2*g.gravity))) (-1e6)
  -- A slope can turn the speed along the ground into height.
  let fast := max g.runner.speed (max k.glide k.swim)
  some { ground := mm top, wind := mm wind, climb := (mm (k.full/k.climbCost*k.climb + 0.5)).toNat
         hop := (mm ((g.runner.jump*g.runner.jump + fast*fast)/(2*g.gravity) + 0.5)).toNat }

/-- The flat distance between a solid without turns and a point. -/
private def aside (s : Solid) (p : Vec) : Float :=
  let d := (p - s.at_).flat
  match s.shape with
  | .box size => (Vec.mk (max 0 (d.x.abs - size.x/2)) (max 0 (d.y.abs - size.y/2)) 0).length
  | .cylinder r _ => max 0 (d.length - r)
  | shape => max 0 (d.length - shape.reach)

/-- Nobody on foot gets onto the solid `name`. A player who comes from far away must touch lower ground first, because one
flight is too short. From the ground and the solids near this place one full climb ends below the top.
`none` means that the check does not apply: it needs still solids without turns, and a level without a glider. The target of a warp near this place counts as ground at its own height. -/
def Trek.steep? (t : Trek) (name : String) : Option Bool := do
  if t.glider then none
  let all ← t.ascent
  let solids := t.level.solids.toList.filter (·.kind.stands)
  if solids.any fun s => !s.turns.isEmpty then none
  let goal ← solids.find? (·.name == name)
  let half (s : Solid) := match s.shape with | .box v => v.z/2 | .cylinder _ h => h/2 | shape => shape.reach
  let top (s : Solid) := s.at_.z + half s
  let g := t.level.gravity
  let fast := max t.level.runner.speed t.stamina.swim
  let up := (t.level.runner.jump*t.level.runner.jump + fast*fast).sqrt
  let low := (t.water.map (· - 1)).getD t.level.floor
  -- The longest flight between two contacts, from the greatest height to the lowest ground.
  let high := (Float.ofInt (all.ceiling)/1000)
  let far := fast*(up + (up*up + 2*g*(high - low)).sqrt)/g + 2*t.level.runner.radius + 1
  let (lands,things) := solids.partition fun s => s.shape matches .hills ..
  let gap (a b : Solid) : Float := match a.shape,b.shape with
    | .box u,.box v =>
      let x := max 0 ((a.at_.x-b.at_.x).abs - (u.x+v.x)/2)
      let y := max 0 ((a.at_.y-b.at_.y).abs - (u.y+v.y)/2)
      (Vec.mk x y 0).length
    | .box _,_ => max 0 (aside a b.at_ - b.shape.reach)
    | .cylinder r _,_ => max 0 (aside b a.at_ - r)
    | _,_ => max 0 (aside b a.at_ - a.shape.reach)
  -- All solids that a chain of flights connects with the goal.
  let near := things.foldl (init := [goal]) fun near _ =>
    near ++ things.filter fun s => !near.any (·.name == s.name) && near.any (gap · s < far)
  let ground := lands.foldl (init := t.water.getD (-1e6)) fun m l => match l.shape with
    | .hills cell h => (List.range h.size).foldl (init := m) fun m i =>
        let row := h.getD i #[]
        (List.range row.size).foldl (init := m) fun m j =>
          let z := row.getD j (0/0)
          let p := l.at_ + ⟨j.real*cell,i.real*cell,0⟩
          if !(z.isFinite && near.any (aside · p < far + 2*cell)) then m else
          -- A slope that nobody can stand on does not stop a flight.
          let walks (o : Option Float) := o.all fun y => !y.isFinite || (y-z).abs/cell*1.42 < (radians t.level.runner.slope).tan
          if walks (row[j+1]?) && walks (((h[i+1]?).bind (·[j]?))) then max m (l.at_.z + z) else 1e6
    | _ => m
  -- A warp puts the player at its target from anywhere.
  let ground := t.level.solids.foldl (init := ground) fun m s => match s.kind with
    | .warp to => if near.any (aside · to < far) then max m to.z else m
    | _ => m
  let base := near.foldl (fun m s => if s.name == name then m else max m (top s)) ground
  let mm (x : Float) : Int := (x*1000).ceil.toInt64.toInt
  return {all with ground := mm base,wind := mm base}.ceiling < mm (top goal)

/-- Play random acts from a place and test that the height and the rest of the climb stay below the ceiling. -/
def Trek.obeys (t : Trek) (a : Ascent) (start : Vec) (seed : Nat) (time : Float := 30) : Bool := Id.run do
  let k := t.stamina
  let mut s := t.begin_ start
  let mut n : UInt64 := .ofNat (seed+1)
  let mut act : Trek.Act := {}
  for b in t.level.beats (parts (time/t.level.tick).round) do
    if s.world.steps % 8 = 0 then
      n := draw n
      let x := (n >>> 40).toNat
      let hold := s.player.wall.isSome && x % 8 < 6
      let move := if hold then act.input.move else Frame.spin Vec.up (x % 360).real ⟨1,0,0⟩
      act := {input := {move, jump := x % 5 = 0},glide := x % 3 = 0}
    s := t.step b s act
    if a.ceiling < ((s.player.at_.z + s.stamina/k.climbCost*k.climb)*1000).floor.toInt64.toInt then return false
  return true

/-- The smooth solid `name` ends above every height that a player can reach and starts below the
ground, so nobody gets over it or under it. A wall that opens, breaks or lets players through is not sealed. For a door that is closed now, ask
about `t.shut [name]`. The answer holds until the door opens. `sides` directions from the middle test that the wall has no gap. -/
def Trek.sealed (t : Trek) (name : String) (sides : Nat := 72) : Bool :=
  match (Scene.fixed t.level).find? (·.solid.name == name) with
  | none => false
  | some c =>
    let half := match c.solid.shape with | .box s => s.z/2 | .cylinder _ h => h/2 | _ => 0
    let top := c.now.at_.z + half
    let ground := fun (p : Vec) => (Scene.fixed t.level).foldl (init := (1e9 : Float)) fun m c => match c.solid.shape with
      | .hills cell h => match Shape.height? cell h (p.x-c.now.at_.x) (p.y-c.now.at_.y) with
        | some (z,_,_) => min m (c.now.at_.z + z)
        | none => m
      | _ => m
    t.smooth.contains name && c.solid.shut && c.solid.turns.isEmpty &&
      t.ascent.any (·.ceiling < (top*1000).floor.toInt64.toInt) &&
      (List.range sides).all fun k =>
        let e := Frame.spin Vec.up (360*k.real/sides.real) ⟨1,0,0⟩
        let edge := match c.solid.shape with
          | .cylinder r _ => r
          | .box s => min (if e.x.abs < 1e-9 then 1e9 else s.x/2/e.x.abs) (if e.y.abs < 1e-9 then 1e9 else s.y/2/e.y.abs)
          | _ => 0
        c.now.at_.z - half < ground (c.now.at_ + e.scale edge) - 0.5

end Gamelib.Blockout
