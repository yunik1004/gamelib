import Gamelib.Core.Decimal
import Gamelib.Space.Blockout.Solid

/-! How solids meet: the places of all solids during one step, their contacts with balls and with each other, the openings of portals and
the answer of a body to an impulse. -/

namespace Gamelib.Blockout

variable (g : Blockout)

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

/-- The velocity of a point of the world that turns and moves with the body. -/
def Body.speedAt (b : Body) (p : Vec) : Vec := b.velocity + b.spin.cross (p - b.frame.at_)

/-- The velocity of the surface at a point of the world. `bodies` are the solids that react to forces. -/
def Scene.surface (g : Blockout) (bodies : Array (Option Body)) (c : Scene) (p : Vec) : Vec :=
  c.solid.belt + if !c.moves then {} else match (bodies[c.index]?).join with
  | some b => b.speedAt p
  | none => (c.next.toWorld (c.now.toLocal p) - p).scale (1/g.tick)

/-- The directions of an opening: out of it, along it and up along it. An opening in a floor uses its first axis for the last one. -/
private def opening (f : Frame) : Vec × Vec × Vec :=
  let up := Vec.up - f.ez.scale f.ez.z
  let u := if up.length < 0.01 then f.ex else up.unit
  (f.ez,u.cross f.ez,u)

/-- Turn a direction that goes into the opening `a` so that it leaves the opening `b`. -/
def Frame.through (a b : Frame) (v : Vec) : Vec :=
  let (n,s,u) := opening a
  let (n',s',u') := opening b
  u'.scale (v.dot u) - s'.scale (v.dot s) - n'.scale (v.dot n)

/-- The portals that lead somewhere now, with their exits. -/
def portals (scene : Array Scene) (w : World) : Array (Scene × Scene) := scene.filterMap fun c => match c.solid.kind with
  | .portal to => if w.absent c.index then none else
    (scene.find? fun o => o.solid.name == to && (o.solid.kind matches .portal _) && !w.absent o.index).map (c,·)
  | _ => none

/-- The center of a body enters the opening of a portal within `move`. `wide` is the way from the center to the edge of the body. -/
def Scene.enters (c : Scene) (center move : Vec) (wide : Vec → Float) : Bool := match c.solid.shape with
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
def Scene.leaves (o : Scene) (wide : Vec → Float) : Vec :=
  let half := match o.solid.shape with | .box size => size.z/2 | _ => 0
  o.next.at_ + o.next.ez.scale (half + wide o.next.ez + 0.02)

/-- A fast test without new objects: a ball at `x`, `y` and `z` certainly does not touch the solid. The answer `false` says nothing, so `touch` gives the same result with or without this test.
A ball touches a box or a cylinder only if its middle is at most `r` outside of each pair of sides. The margin covers the rounding of both computations. -/
def Scene.misses (c : @& Scene) (f : @& Frame) (x y z r : Float) : Bool :=
  let dx := x - f.at_.x
  let dy := y - f.at_.y
  let dz := z - f.at_.z
  let far := c.reach + r
  far*far < dx*dx + dy*dy + dz*dz || match c.solid.shape with
  | .box s =>
    let m := r + 1e-6
    s.x/2 + m < (dx*f.ex.x + dy*f.ex.y + dz*f.ex.z).abs || s.y/2 + m < (dx*f.ey.x + dy*f.ey.y + dz*f.ey.z).abs || s.z/2 + m < (dx*f.ez.x + dy*f.ez.y + dz*f.ez.z).abs
  | .cylinder _ h => h/2 + (r + 1e-6) < (dx*f.ez.x + dy*f.ez.y + dz*f.ez.z).abs
  | _ => false

/-- Contact of a ball with a solid. The normal points to the ball and the depth is positive. -/
def Scene.touch (c : Scene) (f : Frame) (p : Vec) (r : Float) : Option (Float × Vec) :=
  if c.misses f p.x p.y p.z r then none else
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
          let a := i.real*0.7853981633974483; (⟨k*a.cos,k*a.sin,z⟩,0)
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
def Scene.guided (o : Scene) : Bool := o.solid.drive matches .spin .. | .swing .. | .path ..

/-- The first contacts with a guided solid that meets the body during one step. The solid moves in parts. The depth
corrects the way of the body, because its new speed acts for the whole step. -/
def Scene.sweep (g : Blockout) (t : Float) (c : Scene) (f : Frame) (o : Scene) (move : Vec) : Array (Vec × Vec × Float) :=
  let way := o.next.toWorld (o.now.toLocal f.at_) - f.at_
  if way.length ≤ 0.02 || c.reach + o.reach + way.length < (o.next.at_ - f.at_).length then #[] else
  let parts := min 64 (way.length/min 0.25 (o.solid.shape.thin/2)).ceil.toUInt64.toNat
  ((List.range' 1 parts).findSome? fun k =>
    let k := k.real/parts.real
    let l := (c.meet f o (o.solid.pose (t + g.tick*k)) move).filter fun (_,n,depth) => 0 < depth && 0 < way.dot n && move.dot n < 0
    if l.isEmpty then none else some (l.map fun (p,n,depth) => (p,n,depth - k*way.dot n))).getD #[]

/-- Of two free bodies the lower rank looks for the contacts, so the order of the solids does not matter. Balls find the
contacts with a box, and a box finds those with a flat cylinder. -/
def Shape.rank : Shape → Nat
  | .box _ => 1
  | .cylinder r h => if 2*r ≤ h then 0 else 2
  | _ => 0

/-- Drop the contacts of a ball with the hidden edge of a next tile. Such an edge is not above the surface of another
contact of the same ball. The shallowest contact goes first, so one contact always stays. A box has its own rule in
`boxContact`. -/
def Shape.level (s : Shape) (l : Array (α × Vec × Vec × Float)) : Array (α × Vec × Vec × Float) :=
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
def Solid.tame (s : Solid) (b : Body) : Body := match s.cap with
  | none => b
  | some cap =>
    let v := b.velocity.length
    let w := b.spin.length * s.shape.reach
    {b with velocity := if cap < v then b.velocity.scale (cap/v) else b.velocity
            spin := if cap < w then b.spin.scale (cap/w) else b.spin}

/-- The resistance of a hinge with the mass `m` to a turn around the unit axis `a`. -/
def Solid.resistance (s : Solid) (m : Float) (a : Vec) : Float :=
  let i := s.shape.inertia
  let k := s.start.toLocal (s.at_ + a)
  m*(i.x*k.x*k.x + i.y*k.y*k.y + i.z*k.z*k.z)

/-- Apply the impulse `j` at a point of the world. -/
def Solid.push (s : Solid) (b : Body) (p j : Vec) : Body := match s.drive with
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
    {b with spin := b.spin + a.scale (((p - b.frame.at_).cross j).dot a/s.resistance m a)}
  | _ => b

/-- How much one unit of impulse along `n` changes the speed of the point along `n`. -/
def Solid.ease (s : Solid) (b : Body) (p n : Vec) : Float := ((s.push b p n).speedAt p - b.speedAt p).dot n

end Gamelib.Blockout
