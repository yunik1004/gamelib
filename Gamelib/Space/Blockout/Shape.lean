import Gamelib.Core.Decimal
import Gamelib.Core.Angle

/-! Place solid shapes with real sizes and any angle. Lengths are meters and angles are degrees.
The third axis points up. Values are floating-point numbers, as in a game engine. -/

namespace Gamelib.Blockout

open Angle (radians)

structure Vec where
  x : Float := 0
  y : Float := 0
  z : Float := 0
  deriving Repr, BEq, Inhabited

namespace Vec
instance : Add Vec := ⟨fun a b => ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩⟩
instance : Sub Vec := ⟨fun a b => ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩⟩
instance : Neg Vec := ⟨fun a => ⟨-a.x,-a.y,-a.z⟩⟩
@[inline] def scale (a : Vec) (k : Float) : Vec := ⟨a.x*k,a.y*k,a.z*k⟩
@[inline] def dot (a b : Vec) : Float := a.x*b.x + a.y*b.y + a.z*b.z
@[inline] def cross (a b : Vec) : Vec := ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩
@[inline] def length (a : Vec) : Float := (a.dot a).sqrt
/-- The direction of a vector. A zero vector gives the up direction. -/
@[inline] def unit (a : Vec) : Vec := let n := a.length; if n < 1e-9 then ⟨0,0,1⟩ else a.scale (1/n)
/-- The horizontal part. -/
@[inline] def flat (a : Vec) : Vec := {a with z := 0}
def up : Vec := ⟨0,0,1⟩
/-- The direction on the ground for a heading: 0 is the first axis and 90 is the second one. -/
def heading (degrees : Float) : Vec := let a := radians degrees; ⟨a.cos,a.sin,0⟩
/-- Twelve directions on the ground, 30 degrees apart. -/
def compass : Array Vec := (Array.range 12).map fun i => heading (30*i.real)
/-- Turn a direction on the ground to the left. The result has no height. -/
def veer (d : Vec) (degrees : Float) : Vec :=
  let a := radians degrees
  ⟨d.x*a.cos - d.y*a.sin,d.x*a.sin + d.y*a.cos,0⟩
/-- The direction of `a` lies within `half` degrees around the unit direction `dir`. -/
def within (a dir : Vec) (half : Float) : Bool := (radians half).cos ≤ a.unit.dot dir
/-- The direction of a vector, or `other` if the vector is shorter than `least` meters. -/
@[inline] def unitOr (a other : Vec) (least : Float := 0.01) : Vec := if a.length < least then other else a.unit
/-- A unit direction at a right angle to a unit direction. -/
def across (a : Vec) : Vec := (a.cross (if a.z.abs < 0.9 then up else ⟨1,0,0⟩)).unit
/-- An attack in the unit direction `dir` hits a body of radius `radius` that stands `a` away. The attack reaches `reach` meters far and covers
`degrees` on the ground. A body that touches the attacker is always hit. -/
def struck (a dir : Vec) (reach degrees radius : Float) : Bool :=
  let far := a.flat.length
  far ≤ reach + radius && (far ≤ radius || a.flat.within dir (degrees/2))
end Vec

/-- The whole number of parts that covers `x`, at most `most`. A division by zero gives an endless number, and this
limit keeps a loop over the parts finite. A number below zero or without a value gives zero. -/
def parts (x : Float) (most : Nat := 1000000) : Nat := min most x.ceil.toUInt64.toNat

/-- The position of a shape and the directions of its three axes. -/
structure Frame where
  at_ : Vec := {}
  ex : Vec := ⟨1,0,0⟩
  ey : Vec := ⟨0,1,0⟩
  ez : Vec := ⟨0,0,1⟩
  deriving Repr, BEq, Inhabited

namespace Frame
/-- A direction of the world in the axes of the frame. -/
@[inline] def dirLocal (f : Frame) (v : Vec) : Vec := ⟨v.dot f.ex,v.dot f.ey,v.dot f.ez⟩
@[inline] def toLocal (f : Frame) (p : Vec) : Vec := f.dirLocal (p - f.at_)
@[inline] def dir (f : Frame) (v : Vec) : Vec := f.ex.scale v.x + f.ey.scale v.y + f.ez.scale v.z
@[inline] def toWorld (f : Frame) (v : Vec) : Vec := f.at_ + f.dir v

/-- Rotate a vector around a unit axis. The right-hand rule gives the direction. -/
def spin (axis : Vec) (angle : Float) (v : Vec) : Vec :=
  let c := (radians angle).cos
  v.scale c + (axis.cross v).scale (radians angle).sin + axis.scale (axis.dot v * (1-c))

/-- Turn the frame around an axis through a point of the world. -/
def turn (f : Frame) (pivot axis : Vec) (angle : Float) : Frame :=
  let a := axis.unit
  let r := spin a angle
  ⟨pivot + r (f.at_ - pivot),r f.ex,r f.ey,r f.ez⟩

/-- Remove the drift that many small turns add. -/
def tidy (f : Frame) : Frame :=
  let ez := f.ez.unit
  let ex := (f.ex - ez.scale (f.ex.dot ez)).unit
  ⟨f.at_,ex,ez.cross ex,ez⟩
end Frame

/-- Shapes around their own center. A cylinder or a capsule stands along the third axis.
`hills` gives heights at the corners of square cells. The first corner is at the origin of the
shape, each row runs along the first axis and the ground between corners is smooth. The ground is
two meters thick, so a tunnel can run under it. A corner that is not a finite number makes a hole. -/
inductive Shape where
  | box (size : Vec)
  | cylinder (radius height : Float)
  | capsule (radius height : Float)
  | ball (radius : Float)
  | hills (cell : Float) (heights : Array (Array Float))
  deriving Repr, BEq, Inhabited

namespace Shape

private def clamp (lo hi x : Float) : Float := if x < lo then lo else if hi < x then hi else x
private def sign (x : Float) : Float := if x < 0 then -1 else 1

/-- The height of the ground and its slopes at a point. -/
def height? (cell : Float) (h : Array (Array Float)) (x y : Float) : Option (Float × Float × Float) := do
  if x < 0 || y < 0 then none else
  let i := (x/cell).floor
  let j := (y/cell).floor
  let u := x/cell - i
  let v := y/cell - j
  let read (j i : Nat) := h[j]?.bind (·[i]?)
  let i := i.toUInt64.toNat
  let j := j.toUInt64.toNat
  let a ← read j i
  let b ← read j (i+1)
  let c ← read (j+1) i
  let d ← read (j+1) (i+1)
  if !(a+b+c+d).isFinite then none else
  return (a*(1-u)*(1-v) + b*u*(1-v) + c*(1-u)*v + d*u*v,
    ((b-a)*(1-v) + (d-c)*v)/cell,((c-a)*(1-u) + (d-b)*u)/cell)

/-- The distance from a local point to the surface and the direction away from it. The distance
is negative inside. For `hills` the distance is exact only on a plane. Land has vertical sides at its border and at
holes, and its lower side has the slope of the upper one. -/
def gap : Shape → Vec → Float × Vec
  | .box s, p =>
    let hx := s.x/2; let hy := s.y/2; let hz := s.z/2
    let dx := p.x.abs - hx; let dy := p.y.abs - hy; let dz := p.z.abs - hz
    if dx ≤ 0 && dy ≤ 0 && dz ≤ 0 then
      if dx ≥ dy && dx ≥ dz then (dx,⟨sign p.x,0,0⟩)
      else if dy ≥ dz then (dy,⟨0,sign p.y,0⟩) else (dz,⟨0,0,sign p.z⟩)
    else
      let d := p - ⟨clamp (-hx) hx p.x,clamp (-hy) hy p.y,clamp (-hz) hz p.z⟩
      (d.length,d.unit)
  | .cylinder r h, p =>
    let q := p.flat
    let n := q.length
    let side := n - r
    let cap := p.z.abs - h/2
    let out := if n < 1e-9 then ⟨1,0,0⟩ else q.scale (1/n)
    if side ≤ 0 && cap ≤ 0 then
      if side ≥ cap then (side,out) else (cap,⟨0,0,sign p.z⟩)
    else if side ≤ 0 then (cap,⟨0,0,sign p.z⟩)
    else if cap ≤ 0 then (side,out)
    else
      let d := out.scale side + ⟨0,0,cap*sign p.z⟩
      (d.length,d.unit)
  | .capsule r h, p =>
    let k := max 0 (h/2 - r)
    let d := p - ⟨0,0,clamp (-k) k p.z⟩
    (d.length - r,d.unit)
  | .ball r, p => (p.length - r,p.unit)
  | .hills cell h, p => match height? cell h p.x p.y with
    | none => (1e9,Vec.up)
    | some (z,sx,sy) =>
      let n := Vec.unit ⟨-sx,-sy,1⟩
      if p.z < z-2 then (1e9,Vec.up) else
      let depth := (z - p.z)*n.z
      if depth ≤ 0.05 then (-depth,n) else
        -- The way to the next side of the land or to its lower side can be shorter.
        let side (u : Vec) (x : Float) : Option (Float × Vec) :=
          let first := if u.x + u.y < 0 then x - (x/cell).floor*cell else ((x/cell).floor+1)*cell - x
          (List.range (parts (depth/cell) (max h.size ((h[0]?.map Array.size).getD 0)) + 1)).findSome? fun k =>
            let way := first + k.real*cell
            let q := p + u.scale (way + 1e-6*cell)
            if way < depth && (height? cell h q.x q.y).isNone then some (-way,u) else none
        [some (-(p.z-z+2)*n.z,-n),side ⟨1,0,0⟩ p.x,side ⟨-1,0,0⟩ p.x,side ⟨0,1,0⟩ p.y,side ⟨0,-1,0⟩ p.y].foldl
          (fun m s => match s with | some s => if m.1 < s.1 then s else m | none => m) (-depth,n)

/-- Ground with `columns` by `rows` cells whose heights come from a formula. -/
def ground (cell : Float) (columns rows : Nat) (height : Float → Float → Float) : Shape :=
  .hills cell ((List.range (rows+1)).map fun j =>
    ((List.range (columns+1)).map fun i => height (i.real*cell) (j.real*cell)).toArray).toArray

/-- The radius of a ball around the origin that contains the shape. -/
def reach : Shape → Float
  | .box s => s.length/2
  | .cylinder r h => (r*r + h*h/4).sqrt
  | .capsule r h => max r (h/2)
  | .ball r => r
  | .hills cell h =>
    let top := h.foldl (fun m row => row.foldl (fun m z => if z.isFinite then max m z.abs else m) m) 0
    (Vec.mk (cell * h.size.real) (cell * ((h[0]?.map Array.size).getD 0).real) top).length

/-- The least thickness. Land has ground at every depth. -/
def thin : Shape → Float
  | .box s => min s.x (min s.y s.z)
  | .cylinder r h => min (2*r) h
  | .capsule r _ | .ball r => 2*r
  | .hills .. => 1e9

/-- Balls that stand for the shape when it touches other shapes. Balls in a row keep a rolling
log smooth. A box uses its eight corners. -/
def probes : Shape → List (Vec × Float)
  | .box s => [-1,1].flatMap fun a => [-1,1].flatMap fun b => [-1,1].map fun c =>
      (⟨a*s.x/2,b*s.y/2,c*s.z/2⟩,0)
  | .cylinder r h | .capsule r h =>
    let k := max 0 (h/2 - r)
    let n := parts (2*k/r) 1000
    if n = 0 then [({},r)] else (List.range (n+1)).map fun i => (⟨0,0,-k + 2*k*i.real/n.real⟩,r)
  | .ball r => [({},r)]
  | .hills .. => []

/-- Points of land that can stick into a box: the corners of the cells below a ball at `p`. -/
def peaks (cell : Float) (h : Array (Array Float)) (p : Vec) (reach : Float) : List Vec :=
  let most := max h.size ((h[0]?.map Array.size).getD 0)
  let from_ (x : Float) := parts ((x-reach)/cell) most
  let to (x : Float) := parts (((x+reach)/cell).floor+1) most
  (List.range' (from_ p.y) (to p.y - from_ p.y)).flatMap fun j => (List.range' (from_ p.x) (to p.x - from_ p.x)).filterMap fun i =>
    match h[j]?.bind (·[i]?) with
    | some z => if z.isFinite then some ⟨i.real*cell,j.real*cell,z⟩ else none
    | none => none

/-- Resistance to a turn around each axis of the shape, for a mass of one kilogram. -/
def inertia : Shape → Vec
  | .box s => ⟨(s.y*s.y+s.z*s.z)/12,(s.x*s.x+s.z*s.z)/12,(s.x*s.x+s.y*s.y)/12⟩
  | .cylinder r h | .capsule r h => let k := (3*r*r+h*h)/12; ⟨k,k,r*r/2⟩
  | .ball r => let k := 2*r*r/5; ⟨k,k,k⟩
  | .hills .. => ⟨1,1,1⟩

end Shape

/-- Points on the edges of a box of this size, without its corners, with at most `step` between them. -/
def Vec.along (s : Vec) (step : Float) : List Vec :=
  let on (a : Float) (at_ : Float → Vec → Vec) (b c : Vec) : List Vec :=
    let n := min 16 (a/step).ceil.toUInt64.toNat
    [-1,1].flatMap fun u => [-1,1].flatMap fun v => (List.range' 1 (n-1)).map fun k => at_ (a*(k.real/n.real - 0.5)) (b.scale u + c.scale v)
  on s.x (fun t v => {v with x := t}) ⟨0,s.y/2,0⟩ ⟨0,0,s.z/2⟩ ++
  on s.y (fun t v => {v with y := t}) ⟨s.x/2,0,0⟩ ⟨0,0,s.z/2⟩ ++
  on s.z (fun t v => {v with z := t}) ⟨s.x/2,0,0⟩ ⟨0,s.y/2,0⟩

/-! ## Contact of two boxes -/

private def sides (size : Vec) (f : Frame) : Array (Vec × Float) := #[(f.ex,size.x/2),(f.ey,size.y/2),(f.ez,size.z/2)]
private def half (s : Array (Vec × Float)) (n : Vec) : Float := s.foldl (fun r (e,h) => r + h*(e.dot n).abs) 0

/-- Cut a polygon at the plane `p.dot n = most` and keep the part below. -/
private def cut (poly : Array Vec) (n : Vec) (most : Float) : Array Vec := Id.run do
  let mut out := #[]
  for i in [0:poly.size] do
    let p := poly.getD i {}
    let q := poly.getD ((i+1) % poly.size) {}
    let a := p.dot n - most
    let b := q.dot n - most
    if a ≤ 0 then out := out.push p
    if (a ≤ 0) != (b ≤ 0) then out := out.push (p + (q-p).scale (a/(a-b)))
  return out

/-- The contact of box `a` with box `b`: the direction from `b` to `a`, the least overlap and the contact points
with their depths. A gap of up to one centimeter gives a negative depth. The separating axis test covers faces and edges.
`move` is the velocity of `a` relative to `b`. Among faces with a small overlap an old contact wins, so the side of the
next tile does not stop a sliding box. -/
def boxContact (sizeA : Vec) (a : Frame) (sizeB : Vec) (b : Frame) (move : Vec := {}) : Option (Vec × Float × Array (Vec × Float)) := Id.run do
  let sa := sides sizeA a
  let sb := sides sizeB b
  let d := a.at_ - b.at_
  let over (n : Vec) : Float := half sa n + half sb n - (d.dot n).abs
  -- A face: the box that owns it, its axis and the overlap.
  let key (v : Float) (n : Vec) : Float :=
    -- The speed of the approach gives the age of a small overlap. Without an approach the contact is old.
    let speed := -(move.dot (if d.dot n < 0 then -n else n))
    if 0.02 ≤ v then v else if speed < 0.02 then -1000 - n.z.abs else -(max 0 v)/speed
  let mut face : Option (Bool × Nat × Vec × Float) := none
  for (own,s) in [(false,sb),(true,sa)] do
    for i in [0:3] do
      let n := (s.getD i default).1
      let v := over n
      if v ≤ -0.01 then return none
      if face.all fun (_,_,m,w) => key v n + 1e-6 < key w m then face := some (own,i,n,v)
  let mut edge : Option (Nat × Nat × Vec × Float) := none
  for i in [0:3] do
    for j in [0:3] do
      let c := (sa.getD i default).1.cross (sb.getD j default).1
      if 0.01 < c.length then
        let n := c.unit
        let v := over n
        if v ≤ -0.01 then return none
        if edge.all fun (_,_,_,w) => v < w then edge := some (i,j,n,v)
  let some (own,i,m,v) := face | return none
  if let some (i,j,m,w) := edge then
    if w + 0.01 < 0.95*v && 0.02 ≤ v then
      let n := if d.dot m < 0 then -m else m
      -- The two edges that meet, and the closest points on them.
      let corner (s : Array (Vec × Float)) (skip : Nat) (o n : Vec) := s.zipIdx.foldl (init := o) fun p ((e,h),k) =>
        if k == skip then p else p + e.scale (if e.dot n < 0 then -h else h)
      let p := corner sa i a.at_ (-n)
      let q := corner sb j b.at_ n
      let (u,w') := ((sa.getD i default).1,(sb.getD j default).1)
      let r := q - p
      let k := u.dot w'
      let t := (r.dot u - k*(r.dot w'))/(1-k*k)
      return some (n,w,#[(p + u.scale t + n.scale (w/2),w)])
  let n := if d.dot m < 0 then -m else m
  -- Clip the opposite face of the other box to the side planes of this face.
  let (near,at_,far,to,out) := if own then (sa,a.at_,sb,b.at_,-n) else (sb,b.at_,sa,a.at_,n)
  let most := (List.range 3).foldl (init := 0) fun k l =>
    if ((far.getD k default).1.dot out).abs < ((far.getD l default).1.dot out).abs then l else k
  let (e,h) := far.getD most default
  let c := to + e.scale (if 0 < e.dot out then -h else h)
  let (eu,hu) := far.getD ((most+1)%3) default
  let (ev,hv) := far.getD ((most+2)%3) default
  let quad := #[(1,1),(1,-1),(-1,-1),(-1,1)].map fun ((x,y) : Float × Float) => c + eu.scale (x*hu) + ev.scale (y*hv)
  let poly := (List.range 3).foldl (init := quad) fun poly k => if k == i then poly else
    let (e,h) := near.getD k default
    cut (cut poly e (at_.dot e + h)) (-e) (h - at_.dot e)
  let top := at_.dot out + (near.getD i default).2
  let points := poly.filterMap fun p => let depth := top - p.dot out; if -0.01 < depth then some (p + out.scale (depth/2),depth) else none
  return some (n,v,points)

end Gamelib.Blockout
