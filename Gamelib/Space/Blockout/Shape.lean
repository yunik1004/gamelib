/-! Place solid shapes with real sizes and any angle. Lengths are meters and angles are degrees.
The third axis points up. Values are floating-point numbers, as in a game engine. -/

namespace Gamelib.Blockout

structure Vec where
  x : Float := 0
  y : Float := 0
  z : Float := 0
  deriving Repr, BEq, Inhabited

namespace Vec
instance : Add Vec := ⟨fun a b => ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩⟩
instance : Sub Vec := ⟨fun a b => ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩⟩
instance : Neg Vec := ⟨fun a => ⟨-a.x,-a.y,-a.z⟩⟩
def scale (a : Vec) (k : Float) : Vec := ⟨a.x*k,a.y*k,a.z*k⟩
def dot (a b : Vec) : Float := a.x*b.x + a.y*b.y + a.z*b.z
def cross (a b : Vec) : Vec := ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩
def length (a : Vec) : Float := (a.dot a).sqrt
/-- The direction of a vector. A zero vector gives the up direction. -/
def unit (a : Vec) : Vec := let n := a.length; if n < 1e-9 then ⟨0,0,1⟩ else a.scale (1/n)
/-- The horizontal part. -/
def flat (a : Vec) : Vec := {a with z := 0}
def up : Vec := ⟨0,0,1⟩
end Vec

def radians (degrees : Float) : Float := degrees * 3.141592653589793 / 180

/-- The position of a shape and the directions of its three axes. -/
structure Frame where
  at_ : Vec := {}
  ex : Vec := ⟨1,0,0⟩
  ey : Vec := ⟨0,1,0⟩
  ez : Vec := ⟨0,0,1⟩
  deriving Repr, BEq, Inhabited

namespace Frame
def toLocal (f : Frame) (p : Vec) : Vec := let d := p - f.at_; ⟨d.dot f.ex,d.dot f.ey,d.dot f.ez⟩
def dir (f : Frame) (v : Vec) : Vec := f.ex.scale v.x + f.ey.scale v.y + f.ez.scale v.z
def toWorld (f : Frame) (v : Vec) : Vec := f.at_ + f.dir v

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
is negative inside. For `hills` the distance is exact only on a plane. -/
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
      if p.z < z-2 then (1e9,Vec.up) else ((p.z - z)*n.z,n)

/-- Ground with `columns` by `rows` cells whose heights come from a formula. -/
def ground (cell : Float) (columns rows : Nat) (height : Float → Float → Float) : Shape :=
  .hills cell ((List.range (rows+1)).map fun j =>
    ((List.range (columns+1)).map fun i => height (i.toFloat*cell) (j.toFloat*cell)).toArray).toArray

/-- The radius of a ball around the origin that contains the shape. -/
def reach : Shape → Float
  | .box s => s.length/2
  | .cylinder r h => (r*r + h*h/4).sqrt
  | .capsule r h => max r (h/2)
  | .ball r => r
  | .hills cell h =>
    let top := h.foldl (fun m row => row.foldl (fun m z => if z.isFinite then max m z.abs else m) m) 0
    (Vec.mk (cell * h.size.toFloat) (cell * ((h[0]?.map Array.size).getD 0).toFloat) top).length

/-- Balls that stand for the shape when it touches other shapes. Balls in a row keep a rolling
log smooth. A box uses its eight corners. -/
def probes : Shape → List (Vec × Float)
  | .box s => [-1,1].flatMap fun a => [-1,1].flatMap fun b => [-1,1].map fun c =>
      (⟨a*s.x/2,b*s.y/2,c*s.z/2⟩,0)
  | .cylinder r h | .capsule r h =>
    let k := max 0 (h/2 - r)
    let n := (2*k/r).ceil.toUInt64.toNat
    if n = 0 then [({},r)] else (List.range (n+1)).map fun i => (⟨0,0,-k + 2*k*i.toFloat/n.toFloat⟩,r)
  | .ball r => [({},r)]
  | .hills .. => []

/-- Resistance to a turn around each axis of the shape, for a mass of one kilogram. -/
def inertia : Shape → Vec
  | .box s => ⟨(s.y*s.y+s.z*s.z)/12,(s.x*s.x+s.z*s.z)/12,(s.x*s.x+s.y*s.y)/12⟩
  | .cylinder r h | .capsule r h => let k := (3*r*r+h*h)/12; ⟨k,k,r*r/2⟩
  | .ball r => let k := 2*r*r/5; ⟨k,k,k⟩
  | .hills .. => ⟨1,1,1⟩

end Shape
end Gamelib.Blockout
