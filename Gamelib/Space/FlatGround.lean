/-! A flat ground with walls, seen from above: directions and lengths in whole numbers, lines of sight and walks along walls. `Horde` uses it, and a game with a step function of its own can use it too. `FlatGround.Ways` finds ways around the walls.

All numbers are whole. Choose a small unit of length, for example one hundredth of a pixel, because a speed of less than about fifty units in a tick has a coarse direction. A full turn has 3600 parts, the zero points along
the first axis, and a quarter turn points along the second one. -/

namespace Gamelib.FlatGround

/-! ## Geometry -/

/-- A place or a way, in units. -/
abbrev Point := Int × Int

/-- Ten thousand times the sine of each tenth of a degree up to a quarter turn, from the series with whole numbers. -/
private def quarter : Array Int := (Array.range 901).map fun (k : Nat) =>
  let one : Int := 10^15
  let x : Int := 3141592653589793*(k : Int)/1800
  let term := fun (t : Int) (n : Int) => -(t*x/one*x/one)/(n*(n+1))
  let (_,sum) := (List.range 9).foldl (init := (x,x)) fun (t,s) i => let t := term t (2*i+2); (t,s+t)
  (sum*10000+one/2)/one
private def sines : Array Int := (Array.range 3600).map fun (k : Nat) =>
  if k ≤ 900 then quarter[k]! else if k ≤ 1800 then quarter[1800-k]! else if k ≤ 2700 then -quarter[k-1800]! else -quarter[3600-k]!

/-- Ten thousand times the sine. -/
def sin (a : Int) : Int := sines[(a%3600).toNat]!
def cos (a : Int) : Int := sin (a+900)
/-- The angle whose tangent is `k/1024`, from zero to an eighth of a turn. -/
private def tangents : Array Int := Id.run do
  let mut out := #[]
  let mut a : Nat := 0
  for k in [0:1025] do
    for _ in [0:4] do
      if a < 450 && (2*k : Int)*(cos a+cos (a+1)) > 1024*2*(sin a+sin (a+1)) then a := a+1
    out := out.push (a : Int)
  return out

/-- The square of a length. -/
@[inline] def square (x y : Int) : Nat := x.natAbs*x.natAbs+y.natAbs*y.natAbs
/-- The root of a number below 2^52, rounded down. The root of a float is exact to the last bit on each machine. -/
@[inline] def root (n : Nat) : Nat := n.toUInt64.toFloat.sqrt.toUInt64.toNat
@[inline] def length (x y : Int) : Nat := root (square x y)
def Point.far (a b : Point) : Nat := length (a.1-b.1) (a.2-b.2)

/-- The angle of a way. Nothing has the angle zero. -/
def angle (x y : Int) : Int :=
  let a := x.natAbs
  let b := y.natAbs
  let first := if a = 0 && b = 0 then 0 else if b ≤ a then tangents[b*1024/a]! else 900-tangents[a*1024/b]!
  let half := if x < 0 then 1800-first else first
  if y < 0 then (3600-half)%3600 else half
/-- The way of this length in this direction. -/
def heading (a : Int) (long : Nat) : Point := ((cos a*long).tdiv 10000,(sin a*long).tdiv 10000)
/-- The way `x y` with a new length. Nothing stays nothing. -/
@[inline] def scaled (x y : Int) (long : Nat) : Point := let n := length x y; if n = 0 then (0,0) else ((x*long).tdiv n,(y*long).tdiv n)
/-- The short turn from one angle to another one, from -1800 to 1799. -/
def swing (from_ to : Int) : Int := (to-from_+1800)%3600-1800
/-- Turn by at most `most`. -/
def veer (from_ to : Int) (most : Nat) : Int := let d := swing from_ to; (from_+max (-(most : Int)) (min (most : Int) d))%3600

/-- A disk of radius `r` at the place `x y` from the start of a line touches the line `dx dy`. -/
@[inline] def touches (x y dx dy : Int) (r : Nat) : Bool :=
  let dot := x*dx+y*dy
  if dot ≤ 0 then square x y ≤ r*r else
  let d := square dx dy
  if (d : Int) ≤ dot then square (x-dx) (y-dy) ≤ r*r else
  let c := (x*dy-y*dx).natAbs
  c*c ≤ r*r*d

/-- `n` percent of a number. -/
@[inline] def part (n percent : Nat) : Nat := if percent = 100 then n else n*percent/100

/-! ## Walls -/

/-- A wall from its lower corner to its upper one. -/
structure Box where
  low : Point
  high : Point
  deriving Repr, DecidableEq, Inhabited
/-- The place in a wall that grows by `r` on each side. -/
@[inline] def Box.holds (b : Box) (x y : Int) (r : Nat) : Bool := b.low.1-r < x && x < b.high.1+r && b.low.2-r < y && y < b.high.2+r

end FlatGround

/-- The ground of a game. Without an arena it has no end. A wall is a box, so a slanted wall needs several of them. -/
structure FlatGround where
  arena : Option FlatGround.Box := none
  walls : Array FlatGround.Box := #[]
  deriving Repr, DecidableEq, Inhabited

namespace FlatGround
/-- The arena and the walls let a disk stand here. -/
def free (s : FlatGround) (x y : Int) (r : Nat) : Bool :=
  (match s.arena with | some b => b.low.1+r ≤ x && x ≤ b.high.1-r && b.low.2+r ≤ y && y ≤ b.high.2-r | none => true) && (s.walls.isEmpty || !s.walls.any (·.holds x y r))
/-- No wall crosses the line between two places. With `r`, a disk of this radius can also move along the line. -/
def sees (s : FlatGround) (a b : Point) (r : Nat := 0) : Bool := s.walls.isEmpty || !s.walls.any fun w =>
  let (dx,dy) := (b.1-a.1,b.2-a.2)
  let (mx,my) := (a.1+b.1-w.low.1-w.high.1,a.2+b.2-w.low.2-w.high.2)
  let (ex,ey) := (w.high.1-w.low.1+2*r,w.high.2-w.low.2+2*r)
  mx.natAbs < ex+dx.natAbs && my.natAbs < ey+dy.natAbs && ((dx*my-dy*mx).natAbs : Int) < ex*dy.natAbs+ey*dx.natAbs
def clamp (s : FlatGround) (x y : Int) (r : Nat) : Point := match s.arena with
  | some b => (max (b.low.1+r) (min (b.high.1-r) x),max (b.low.2+r) (min (b.high.2-r) y))
  | none => (x,y)
private def pace (s : FlatGround) (x y dx dy : Int) (r : Nat) : Point :=
  let (u,v) := s.clamp (x+dx) (y+dy) r
  if s.walls.isEmpty then (u,v) else match s.walls.find? (·.holds u v r) with
  | none => (u,v)
  | some b =>
    if u != x && s.free u y r && 2*dy.natAbs ≤ 5*dx.natAbs then (u,y) else if v != y && s.free x v r && 2*dx.natAbs ≤ 5*dy.natAbs then (x,v) else
    let n : Int := length dx dy
    let flat := b.low.1-r < x && x < b.high.1+r
    let (p,q) := if flat then (if 2*x ≤ b.low.1+b.high.1 then (x-n,y) else (x+n,y)) else if 2*y ≤ b.low.2+b.high.2 then (x,y-n) else (x,y+n)
    let (p,q) := s.clamp p q r
    if s.free p q r then (p,q) else (x,y)
/-- One step of a disk. A wall takes the part of the step that leads into it. If more than about 2.5 times as much of the step leads into the wall as along it, or if nothing is left, the body goes with the full step to the nearer end of the wall, also against its own direction. This suits computer players. For a person with a stick, take only the free part of the step. A step longer than the disk goes in parts near a wall, so no body jumps over one.
At a corner a disk counts as a square. -/
def walk (s : FlatGround) (x y dx dy : Int) (r : Nat) : Point :=
  if s.walls.isEmpty || square dx dy ≤ 4*r*r || s.sees (x,y) (x+dx,y+dy) r then s.pace x y dx dy r else
  let n := length dx dy/max 1 (2*r)+1
  n.fold (init := (x,y)) fun i _ (u,v) => s.pace u v (dx*(i+1)/n-dx*i/n) (dy*(i+1)/n-dy*i/n) r

/-! ## A grid of bodies -/

/-- Bodies by squares of the ground, as chains. 22 squares repeat in each direction, so a grid covers any ground, and a caller compares the real distance. -/
structure Grid where
  cell : Nat
  wide : Nat
  heads : Array Nat
  next : Array Nat
  deriving Inhabited

@[inline] private def slot (cell : Nat) (x : Int) : Nat := (x/(cell : Int)%22).toNat
/-- The grid of an array. `at_` and `radius` read one body. -/
@[specialize] def grid {A : Type} (l : @& Array A) (at_ : A → Point) (radius : A → Nat) : Grid := Id.run do
  let widest := l.foldl (fun n e => max n (radius e)) 1
  let cell := max 1 (2*widest)
  let mut heads := Array.replicate 484 0
  let mut next := Array.emptyWithCapacity l.size
  for h : i in [0:l.size] do
    let p := at_ l[i]
    let k := 22*slot cell p.1+slot cell p.2
    next := next.push (heads[k]!)
    heads := heads.set! k (i+1)
  return {cell, wide := widest, heads, next}

@[specialize] private def chain {B : Type} (next : @& Array Nat) (f : B → Nat → B) : Nat → Nat → B → B
  | 0,_,b => b
  | _,0,b => b
  | n+1,i+1,b => chain next f n (next[i]!) (f b i)
/-- Visit each body whose middle can be within `r` of a place, and some others. Each body comes once. -/
@[specialize] def Grid.visit {B : Type} (g : @& Grid) (x y : Int) (r : Nat) (b : B) (f : B → Nat → B) : B :=
  let c : Int := g.cell
  let x0 := (x-r)/c
  let y0 := (y-r)/c
  let w := min 22 (((x+r)/c-x0).toNat+1)
  let h := min 22 (((y+r)/c-y0).toNat+1)
  w.fold (init := b) fun i _ b => h.fold (init := b) fun j _ b =>
    let head := g.heads[22*((x0+i)%22).toNat+((y0+j)%22).toNat]!
    if head = 0 then b else chain g.next f g.next.size head b

/-- The way that the neighbors push the body `i` in one tick: half of each overlap. `get` gives the place and the radius of a body. A body that stands exactly on another one leaves in a direction by `seed`. The push is not longer
than the radius, so nobody jumps through a neighbor. The caller moves the body, for example with `FlatGround.walk`. -/
@[specialize] def Grid.push (g : @& Grid) (i : Nat) (at_ : Point) (radius seed : Nat) (get : Nat → Point × Nat) : Point :=
  let (px,py) := g.visit at_.1 at_.2 (radius+g.wide) ((0,0) : Int × Int) fun (px,py) j =>
    if j = i then (px,py) else
    let (q,other) := get j
    let (dx,dy) := (at_.1-q.1,at_.2-q.2)
    let r := radius+other
    let d := square dx dy
    if r*r ≤ d then (px,py) else
    if d = 0 then let v := heading (seed*997) (r/2); (px+v.1,py+v.2) else
    let n := root d
    let k : Int := (r-n)/2+1
    (px+(dx*k).tdiv n,py+(dy*k).tdiv n)
  if radius < length px py then scaled px py radius else (px,py)

end Gamelib.FlatGround
