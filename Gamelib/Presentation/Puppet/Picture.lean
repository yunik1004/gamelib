import Gamelib.Core.Foundation
import Gamelib.Core.Spawn

/-! The picture of a flat puppet as data: triangle meshes that lie over each other. Find holes, wrong layers and paint that is missing under a moving layer.

Both ways of rigging give a `Picture`: `Puppet.Model` moves points with parameters, and `Puppet.Skeleton` moves them with bones.
The first axis points to the right and the second one up. Lengths are pixels of the drawing. Triangles run against the clock.
The checks read shapes and not painted pixels. A layer counts as solid over its whole mesh, so draw the mesh close to the paint. -/

namespace Gamelib.Puppet

structure Pt where
  x : Float
  y : Float
  deriving Repr, BEq, Inhabited

namespace Pt
instance : Add Pt := ⟨fun a b => ⟨a.x+b.x,a.y+b.y⟩⟩
instance : Sub Pt := ⟨fun a b => ⟨a.x-b.x,a.y-b.y⟩⟩
instance : HMul Float Pt Pt := ⟨fun k a => ⟨k*a.x,k*a.y⟩⟩
def dot (a b : Pt) : Float := a.x*b.x + a.y*b.y
def cross (a b : Pt) : Float := a.x*b.y - a.y*b.x
def norm (a : Pt) : Float := (a.dot a).sqrt
def lerp (a b : Pt) (t : Float) : Pt := (1-t)*a + t*b
def finite (a : Pt) : Bool := (a.x+a.y).isFinite
end Pt

def radians (degrees : Float) : Float := degrees*3.141592653589793/180
def degrees (radians : Float) : Float := radians*180/3.141592653589793
/-- Turn a point around the origin, to the left for a positive angle in degrees. -/
def Pt.turn (a : Pt) (angle : Float) : Pt :=
  let (c,s) := ((radians angle).cos,(radians angle).sin)
  ⟨c*a.x-s*a.y,s*a.x+c*a.y⟩
/-- The same direction as an angle from -180 to 180 degrees. -/
def shortTurn (angle : Float) : Float := angle - 360*(angle/360).round

/-- A mesh. Each triangle names three points by their places. -/
structure Shape where
  points : Array Pt
  tris : Array (Nat × Nat × Nat)
  deriving Repr, BEq, Inhabited

namespace Shape

/-- A box from the lower left to the upper right corner with `nx` times `ny` cells. The points run row by row from below. -/
def grid (a b : Pt) (nx : Nat := 1) (ny : Nat := 1) : Shape where
  points := ((List.range (ny+1)).flatMap fun j => (List.range (nx+1)).map fun i =>
    (⟨a.x+(b.x-a.x)*i.toFloat/nx.toFloat,a.y+(b.y-a.y)*j.toFloat/ny.toFloat⟩ : Pt)).toArray
  tris := ((List.range ny).flatMap fun j => (List.range nx).flatMap fun i =>
    let k := j*(nx+1)+i
    [(k,k+1,k+nx+2),(k,k+nx+2,k+nx+1)]).toArray

/-- An ellipse with `n` corners, a point in its middle and `rings` rings of points. A deformer moves only points, so a coarse mesh slides against the layers on it. -/
def oval (c : Pt) (rx ry : Float) (n : Nat := 12) (rings : Nat := 1) : Shape where
  points := #[c] ++ ((List.range rings).flatMap fun r => (List.range n).map fun i =>
    let (k,a) := ((r+1).toFloat/rings.toFloat,radians (360*i.toFloat/n.toFloat))
    c + (⟨k*rx*a.cos,k*ry*a.sin⟩ : Pt)).toArray
  tris := ((List.range n).map fun i => (0,i+1,(i+1)%n+1)).toArray ++ ((List.range (rings-1)).flatMap fun r => (List.range n).flatMap fun i =>
    let (a,b) := (r*n+i+1,r*n+(i+1)%n+1)
    [(a,a+n,b+n),(a,b+n,b)]).toArray

/-- A shape with these corners against the clock and a point in their middle. Each corner must be visible from the middle. -/
def fan (corners : List Pt) : Shape :=
  let n := corners.length
  let c : Pt := (1/n.toFloat)*(corners.foldl (·+·) ⟨0,0⟩)
  {points := #[c] ++ corners.toArray, tris := ((List.range n).map fun i => (0,i+1,(i+1)%n+1)).toArray}

/-- A band along a line, for example a limb or a lock of hair. Each place has half of the width there. -/
def band (line : List (Pt × Float)) : Shape :=
  let l := line.toArray
  let points := (Array.range l.size).flatMap fun i =>
    let (p,w) := l[i]!
    let d := (l[min (i+1) (l.size-1)]!).1 - (l[i-1]!).1
    let side : Pt := (w/(max 1e-9 d.norm))*(⟨-d.y,d.x⟩ : Pt)
    #[p+side,p-side]
  {points, tris := (Array.range (l.size-1)).flatMap fun i => #[(2*i,2*i+1,2*i+3),(2*i,2*i+3,2*i+2)]}

def corner (s : Shape) (i : Nat) : Pt := s.points.getD i ⟨0,0⟩
/-- Twice the signed area of a triangle. -/
def area (s : Shape) (t : Nat × Nat × Nat) : Float :=
  (s.corner t.2.1 - s.corner t.1).cross (s.corner t.2.2 - s.corner t.1)
def edges (t : Nat × Nat × Nat) : List (Nat × Nat) := [(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]
/-- Edges with a triangle on one side only. -/
def border (s : Shape) : Array (Nat × Nat) :=
  let all := s.tris.flatMap fun t => (edges t).toArray
  all.filter fun (a,b) => !all.contains (b,a)
def map (s : Shape) (f : Pt → Pt) : Shape := {s with points := s.points.map f}

inductive Fault where
  | empty
  /-- A number is not finite. -/
  | point (i : Nat)
  /-- The triangle names a missing point. -/
  | index (tri : Nat)
  /-- The triangle has no area or runs with the clock. -/
  | turned (tri : Nat)
  /-- No triangle uses the point. -/
  | loose (i : Nat)
  deriving Repr, BEq, DecidableEq

def faults (s : Shape) : List Fault :=
  if s.tris.isEmpty then [.empty] else
  let n := s.points.size
  (((List.range n).filter fun i => !(s.corner i).finite).map .point) ++
  ((List.range s.tris.size).filterMap fun k => match s.tris[k]? with
    | some (a,b,c) => if n ≤ a || n ≤ b || n ≤ c then some (.index k) else if s.area (a,b,c) ≤ 1e-9 then some (.turned k) else none
    | none => none) ++
  (((List.range n).filter fun i => !s.tris.any fun (a,b,c) => a == i || b == i || c == i).map .loose)

/-- The worst triangle and the worst edge of a posed mesh against the mesh at rest. `area` is a share of the signed area at rest, so a turned
triangle gives a negative number. `stretch` is the greatest ratio of an edge to its length at rest. -/
structure Strain where
  tri : Nat := 0
  area : Float := 1
  stretch : Float := 1
  deriving Repr, BEq, Inhabited

def strain (rest posed : Shape) : Strain := Id.run do
  -- A number that is not finite wins each comparison and stays.
  let mut out : Strain := {area := 1e9, stretch := 0}
  for t in rest.tris, k in [0:rest.tris.size] do
    let share := posed.area t/rest.area t
    if !out.area.isNaN && !(out.area ≤ share) then out := {out with tri := k, area := share}
    for (i,j) in edges t do
      let long := (posed.corner i - posed.corner j).norm/(rest.corner i - rest.corner j).norm
      if !out.stretch.isNaN && !(long ≤ out.stretch) then out := {out with stretch := long}
  return out
end Shape

/-- One posed layer. A layer that is not `drawn` marks a place, for example the region of a joint that must stay covered. `clip` names the layers that
cut this one off at their borders. `shown` is the opacity and `page` the number of the texture. -/
structure Piece where
  name : String
  shape : Shape
  drawn : Bool := true
  shown : Float := 1
  clip : List String := []
  page : Nat := 0
  deriving Repr, BEq, Inhabited

/-- The layers from the back to the front. -/
abbrev Picture := Array Piece

namespace Picture
def find? (p : Picture) (name : String) : Option Nat := p.findIdx? (·.name == name)
/-- The lowest and the highest corner of all layers. -/
def bounds (p : Picture) : Pt × Pt :=
  p.foldl (fun box q => q.shape.points.foldl (fun (a,b) v => (⟨min a.x v.x,min a.y v.y⟩,⟨max b.x v.x,max b.y v.y⟩)) box) (⟨1e9,1e9⟩,⟨-1e9,-1e9⟩)
end Picture

/-- The layers over each point of a square grid. Bit `i` of a cell stands for layer `i`. Each reported place is exact for its point, but the
grid cannot see a fault that lies between its points. -/
structure Cover where
  step : Float
  /-- Number of the first column and row. Two covers with one step have their points at the same places. -/
  left : Int
  low : Int
  wide : Nat
  high : Nat
  cells : Array Nat
  /-- The layers that are drawn with at least half of their opacity. -/
  solid : Nat
  deriving Inhabited

namespace Cover
variable (c : Cover)
private def whole (x : Float) : Int := if x < 0 then -((-x).ceil.toUInt64.toNat : Int) else (x.floor.toUInt64.toNat : Int)
def place (i j : Nat) : Pt := ⟨c.step*(Float.ofInt (c.left+i)+0.5),c.step*(Float.ofInt (c.low+j)+0.5)⟩
/-- The cell of a point. -/
def cell? (p : Pt) : Option Nat :=
  let i := whole (p.x/c.step).floor - c.left
  let j := whole (p.y/c.step).floor - c.low
  if i < 0 || j < 0 || (c.wide : Int) ≤ i || (c.high : Int) ≤ j then none else some (j.toNat*c.wide+i.toNat)
def at_ (p : Pt) : Nat := ((c.cell? p).bind (c.cells[·]?)).getD 0
def spot (k : Nat) : Pt := c.place (k%c.wide) (k/c.wide)
end Cover

/-- Shares of the three corners at a point. All are at least zero inside the triangle. -/
def shares (a b c p : Pt) : Float × Float × Float :=
  let all := (b-a).cross (c-a)
  let u := (b-p).cross (c-p)/all
  let v := (c-p).cross (a-p)/all
  (u,v,1-u-v)

/-- Visit each grid point inside each triangle of a shape. The function gets the triangle, the cell and the place. -/
@[specialize] private def paint {α : Type} (c : Cover) (s : Shape) (init : α) (f : α → Nat → Nat → Pt → α) : α := Id.run do
  let mut out := init
  for t in s.tris, k in [0:s.tris.size] do
    let (a,b,d) := (s.corner t.1,s.corner t.2.1,s.corner t.2.2)
    let sign : Float := if (b-a).cross (d-a) < 0 then -1 else 1
    let cut (x : Float) (most : Nat) : Nat := if x ≤ 0 then 0 else min most x.toUInt64.toNat
    let i0 := cut (((min a.x (min b.x d.x))/c.step).floor - Float.ofInt c.left) c.wide
    let i1 := cut (((max a.x (max b.x d.x))/c.step).floor - Float.ofInt c.left + 1) c.wide
    let j0 := cut (((min a.y (min b.y d.y))/c.step).floor - Float.ofInt c.low) c.high
    let j1 := cut (((max a.y (max b.y d.y))/c.step).floor - Float.ofInt c.low + 1) c.high
    for j in [j0:j1] do
      for i in [i0:i1] do
        let p := c.place i j
        if 0 ≤ sign*(b-a).cross (p-a) && 0 ≤ sign*(d-b).cross (p-b) && 0 ≤ sign*(a-d).cross (p-d) then
          out := f out k (j*c.wide+i) p
  return out

/-- Lay a grid over the picture. Hidden and clipped parts do not count. A layer with a missing clip layer shows nothing. -/
def Picture.cover (p : Picture) (step : Float) : Cover := Id.run do
  let (a,b) := p.bounds
  if !(a.finite && b.finite) || b.x < a.x || step ≤ 0 then return default
  let left := Cover.whole (a.x/step).floor
  let low := Cover.whole (a.y/step).floor
  let wide := (Cover.whole (b.x/step).floor - left).toNat+1
  let high := (Cover.whole (b.y/step).floor - low).toNat+1
  let mut c : Cover := {step, left, low, wide, high, cells := Array.replicate (wide*high) 0, solid := 0}
  for q in p, i in [0:p.size] do
    let bit := 1 <<< i
    if q.drawn && 0.5 ≤ q.shown then c := {c with solid := c.solid ||| bit}
    if q.drawn && q.shown < 0.5 then continue
    let frame := {c with cells := #[]}
    c := {c with cells := paint frame q.shape c.cells fun cells _ k _ => cells.modify k (· ||| bit)}
  for q in p, i in [0:p.size] do
    unless q.clip.isEmpty do
      let bit := 1 <<< i
      let need := q.clip.foldl (fun m n => m ||| (match p.find? n with | some k => 1 <<< k | none => 0)) 0
      c := {c with cells := c.cells.map fun x => if x &&& bit != 0 && x &&& need == 0 then x ^^^ bit else x}
  return c

/-- A demand on each pose of a puppet. Names stand for layers. -/
inductive Rule where
  /-- Something solid lies over each point of a region. An empty list allows every drawn layer. -/
  | covered (region : String) (by_ : List String := [])
  /-- The frontmost layer over each point of the region is one of these. -/
  | shown (region : String) (by_ : List String)
  /-- The first layer never leaves the second one. -/
  | within (inner outer : String)
  /-- The two layers never share a point, for example the tip of a scarf and a leg. -/
  | apart (a b : String)
  /-- The first layer is drawn over the second one. -/
  | before (front back : String)
  deriving Repr, BEq, DecidableEq

def Rule.names : Rule → List String
  | .covered r l | .shown r l => r :: l
  | .within a b | .apart a b | .before a b => [a,b]

private def bits (p : Picture) (names : List String) : Nat :=
  names.foldl (fun m n => m ||| (match p.find? n with | some i => 1 <<< i | none => 0)) 0

/-- The first place at which the picture breaks the rule. A hidden layer breaks no rule about itself. -/
def Rule.broken? (r : Rule) (p : Picture) (c : Cover) : Option Pt :=
  let search (f : Nat → Bool) : Option Pt := (c.cells.findIdx? f).map c.spot
  match r with
  | .covered region l =>
    let (a,b) := (bits p [region],(if l.isEmpty then c.solid else bits p l &&& c.solid))
    search fun x => x &&& a != 0 && x &&& b == 0
  | .shown region l =>
    let (a,b) := (bits p [region],bits p l)
    search fun x => x &&& a != 0 && (let y := x &&& c.solid; y == 0 || (1 <<< y.log2) &&& b == 0)
  | .within inner outer =>
    let (a,b) := (bits p [inner],bits p [outer])
    search fun x => x &&& a != 0 && x &&& b == 0
  | .apart s t =>
    let (a,b) := (bits p [s],bits p [t])
    search fun x => x &&& a != 0 && x &&& b != 0
  | .before front back => match p.find? front,p.find? back with
    | some i,some j =>
      let on k := (p[k]?).any fun q => 0.5 ≤ q.shown
      if on i && on j && i < j then some ((p.getD i default).shape.corner 0) else none
    | _,_ => none

/-- Places without paint that solid layers enclose, with their numbers of cells. An opening between an arm and the body counts too, so compare
the list with the picture at rest. -/
def Cover.holes (c : Cover) : List (Pt × Nat) := Id.run do
  -- 0: open, 1: solid or seen.
  let mut seen := c.cells.map fun x => x &&& c.solid != 0
  let mut out := #[]
  let flood (seen : Array Bool) (start : Nat) : Array Bool × Nat × Bool := Id.run do
    let mut seen := seen
    let mut todo := #[start]
    let mut count := 0
    let mut edge := false
    seen := seen.set! start true
    while !todo.isEmpty do
      let k := todo.back!
      todo := todo.pop
      count := count+1
      let (i,j) := (k%c.wide,k/c.wide)
      if i == 0 || j == 0 || i+1 == c.wide || j+1 == c.high then edge := true
      for (go,n) in [(decide (0 < i),k-1),(decide (i+1 < c.wide),k+1),(decide (0 < j),k-c.wide),(decide (j+1 < c.high),k+c.wide)] do
        if go && !seen[n]! then
          seen := seen.set! n true
          todo := todo.push n
    return (seen,count,edge)
  for k in [0:c.cells.size] do
    unless seen[k]! do
      let (s,count,edge) := flood seen k
      seen := s
      unless edge do out := out.push (c.spot k,count)
  return out.toList

/-- Solid cells of one picture and not of the other one, as a share of the solid cells of the first one. -/
def Cover.change (a b : Cover) : Float := Id.run do
  let mut size := 0
  let mut other := 0
  let mut common := 0
  for x in a.cells, k in [0:a.cells.size] do
    if x &&& a.solid != 0 then
      size := size+1
      if b.at_ (a.spot k) &&& b.solid != 0 then common := common+1
  for x in b.cells do if x &&& b.solid != 0 then other := other+1
  if size == 0 then return if other == 0 then 0 else 1
  return (size+other-2*common).toFloat/size.toFloat

/-! ## Work order. How far the artist paints a layer under the layers in front of it. -/

/-- `need` is the greatest depth of a point that is hidden at rest and visible in some pose, measured on the layer from its visible part.
`painted` is the greatest depth of paint that is hidden at rest. `inside` means that nothing of the layer is visible at rest, so
the artist paints it as a picture of its own. `ends` lists places at rest where the border of the layer is hidden and becomes visible in some pose. This is right for a round shoulder and
wrong for a neck that ends under the chin. -/
structure Margin where
  layer : String
  need : Float
  painted : Float
  inside : Bool := false
  ends : List Pt := []
  deriving Repr, BEq, Inhabited

/-- Points of a layer that follow its triangles: the place at rest, the triangle and the shares. -/
private structure Mark where
  rest : Pt
  tri : Nat × Nat × Nat
  share : Float × Float × Float

private def Mark.at_ (m : Mark) (s : Shape) : Pt :=
  m.share.1*s.corner m.tri.1 + (m.share.2.1*s.corner m.tri.2.1 + m.share.2.2*s.corner m.tri.2.2)

private def marks (c : Cover) (s : Shape) : Array Mark :=
  paint {c with cells := #[]} s #[] fun out k _ p =>
    let t := s.tris[k]!
    out.push ⟨p,t,shares (s.corner t.1) (s.corner t.2.1) (s.corner t.2.2) p⟩

/-- The solid layers in front of place `i`. -/
private def front (c : Cover) (i : Nat) : Nat := (c.solid >>> (i+1)) <<< (i+1)

/-- Compare the picture at rest with poses of the same layers. The numbers are exact up to about one grid step. The list follows the drawn
layers. A pose can change the order and the opacity. -/
def margins (rest : Picture) (poses : List Picture) (step : Float) : List Margin :=
  let c := rest.cover step
  let covers := poses.map fun p => (p,p.cover step)
  (List.range rest.size).filterMap fun i => do
    let layer ← rest[i]?
    guard (layer.drawn && layer.shown ≥ 0.5)
    let all := marks c layer.shape
    let (hidden,visible) := all.partition fun m => c.at_ m.rest &&& front c i != 0
    -- Points on the border that lie clearly under another layer at rest.
    let around (p : Pt) : List Pt := [p,p+⟨step,0⟩,p-⟨step,0⟩,p+⟨0,step⟩,p-⟨0,step⟩]
    let rim := (layer.shape.border.flatMap fun (a,b) =>
      let (p,q) := (layer.shape.corner a,layer.shape.corner b)
      match layer.shape.tris.find? (fun t => (Shape.edges t).contains (a,b)) with
      | none => #[]
      | some t => #[0.2,0.5,0.8].map fun k =>
        let m := p.lerp q k
        (⟨m,t,shares (layer.shape.corner t.1) (layer.shape.corner t.2.1) (layer.shape.corner t.2.2) m⟩ : Mark)).filter
          fun m => (around m.rest).all fun p => c.at_ p &&& front c i != 0
    let mut found := Array.replicate hidden.size false
    let mut seen := Array.replicate rim.size false
    for (p,d) in covers do
      let some j := p.find? layer.name | failure
      let q := p.getD j default
      if q.shown < 0.5 then continue
      let over := front d j
      for m in hidden, k in [0:hidden.size] do
        unless found[k]! do
          if d.at_ (m.at_ q.shape) &&& over == 0 then found := found.set! k true
      for m in rim, k in [0:rim.size] do
        unless seen[k]! do
          if (around (m.at_ q.shape)).all fun v => d.at_ v &&& over == 0 then seen := seen.set! k true
    let depth (m : Mark) : Float := visible.foldl (fun x v => min x ((v.rest-m.rest).dot (v.rest-m.rest))) 1e18
    let deepest (l : Array Mark) : Float := (l.foldl (fun x m => max x (depth m)) 0).sqrt
    let shown := (hidden.zip found).filterMap fun (m,f) => if f then some m else none
    let ends := ((rim.zip seen).filterMap fun (m,f) => if f then some m.rest else none).toList
    if visible.isEmpty then some ⟨layer.name,0,0,true,ends⟩
    else some ⟨layer.name,deepest shown,deepest hidden,false,ends⟩

/-- Pairs of layers that lie over each other at rest and never move against each other by more than `glue` pixels. The artist can paint
such a pair as one layer, unless the game changes one of them. -/
def joinable (rest : Picture) (poses : List Picture) (step glue : Float) : List (String × String) :=
  let c := rest.cover step
  let all := rest.map fun q => (q,if q.drawn then marks c q.shape else #[])
  let tables := all.map fun (_,m) => m.foldl (fun (t : Array (Option Mark)) (x : Mark) => match c.cell? x.rest with | some k => t.set! k (some x) | none => t) (Array.replicate c.cells.size none)
  all.toList.zipIdx.flatMap fun ((a,ma),i) => all.toList.zipIdx.filterMap fun ((b,_),j) =>
    if !(i < j && a.drawn && b.drawn) then none else
    -- Every fourth common point is enough, because each triangle moves as one piece.
    let both := ma.filterMap fun m => (((c.cell? m.rest).bind fun k => (tables[j]!)[k]!).map fun n => (m,n))
    let few := (Array.range both.size).filterMap fun k => if k%4 == 0 then both[k]? else none
    if few.isEmpty then none else
    let still := poses.all fun p => match p.find? a.name,p.find? b.name with
      | some x,some y =>
        let (x,y) := (p.getD x default,p.getD y default)
        x.shown == y.shown && few.all fun (m,n) => (m.at_ x.shape - n.at_ y.shape).norm ≤ glue
      | _,_ => false
    if still then some (a.name,b.name) else none

/-! ## Budget -/

/-- Work and memory of one picture. `draws` counts the groups of neighboring layers with one texture and one clip list. `texture` is the area of
the boxes around all layers with a free border. -/
structure Cost where
  layers : Nat := 0
  points : Nat := 0
  tris : Nat := 0
  draws : Nat := 0
  masks : Nat := 0
  pages : Nat := 0
  texture : Float := 0
  deriving Repr, BEq, Inhabited

def Picture.cost (p : Picture) (pad : Float := 4) : Cost :=
  let l := (p.filter (·.drawn)).toList
  let key (q : Piece) := (q.page,q.clip)
  { layers := l.length
    points := (l.map (·.shape.points.size)).sum
    tris := (l.map (·.shape.tris.size)).sum
    draws := (l.foldl (fun (n,last) q => if last == some (key q) then (n,last) else (n+1,some (key q))) (0,none)).1
    masks := ((l.map (·.clip)).filter (!·.isEmpty)).eraseDups.length
    pages := (l.map (·.page)).eraseDups.length
    texture := l.foldl (fun x q => let (a,b) := Picture.bounds #[q]; x + (b.x-a.x+2*pad)*(b.y-a.y+2*pad)) 0 }

/-- Limits of the designer. `fill` is the share of a page that the boxes can use. -/
structure Budget where
  points : Nat
  draws : Nat
  masks : Nat
  /-- Width and height of one texture in pixels, and the number of textures. -/
  side : Float
  pages : Nat := 1
  fill : Float := 0.8
  deriving Repr, BEq, Inhabited

/-- The names of the limits that the cost passes. -/
def Budget.over (b : Budget) (c : Cost) : List String :=
  [("points",decide (b.points < c.points)),("draws",decide (b.draws < c.draws)),("masks",decide (b.masks < c.masks)),("pages",decide (b.pages < c.pages)),
   ("texture",decide (b.side*b.side*b.pages.toFloat*b.fill < c.texture))].filterMap fun (n,x) => if x then some n else none

/-! ## All poses of a puppet -/

/-- The demands on every pose. A triangle keeps at least the share `least` of its area at rest and no edge becomes longer than `most` times its length at
rest. `own` gives other numbers for a layer, for example for an eyelid that closes. A new enclosed opening has at most `hole` cells more than the largest one at rest. Without
a number the check does not look for openings, for example if arms and legs enclose them. `step` is the grid in pixels. -/
structure Demands where
  step : Float
  least : Float := 0.3
  most : Float := 2
  own : List (String × Float × Float) := []
  rules : List Rule := []
  hole : Option Nat := some 2
  deriving Repr, Inhabited

def Demands.limits (d : Demands) (layer : String) : Float × Float :=
  ((d.own.find? (·.1 == layer)).map (·.2)).getD (d.least,d.most)

inductive Flaw where
  /-- A triangle keeps a too small share of its area. The share is negative if it turns over. -/
  | shrinks (layer : String) (tri : Nat) (share : Float)
  | stretches (layer : String) (ratio : Float)
  | breaks (rule : Rule) (place : Pt)
  | hole (place : Pt) (cells : Nat)
  /-- The rule names a layer that the picture lacks. -/
  | unknown (rule : Rule) (name : String)
  /-- The pose has other layers or meshes than the picture at rest. -/
  | differs (layer : String)
  deriving Repr, BEq

private def Flaw.like : Flaw → Flaw → Bool
  | .shrinks a _ _,.shrinks b _ _ | .stretches a _,.stretches b _ | .differs a,.differs b => a == b
  | .breaks a _,.breaks b _ => a == b
  | .hole .., .hole .. => true
  | _,_ => false

/-- The flaws of one pose against the meshes of the drawing. Hidden layers need no healthy mesh. -/
def Picture.flaws (rest pose : Picture) (d : Demands) (opening : Nat) : List Flaw :=
  let c := pose.cover d.step
  (pose.toList.flatMap fun q => match (rest.find? q.name).bind (rest[·]?) with
    | none => [.differs q.name]
    | some r =>
      if r.shape.tris != q.shape.tris || r.shape.points.size != q.shape.points.size then [.differs q.name] else
      if q.shown < 0.02 then [] else
      let s := r.shape.strain q.shape
      let (least,most) := d.limits q.name
      -- A number that is not finite passes no comparison, so it is a flaw too.
      (if least ≤ s.area then [] else [.shrinks q.name s.tri s.area]) ++ if s.stretch ≤ most then [] else [.stretches q.name s.stretch]) ++
  (d.rules.filterMap fun r => (r.broken? pose c).map (.breaks r)) ++
  match d.hole with
  | none => []
  | some n => (c.holes.find? fun (_,k) => opening + n < k).toList.map fun (p,k) => .hole p k

/-- Check named poses against the picture at rest. For each kind of flaw and each layer or rule, report the first pose. The answer
covers only the given poses. `paper` holds the meshes as the artist paints them. Give it if they differ from the rest, for example because the mouth is painted
open and rests closed. The limits of the triangles count from there. -/
def Picture.audit (rest : Picture) (poses : List (String × Picture)) (d : Demands) (paper : Picture := rest) : List (String × Flaw) := Id.run do
  let lost := d.rules.flatMap fun r => r.names.filterMap fun n => if (rest.find? n).isNone then some ("rest",Flaw.unknown r n) else none
  if !lost.isEmpty then return lost
  let opening := (rest.cover d.step).holes.foldl (fun m (_,k) => max m k) 0
  let jobs := (("rest",rest) :: poses).map fun (n,p) => (n,spawn fun _ => paper.flaws p d opening)
  let mut out := #[]
  for (n,job) in jobs do
    for f in job.get do
      unless out.any fun (_,g) => f.like g do out := out.push (n,f)
  return out.toList

end Gamelib.Puppet
