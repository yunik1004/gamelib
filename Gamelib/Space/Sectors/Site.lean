import Gamelib.Core.Decimal
import Gamelib.Core.Spawn
import Gamelib.Space.Sectors

/-! Prepare a level of `Sectors` for a simulation with many steps. A `Site` holds the walls as numbers, a grid of standing places for the hero and the rooms that share
an opening. The numbers are floats, so use the exact checks of `Sectors` for the shapes. -/

namespace Gamelib.Sectors
open Menu (P)

structure Spot where
  x : Float
  y : Float
  deriving Repr, Inhabited

namespace Spot
@[inline] def sub (a b : Spot) : Spot := ⟨a.x-b.x,a.y-b.y⟩
@[inline] def add (a b : Spot) : Spot := ⟨a.x+b.x,a.y+b.y⟩
@[inline] def scale (k : Float) (a : Spot) : Spot := ⟨k*a.x,k*a.y⟩
@[inline] def dot (a b : Spot) : Float := a.x*b.x+a.y*b.y
@[inline] def cross (a b : Spot) : Float := a.x*b.y-a.y*b.x
@[inline] def size (a : Spot) : Float := (a.dot a).sqrt
@[inline] def far (a b : Spot) : Float := (a.sub b).size
@[inline] def unit (a : Spot) : Spot := let n := a.size; if n < 1e-9 then ⟨0,0⟩ else a.scale (1/n)
end Spot

def toFloat (r : Rat) : Float := r.num.real/r.den.real
def spot (p : P) : Spot := ⟨toFloat p.x,toFloat p.y⟩

/-- A part of an edge with the room behind it. `beside` is the number of rooms if the edge is a wall or a window. -/
structure Site.Edge where
  a : Spot
  b : Spot
  room : Nat
  beside : Nat
  /-- Only the feet stop here. -/
  glass : Nat
  deriving Repr, Inhabited

structure Site.Room where
  name : String
  floor : Float
  ceiling : Float
  door : Bool
  lift : Option Float
  hush : Bool
  hurts : Nat
  secret : Bool
  needs : List String
  /-- The water is deep enough to swim. -/
  swims : Bool := false
  /-- The water covers a whole body. -/
  dives : Bool := false
  /-- The way of the water on each tick. -/
  flow : Spot := ⟨0,0⟩
  pieces : Array (Array Spot)
  /-- The rooms that share an opening with it. -/
  next : Array Nat := #[]
  deriving Repr, Inhabited

structure Site.Deck where
  name : String
  floor : Float
  under : Float
  pieces : Array (Array Spot)
  /-- The part of the plane that holds the deck. -/
  least : Spot
  most : Spot
  /-- Decks over each other have different levels, from one on. -/
  level : Nat := 1
  deriving Repr, Inhabited
structure Site.Panel where
  a : Spot
  b : Spot
  low : Float
  high : Float
  clear : Bool
  deriving Repr, Inhabited
/-- `from_` and `to` are the standing places at both ends, and `cost` is the cost of the way in one direction. -/
structure Site.Rope where
  name : String
  a : Spot
  b : Spot
  low : Float
  high : Float
  speed : Float
  back : Bool
  free : Bool
  from_ : Nat := 0
  to : Nat := 0
  cost : Nat := 0
  deriving Repr, Inhabited

/-- A place on the grid where the hero can stand. `room` is the number of rooms if nobody can stand there. -/
structure Site.Cell where
  room : Nat
  floor : Float
  ceiling : Float
  deriving Repr, Inhabited

/-- All cells of a level. The numbers lie side by side, so a search reads them fast and a copy of the level costs little. -/
structure Site.Grid where
  rooms : Array Nat := #[]
  floors : FloatArray := .empty
  roofs : FloatArray := .empty
  deriving Inhabited
@[inline] def Site.Grid.size (g : Site.Grid) : Nat := g.rooms.size
@[inline] def Site.Grid.get (g : Site.Grid) (c : Nat) : Site.Cell := ⟨g.rooms[c]!,g.floors.get! c,g.roofs.get! c⟩
instance : GetElem? Site.Grid Nat Site.Cell fun g c => c < g.size where
  getElem g c _ := g.get c
  getElem? g c := if c < g.size then some (g.get c) else none
  getElem! g c := g.get c
def Site.Grid.of (l : Array Site.Cell) : Site.Grid := {rooms := l.map (·.room), floors := l.foldl (fun a x => a.push x.floor) .empty, roofs := l.foldl (fun a x => a.push x.ceiling) .empty}

/-- One number for each place of a level. Only the parts that a search has written take memory, so a short way on a large level stays cheap. Read a number with `t[k]!`. -/
structure Table where
  /-- The number of all places that nobody has written. -/
  base : Nat
  /-- Parts of 256 places. An empty part holds only `base`. -/
  parts : Array (Array Nat)
  deriving Inhabited

namespace Table

/-- A table for `size` places. -/
def filled (size base : Nat) : Table := ⟨base,Array.replicate (size/256+1) #[]⟩
@[inline] def get (t : @& Table) (k : @& Nat) : Nat := (t.parts[k/256]!)[k%256]?.getD t.base
instance : GetElem? Table Nat Nat fun _ _ => True where
  getElem t k _ := t.get k
  getElem? t k := some (t.get k)
  getElem! t k := t.get k
/-- Write one number. A place outside the table changes nothing. -/
@[inline] def set (t : Table) (k n : Nat) : Table := match t with
  | ⟨base,parts⟩ => ⟨base,parts.modify (k/256) fun p => (if p.isEmpty then Array.replicate 256 base else p).set! (k%256) n⟩

end Table

structure Site where
  body : Body
  /-- The height, the step and the radius of the body. -/
  size : Float
  step : Float
  radius : Float
  rooms : Array Site.Room
  edges : Array Site.Edge
  /-- The ends of the edges side by side: four numbers for each edge. -/
  lines : FloatArray := .empty
  left : Float
  low : Float
  /-- The size of the coarse grid that finds near edges and rooms. -/
  wide : Nat
  high : Nat
  near : Array (Array Nat)
  inside : Array (Array Nat)
  /-- The fine grid of standing places. -/
  cols : Nat
  rows : Nat
  cells : Site.Grid
  /-- The steps from each place, with the floors, the ceilings and the lifts taken into account but not the keys. An entry is the next place multiplied by `Site.unit`, plus the cost of the step. The steps from the place `c`
  lie between the numbers `first[c]` and `first[c+1]`. -/
  steps : Array Nat := #[]
  first : Array Nat := #[]
  decks : Array Site.Deck := #[]
  panels : Array Site.Panel := #[]
  ropes : Array Site.Rope := #[]
  /-- For each two directions of ropes, the least cost of a way over open ground that begins with the first one and ends with the second one. `route` needs these numbers. -/
  links : Array Nat := #[]
  /-- No step costs as much as this number. The longest jump costs 24. -/
  span : Nat := 25
  /-- Some room has water in which bodies swim. -/
  pools : Bool := false
  /-- The edges with a door on one side and a room on the other one. -/
  gates : Array Nat := #[]
  /-- The places on the grid of the rooms that lie in such water. -/
  waters : Array Nat := #[]
  /-- Some room needs a key or has a lift. -/
  gated : Bool := true
  /-- The way of a walking body on each tick. -/
  pace : Float := 6
  /-- The decks and the panels near each coarse cell. -/
  over : Array (Array Nat) := #[]
  fences : Array (Array Nat) := #[]
  /-- The height that a body gains with its best jump, or zero without jumps. -/
  climb : Float := 0
  deriving Inhabited

namespace Site

/-- The length of a coarse and of a fine cell, and the greatest radius that the coarse grid serves. -/
def coarse : Float := 128
def fine : Float := 16
def reach : Float := 48
/-- The number that keeps the place and the cost of a step apart. -/
@[inline] def unit : Nat := 4096

/-- The error that a side of a room and a near edge permit. It has a name of its own, so a loop does not read the decimal number again. -/
@[noinline] private def slack : Float := 1e-6
/-- A line this near to the end of an edge counts as a line through the edge. -/
@[noinline] private def hair : Float := 1e-3
/-- The error that a height permits. -/
@[noinline] private def grain : Float := 0.01

/-- No height and no distance of a level is as great as this number. -/
@[noinline] private def huge : Float := 1e300
/-- The highest floor before the first one. -/
@[noinline] private def deepest : Float := -1e18

/-- The point lies on the inner side of the last `n` sides of a piece. `b` is the end of the side before them. This loop runs for each step of each body, so it makes no object. -/
private def within (c : @& Array Spot) (x y slack : Float) : Nat → Spot → Bool
  | 0,_ => true
  | n+1,b =>
    let a := c[n]!
    if (b.x-a.x)*(y-a.y)-(b.y-a.y)*(x-a.x) < -slack then false else within c x y slack n a
private def inSome (l : @& Array (Array Spot)) (p : Spot) : Nat → Nat → Bool
  | 0,_ => false
  | k+1,i => let c := l[i]!; within c p.x p.y slack c.size c[0]! || inSome l p k (i+1)
def Room.holds (r : Room) (p : Spot) : Bool := inSome r.pieces p r.pieces.size 0

/-- The distance of a point from an edge. -/
def Edge.far (e : Edge) (p : Spot) : Float :=
  let v := e.b.sub e.a
  let t := max 0 (min 1 ((p.sub e.a).dot v/v.dot v))
  p.far (e.a.add (v.scale t))
/-- Both ends of the edge lie on one side of a point, farther away than `r`. Then the edge does too. -/
@[inline] private def Edge.off (e : Edge) (p : Spot) (r : Float) : Bool :=
  let d := r+1
  (e.a.x+d < p.x && e.b.x+d < p.x) || (p.x+d < e.a.x && p.x+d < e.b.x) || (e.a.y+d < p.y && e.b.y+d < p.y) || (p.y+d < e.a.y && p.y+d < e.b.y)
/-- The edge comes this near to a point. Most edges of a large level are far away, and two comparisons rule them out. -/
def Edge.near (e : Edge) (p : Spot) (r : Float) : Bool := !e.off p r && e.far p ≤ r

variable (s : Site)

@[inline] private def bin (p : Spot) : Option Nat :=
  let x := ((p.x-s.left)/coarse).floor
  let y := ((p.y-s.low)/coarse).floor
  if x < 0 || y < 0 || s.wide.real ≤ x || s.high.real ≤ y then none else some (y.toUInt64.toNat*s.wide + x.toUInt64.toNat)

/-- The first room of `list` from number `i` on that holds a point. -/
private def holder (p : Spot) (list : @& Array Nat) : Nat → Nat → Option Nat
  | 0,_ => none
  | k+1,i => let r := list[i]!; if s.rooms[r]!.holds p then some r else holder p list k (i+1)
/-- The number of the room at a point. -/
def roomAt (p : Spot) : Option Nat := match s.bin p with
  | none => none
  | some k => match s.inside[k]? with
    | none => none
    | some l => s.holder p l l.size 0

/-- What a body touches: the highest floor, the lowest ceiling and the lowest floor. One object holds all three numbers, because the simulation asks for them at each step of each body. -/
structure Gap where
  top : Float
  roof : Float
  low : Float
  deriving Inhabited

/-- The rooms behind the edges of `list` that a circle touches, from number `i` on. This loop runs for each step of each body, so the three heights stay out of the heap. -/
private def around (p : Spot) (near : Float) (shut : Nat → Bool) (list : @& Array Nat) : Nat → Nat → Float → Float → Float → Option Gap
  | 0,_,top,roof,low => some ⟨top,roof,low⟩
  | k+1,i,top,roof,low =>
    let e := s.edges[list[i]!]!
    if !e.off p near && e.far p < near then
      if s.rooms.size ≤ e.beside then none else
      let q := s.rooms[e.beside]!
      if q.door && shut e.beside then none else
      around p near shut list k (i+1) (match q.lift with | some _ => top | none => max top q.floor) (min roof q.ceiling) (min low (q.lift.getD q.floor))
    else around p near shut list k (i+1) top roof low

/-- `feel` with one object for the three numbers. -/
def touch (p : Spot) (radius : Float) (shut : Nat → Bool) : Option Gap := match s.bin p with
  | none => none
  | some k => match s.inside[k]? with
    | none => none
    | some l => match s.holder p l l.size 0 with
      | none => none
      | some i =>
        let r := s.rooms[i]!
        if r.door && shut i then none else
        if radius ≤ reach then match s.near[k]? with
          | some list => s.around p (radius-slack) shut list list.size 0 r.floor r.ceiling (r.lift.getD r.floor)
          | none => some ⟨r.floor,r.ceiling,r.lift.getD r.floor⟩
        else let list := Array.range s.edges.size; s.around p (radius-slack) shut list list.size 0 r.floor r.ceiling (r.lift.getD r.floor)
/-- What a circle touches: the highest floor, the lowest ceiling and the lowest floor. `none` means a wall. `shut` tells whether a door is closed. A lift counts as a floor
at any height between its ends. -/
def feel (p : Spot) (radius : Float) (shut : Nat → Bool) : Option (Float × Float × Float) := (s.touch p radius shut).map fun x => (x.top,x.roof,x.low)

/-- The level has decks or panels. -/
@[inline] def layered : Bool := !(s.decks.isEmpty && s.panels.isEmpty)

/-- A circle touches a deck, seen from above. -/
def Deck.touches (d : Deck) (p : Spot) (radius : Float) : Bool :=
  d.least.x < p.x+radius && p.x-radius < d.most.x && d.least.y < p.y+radius && p.y-radius < d.most.y && d.pieces.any fun c =>
    within c p.x p.y slack c.size c[0]! || (Id.run do
      for i in [0:c.size] do
        let (a,b) := (c[i]!,c[(i+1)%c.size]!)
        let v := b.sub a
        let t := max 0 (min 1 ((p.sub a).dot v/max 1e-9 (v.dot v)))
        if p.far (a.add (v.scale t)) < radius-slack then return true
      return false)

/-- The decks of `list` that a circle touches, from number `i` on. `high` is the greatest height on which the body can step. -/
private def layers (p : Spot) (radius high low : Float) (list : @& Array Nat) : Nat → Nat → Float → Float → Gap
  | 0,_,top,roof => ⟨top,roof,low⟩
  | k+1,i,top,roof =>
    let d := s.decks[list[i]!]!
    if d.touches p radius then (if d.floor ≤ high then layers p radius high low list k (i+1) (max top d.floor) roof else layers p radius high low list k (i+1) top (min roof d.under))
    else layers p radius high low list k (i+1) top roof
/-- A panel of `list` from number `i` on stands beside a body between two heights. -/
private def fenced (p : Spot) (radius high z : Float) (list : @& Array Nat) : Nat → Nat → Bool
  | 0,_ => false
  | k+1,i =>
    let f := s.panels[list[i]!]!
    (high < f.high && f.low < z && (let v := f.b.sub f.a
      let t := max 0 (min 1 ((p.sub f.a).dot v/v.dot v))
      p.far (f.a.add (v.scale t)) < radius-slack)) || fenced p radius high z list k (i+1)
/-- `feelAt` with one object for the three numbers. -/
def touchAt (p : Spot) (radius z height : Float) (shut : Nat → Bool) : Option Gap := match s.touch p radius shut with
  | none => none
  | some x =>
    if !s.layered then some x else
    let k := (s.bin p).getD s.near.size
    let all := radius ≤ reach
    let fences := if all then s.fences[k]?.getD #[] else Array.range s.panels.size
    if s.fenced p radius (z + s.step + grain) (z + height) fences fences.size 0 then none else
    let over := if all then s.over[k]?.getD #[] else Array.range s.decks.size
    if over.isEmpty then some x else some (s.layers p radius (z + s.step + grain) x.low over over.size 0 x.top x.roof)
/-- Like `feel` for a body whose feet are at the height `z`. A deck that the body can step on is a floor, and one above it is a ceiling. A panel beside the body is a wall. -/
def feelAt (p : Spot) (radius z height : Float) (shut : Nat → Bool) : Option (Float × Float × Float) := (s.touchAt p radius z height shut).map fun x => (x.top,x.roof,x.low)

/-- The straight line from one point to another one, with their heights, meets no deck and no panel. `glass` tells whether a clear panel stops it too. -/
def free (a : Spot) (za : Float) (b : Spot) (zb : Float) (glass : Bool := false) : Bool := Id.run do
  if !s.layered then return true
  let v := b.sub a
  let rise := zb-za
  let (x0,x1,y0,y1) := (min a.x b.x,max a.x b.x,min a.y b.y,max a.y b.y)
  for d in s.decks do
    if d.least.x ≤ x1 && x0 ≤ d.most.x && d.least.y ≤ y1 && y0 ≤ d.most.y && d.under < max za zb && min za zb < d.floor then
      for c in d.pieces do
        let mut x : Float := 0
        let mut y : Float := 1
        for i in [0:c.size] do
          let (p,q) := (c[i]!,c[(i+1)%c.size]!)
          let e := q.sub p
          let n := e.cross (a.sub p)
          let m := e.cross v
          if m == 0 then
            if n < 0 then y := -1
          else if 0 < m then x := max x (-n/m)
          else y := min y (-n/m)
        if x < y && d.under < max (za+rise*x) (za+rise*y) && min (za+rise*x) (za+rise*y) < d.floor then return false
  for f in s.panels do
    if !f.clear || glass then
      let w := f.b.sub f.a
      let k := v.cross w
      if k != 0 then
        let t := (f.a.sub a).cross w/k
        let u := (f.a.sub a).cross v/k
        if 0 < t && t ≤ 1 && 0 ≤ u && u ≤ 1 && f.low < za+rise*t && za+rise*t < f.high then return false
  return true
/-- Some of nine slopes between two bounds leads past the decks and panels. -/
private def some_ (a : Spot) (eye : Float) (b : Spot) (l h : Float) : Bool :=
  !s.layered || (List.range 9).any fun k => s.free a eye b (eye+l+(h-l)*(2*k+1).real/18)

/-- What an eye sees through one edge: the lowest and the highest slope of a free view, or nothing behind a wall. The slopes stay the same if the line from `a` along `v` does not cross the edge. -/
@[inline] private def through (a v : Spot) (eye : Float) (shut : Nat → Bool) (e : Edge) (l h : Float) : Option (Float × Float) :=
  let w := e.b.sub e.a
  let k := v.cross w
  if k == 0 then some (l,h) else
  let d := e.a.sub a
  let t := d.cross w/k
  if !(0 < t && t < 1) then some (l,h) else
  let u := d.cross v/k
  if !(0 ≤ u && u ≤ 1) then some (l,h) else
  let j := min e.beside e.glass
  if s.rooms.size ≤ j then none else
  let (q,r) := (s.rooms[j]!,s.rooms[e.room]!)
  if (q.door && shut j) || (r.door && shut e.room) then none else
  let l := max l ((max q.floor r.floor - eye)/t)
  let h := min h ((min q.ceiling r.ceiling - eye)/t)
  if h ≤ l then none else some (l,h)

/-- Both ends of an edge lie clearly on the same side of the line through a point along `v`, so `through` changes nothing. Most edges end here. -/
@[inline] private def beside (vx vy c : Float) (i : Nat) : Bool :=
  let j := 4*i
  if h : j+3 < s.lines.size then
    let p := vx*s.lines[j+1] - vy*s.lines[j] - c
    let q := vx*s.lines[j+3] - vy*s.lines[j+2] - c
    let e := hair
    (e < p && e < q) || (p < -e && q < -e)
  else false
/-- The slopes behind all edges from number `i` on. The numbers stay out of the heap, because a fight asks this question most often. -/
private def scan (a v : Spot) (eye : Float) (shut : Nat → Bool) (vx vy c : Float) : Nat → Nat → Float → Float → Option (Float × Float)
  | 0,_,l,h => some (l,h)
  | k+1,i,l,h => if s.beside vx vy c i then scan a v eye shut vx vy c k (i+1) l h else
    match s.through a v eye shut s.edges[i]! l h with
    | none => none
    | some (x,y) => scan a v eye shut vx vy c k (i+1) x y

/-- Like `sees`, with a look at each edge. -/
def seesAll (a : Spot) (eye : Float) (b : Spot) (low high : Float) (shut : Nat → Bool) : Bool :=
  let v := b.sub a
  match s.scan a v eye shut v.x v.y (v.x*a.y - v.y*a.x) s.edges.size 0 (low-eye) (high-eye) with
  | none => false
  | some (l,h) => l < h && s.some_ a eye b l h

/-- The lowest and the highest slope of a free view. Nothing is in view if the first number is not less than the second one. -/
private structure View where
  l : Float
  h : Float
/-- The view past the edges of `list` from number `i` on. The numbers stay out of the heap, because a fight asks this question most often. -/
private def past (a v : Spot) (eye : Float) (shut : Nat → Bool) (c : Float) (list : @& Array Nat) : Nat → Nat → Float → Float → View
  | 0,_,l,h => ⟨l,h⟩
  | k+1,i,l,h =>
    let e := list[i]!
    if s.beside v.x v.y c e then past a v eye shut c list k (i+1) l h else
    match s.through a v eye shut s.edges[e]! l h with
    | none => ⟨1,0⟩
    | some (x,y) => past a v eye shut c list k (i+1) x y
/-- The search of `sees` at the last points of the line, which has `n+1` of them. The edges of the cell with the number `last` are done. -/
private def follow (a : Spot) (eye : Float) (b v : Spot) (low high : Float) (shut : Nat → Bool) (c steps : Float) (n : Nat) : Nat → Nat → Float → Float → Bool
  | 0,_,l,h => l < h && s.some_ a eye b l h
  | m+1,last,l,h => match s.bin (a.add (v.scale ((n-m).real/steps))) with
    | none => s.seesAll a eye b low high shut
    | some q => if q = last then follow a eye b v low high shut c steps n m last l h else
      let list := s.near[q]!
      if list.isEmpty then follow a eye b v low high shut c steps n m q l h else
      let x := s.past a v eye shut c list list.size 0 l h
      if x.l < x.h then follow a eye b v low high shut c steps n m q x.l x.h else false

/-- An eye at height `eye` sees a part of a body between `low` and `high`. On a large level only the edges near the line count. An edge that two parts of the line find changes nothing the second time. -/
def sees (a : Spot) (eye : Float) (b : Spot) (low high : Float) (shut : Nat → Bool) : Bool :=
  let v := b.sub a
  -- A point each 64 units is less than 123 units away from the middle of a cell that lists each edge on its part of the line, and a cell lists all edges up to 138 units away.
  let n := (v.size/64).ceil.toUInt64.toNat + 1
  if s.edges.size < 4*n || 4096 < n then s.seesAll a eye b low high shut else
  s.follow a eye b v low high shut (v.x*a.y - v.y*a.x) n.real n (n+1) s.near.size (low - eye) (high - eye)

/-- The rooms that hear a shot. -/
def hears (from_ : Nat) (shut : Nat → Bool) : Array Bool := Id.run do
  let mut seen := (Array.replicate s.rooms.size false).set! from_ true
  let mut queue := #[from_]
  let mut k := 0
  while h : k < queue.size do
    let i := queue[k]
    if k = 0 || !s.rooms[i]!.hush then
      for j in s.rooms[i]!.next do
        unless seen[j]! || (s.rooms[j]!.door && shut j) do
          seen := seen.set! j true
          queue := queue.push j
    k := k+1
  return seen

def cellAt (p : Spot) : Option Nat :=
  let x := ((p.x-s.left)/fine).round
  let y := ((p.y-s.low)/fine).round
  if x < 0 || y < 0 || s.cols.real ≤ x || s.rows.real ≤ y then none else some (y.toUInt64.toNat*s.cols + x.toUInt64.toNat)
/-- The places on one level of the grid. The places on decks come after those on the floors of the rooms. -/
@[inline] def flat : Nat := s.cols*s.rows
def spotOf (c : Nat) : Spot := let c := if c < s.flat then c else c%s.flat; ⟨s.left+fine*(c%s.cols).real,s.low+fine*(c/s.cols).real⟩
/-- The place with the number `n` of the 25 places around a point on each level of the grid, or the number of all places. `x` and `y` are the column and the row of the point. -/
@[inline] private def beside_ (x y n : Nat) : Nat :=
  let (x,y) := (x+n%5,y+n/5%5)
  if x < 2 || y < 2 || s.cols + 2 ≤ x || s.rows + 2 ≤ y then s.cells.size else (y-2)*s.cols+x-2+n/25*s.flat
/-- What the places around a point from number `i` on offer: any place, one at the height of the body, one on the lowest level, one under the body, and the highest floor of the places under it. -/
private def offers (x y : Nat) (z : Float) (some_ : Bool) : Nat → Nat → Bool → Bool → Bool → Bool → Float → Bool × Bool × Bool × Bool × Float
  | 0,_,good,same,flat,under,top => (good,same,flat,under,top)
  | k+1,i,good,same,flat,under,top =>
    let c := s.beside_ x y i
    if c < s.cells.size && s.cells.rooms[c]! < s.rooms.size then
      let f := s.cells.floors.get! c
      let below := some_ && f ≤ z + s.step
      offers x y z some_ k (i+1) true (same || (some_ && (f-z).abs ≤ s.step)) (flat || c < s.flat) (under || below) (if below then max top f else top)
    else offers x y z some_ k (i+1) good same flat under top
/-- The nearest of the places around `p` whose floor is not lower than `least`, not higher than `most` and whose number is less than `limit`. The first one of equal ones counts. -/
private def nearest (p : Spot) (x y limit : Nat) (least most : Float) (close : Bool) (z : Float) : Nat → Nat → Nat → Float → Option Nat
  | 0,_,best,_ => if best < s.cells.size then some best else none
  | k+1,i,best,far =>
    let c := s.beside_ x y i
    if c < limit && s.cells.rooms[c]! < s.rooms.size && (let f := s.cells.floors.get! c; if close then (f-z).abs ≤ s.step else least ≤ f && f ≤ most) then
      let d := (s.spotOf c).far p
      if s.cells.size ≤ best || d < far then nearest p x y limit least most close z k (i+1) c d else nearest p x y limit least most close z k (i+1) best far
    else nearest p x y limit least most close z k (i+1) best far
/-- The nearest standing place around a point. A body near an edge names its height `z`, so the places on its own floor win. A body in the air gets the highest place under it. -/
def stand (p : Spot) (z : Option Float := none) : Option Nat := match s.cellAt p with
  | none => none
  | some c =>
    let (x,y) := (c%s.cols,c/s.cols)
    let size := s.cells.size
    let n := if size ≤ s.flat then 25 else 25*(size/s.flat)
    let h := z.getD 0
    let (good,same,flat,under,top) := s.offers x y h z.isSome n 0 false false false false deepest
    if !good then none else
    let all := fun limit => s.nearest p x y limit (-huge) huge false h n 0 size 0
    if same then s.nearest p x y size 0 0 true h n 0 size 0 else
    if s.climb == 0 && !s.layered then all size else match z with
    | none => all (if flat then min size s.flat else size)
    | some z => if under then s.nearest p x y size (top - s.step) (z + s.step) false h n 0 size 0 else all size

/-- The body fits through the step from one standing place to the next one. Keys are another question. -/
def fits (a b : Cell) : Bool :=
  b.room < s.rooms.size && (let q := s.rooms[b.room]!
    (b.floor ≤ a.floor + s.step || (q.lift.any (· ≤ a.floor + s.step))) &&
    s.size ≤ min a.ceiling b.ceiling - max b.floor (if q.lift.isSome then b.floor else a.floor))

/-- The jumps from a place: up to a ledge, down from a deck, or over a gap of up to six places. The bodies between see no wall at the height of the higher end. -/
def leapsOf (c : Nat) : Array Nat := Id.run do
  let a := s.cells[c]!
  -- Nobody jumps out of deep water.
  if s.rooms[a.room]!.swims && a.floor ≤ s.rooms[a.room]!.floor then return #[]
  -- Beside a deck a body can still jump up, but not from a place under it.
  let over := let r := s.rooms[a.room]!.ceiling; if a.ceiling == r then r else ((s.feelAt (s.spotOf c) 0.5 a.floor s.size fun _ => false).map (·.2.1)).getD a.ceiling
  let grid := c%s.flat
  let (x,y) := (grid%s.cols,grid/s.cols)
  let levels := s.cells.size/s.flat
  let mut out := #[]
  for (dx,dy) in [((1:Int),(0:Int)),(-1,0),(0,1),(0,-1),(1,1),(-1,1),(1,-1),(-1,-1)] do
    let cost := if dx = 0 || dy = 0 then 2 else 3
    let mut open_ := true
    for k in [1:8] do
      if open_ then
        let (u,v) := ((x : Int)+dx*k,(y : Int)+dy*k)
        if u < 1 || v < 1 || (s.cols : Int) ≤ u+1 || (s.rows : Int) ≤ v+1 then open_ := false else
          let d := v.toNat*s.cols+u.toNat
          let mut walks := false
          for l in [0:levels] do
            let e := d+l*s.flat
            let b := s.cells[e]!
            if b.room < s.rooms.size && !s.rooms[b.room]!.door && s.rooms[b.room]!.lift.isNone then
              if (b.floor-a.floor).abs ≤ s.step && k = 1 then walks := s.fits a b
              else if b.floor ≤ a.floor+s.climb && s.rooms[b.room]!.hurts = 0 then
                let z := max a.floor b.floor
                if !(k = 1 && s.fits a b) && s.size + 8 ≤ b.ceiling - z && (z = b.floor || s.size + 8 ≤ a.ceiling - a.floor) && s.size + 8 ≤ (if z == a.floor then a.ceiling else over) - z then
                  let clear := (List.range (k-1)).all fun i =>
                    let q := s.spotOf ((((y : Int)+dy*(i+1)).toNat)*s.cols+((x : Int)+dx*(i+1)).toNat)
                    (s.feelAt q s.radius z s.size fun _ => false).any fun (top,roof,_) => top ≤ z + s.step && s.size + 8 ≤ roof - z
                  if clear then out := out.push (e*unit + cost*k + (if s.step < b.floor-a.floor then 3 else 1))
          -- A place that the body can walk to needs no jump past it.
          if walks then open_ := false
          else if (s.feelAt (s.spotOf d) s.radius (a.floor+s.climb) s.size fun _ => false).isNone then open_ := false
  return out

/-- The speed of a swimmer along the direction `u` in a current, if it swims with the speed `v` and steers against the drift. Nothing means that the current is too strong. -/
def Room.gains (r : Room) (v : Float) (u : Spot) : Option Float :=
  let along := r.flow.dot u
  let across := r.flow.cross u
  if v ≤ across.abs then none else
  let n := along + (v*v-across*across).sqrt
  if n ≤ 0.13*v then none else some n

/-- The steps from a place, the straight ones first. A straight step costs two and a diagonal one three. A floor that hurts costs four times as much, and deep water twice as much. A current makes a
step cheaper or dearer, and there is no step against a current that is too strong. -/
def stepsOf (c : Nat) : Array Nat :=
  let a := s.cells[c]!
  let flat := s.flat
  let grid := c%flat
  let (x,y) := (grid%s.cols,grid/s.cols)
  if 0 < x && 0 < y && x+1 < s.cols && y+1 < s.rows then
    let around := #[(grid+1,2),(grid-1,2),(grid+s.cols,2),(grid-s.cols,2),(grid+1+s.cols,3),(grid+1-s.cols,3),(grid-1+s.cols,3),(grid-1-s.cols,3)]
    let around := if s.cells.size ≤ flat then around else (Array.range (s.cells.size/flat)).flatMap fun k => around.map fun (d,n) => (d+k*flat,n)
    let walks := around.filterMap fun (d,n) =>
      let b := s.cells[d]!
      let r := s.rooms[b.room]!
      if !s.fits a b then none else if 0 < r.hurts then some (d*unit+4*n) else if !r.swims then some (d*unit+n) else
      if r.flow.x == 0 && r.flow.y == 0 then some (d*unit+2*n) else
      (r.gains (s.pace/2) (((s.spotOf d).sub (s.spotOf c)).unit)).map fun k => d*unit + max n (min 15 (n.real*s.pace/k).ceil.toUInt64.toNat)
    if s.climb == 0 || (walks.size = 8 && s.cells.size ≤ flat && walks.all fun e => (s.cells[e/unit]!.floor-a.floor).abs ≤ s.step) then walks else walks ++ s.leapsOf c
  else #[]

/-- Take all steps from the place `c`, whose cost is `now`. `pass` tells whether the hero can enter a place. -/
@[specialize] private def fan (pass : Nat → Nat → Bool) (l : @& Array Nat) (c now : @& Nat) : Nat → Nat → Table → Table → Array (Array Nat) → Table × Table × Array (Array Nat)
  | 0,_,cost,back,wheel => (cost,back,wheel)
  | k+1,i,cost,back,wheel =>
    let e := l[i]!
    let d := e/unit
    let n := now+e%unit
    if n < cost[d]! && pass c d then fan pass l c now k (i+1) (cost.set d n) (back.set d c) (wheel.modify (n%wheel.size) (·.push d))
    else fan pass l c now k (i+1) cost back wheel

/-- The rope that leads from one place to another one, and whether it goes from `a` to `b`. -/
def ropeOf (c d : Nat) : Option (Nat × Bool) := if s.ropes.isEmpty then none else roped c d s.ropes.size 0
where
  roped (c d : Nat) : Nat → Nat → Option (Nat × Bool)
    | 0,_ => none
    | k+1,i =>
      let r := s.ropes[i]!
      if r.from_ = c && r.to = d then some (i,true) else if r.back && r.to = c && r.from_ = d then some (i,false) else roped c d k (i+1)

/-- A body that jumps `climb` high gets from one place to the next one. -/
@[inline] private def rises (climb : Float) (c d : Nat) : Bool := s.climb == 0 || 1e8 < climb ||
  s.cells.floors.get! d - s.cells.floors.get! c ≤ max climb s.step || s.rooms[s.cells.rooms[d]!]!.lift.isSome || (s.ropeOf c d).isSome

/-- The costs of the ways from one place to all others, and the place before each one. The hero does not enter the places in `closed` and the rooms whose keys are missing.
With `enough` the search ends as soon as it has all costs up to this number. Greater costs are then not reliable. With `aims` it also ends at the first place whose cost is less than the
number of this place in the table. Then all costs up to this one are reliable. `climb` is the height that the body gains with its jumps, and nothing greater than the best jump of the level counts. -/
def spread (from_ : Nat) (held : List String) (closed : Nat → Bool := fun _ => false) (enough : Option Nat := none) (climb : Float := 1e9) (aims : Option Table := none) : Table × Table := Id.run do
  let far := 1000000000
  let locked := s.rooms.map fun q => !q.needs.all held.contains
  let pass (c d : Nat) : Bool := !locked[s.cells.rooms[d]!]! && !closed d && s.rises climb c d
  let mut cost := (Table.filled s.cells.size far).set from_ 0
  let mut back := Table.filled s.cells.size from_
  let mut wheel : Array (Array Nat) := (Array.replicate s.span #[]).set! 0 #[from_]
  let mut now := 0
  let mut idle := 0
  while idle < s.span do
    let l := wheel[now%s.span]!
    if l.isEmpty then idle := idle+1 else
      idle := 0
      wheel := wheel.set! (now%s.span) #[]
      for c in l do
        if cost[c]! = now then
          if let some t := aims then if now < t[c]! then return (cost,back)
          let (i,j) := (s.first[c]!,s.first[c+1]!)
          let (x,y,z) := fan pass s.steps c now (j-i) i cost back wheel
          cost := x
          back := y
          wheel := z
    if enough.any (· < now) then return (cost,back)
    now := now+1
  return (cost,back)

/-- The least cost that a way between two places can have on open ground. -/
def bound (a b : Nat) : Nat :=
  let gap (x y : Nat) : Nat := if x < y then y-x else x-y
  let (a,b) := (a%s.flat,b%s.flat)
  let (x,y) := (gap (a%s.cols) (b%s.cols),gap (a/s.cols) (b/s.cols))
  2*max x y + min x y

/-- No way between two places costs less than this number. A way on open ground can end at the first rope. -/
def atLeast (a b : Nat) : Nat := s.ropes.foldl (fun n r => min n (min (s.bound a r.from_) (s.bound a r.to))) (s.bound a b)

/-- An entry of the lists of `route`: a place and its cost in one number. A pair would need an object for each step. -/
@[inline] private def entry (c n : Nat) : Nat := c*1073741824+n

/-- Take all steps from the place `c`, whose cost is `now`, toward one goal. `rest` gives the least cost from a place to the goal, and `turn` is the number of the lists. The entries for the list `slot` go to `l`. -/
@[specialize] private def reaches (pass : Nat → Nat → Bool) (rest : Nat → Nat) (steps : @& Array Nat) (c now turn slot : @& Nat) :
    Nat → Nat → Array Nat → Table → Table → Array (Array Nat) → Array Nat × Table × Table × Array (Array Nat)
  | 0,_,l,cost,back,wheel => (l,cost,back,wheel)
  | k+1,i,l,cost,back,wheel =>
    let e := steps[i]!
    let d := e/unit
    let m := now+e%unit
    if m < cost[d]! && pass c d then
      let q := (m+rest d)%turn
      if q = slot then reaches pass rest steps c now turn slot k (i+1) (l.push (entry d m)) (cost.set d m) (back.set d c) wheel
      else reaches pass rest steps c now turn slot k (i+1) l (cost.set d m) (back.set d c) (wheel.modify q (·.push (entry d m)))
    else reaches pass rest steps c now turn slot k (i+1) l cost back wheel

/-- Each direction of each rope: the place at which it begins, the place at which it ends, and its cost. -/
private def ends : Array (Nat × Nat × Nat) := s.ropes.flatMap fun r => #[(r.from_,r.to,r.cost)] ++ if r.back then #[(r.to,r.from_,r.cost)] else #[]
/-- The numbers of `Site.links`. A way can use several ropes, so each round takes one more of them into account. -/
private def linked : Array Nat :=
  let l := s.ends
  let n := l.size
  let far := 1000000000000
  let cost (i : Nat) : Nat := (l[i]!).2.2
  let first := (Array.range (n*n)).map fun k => if k/n = k%n then cost (k/n) else far
  let gaps := (Array.range (n*n)).map fun k => s.bound (l[k/n]!).2.1 (l[k%n]!).1
  (List.range n).foldl (fun (t : Array Nat) _ => (Array.range (n*n)).map fun k =>
    let (i,j) := (k/n,k%n)
    (List.range n).foldl (fun m e => min m (cost i+gaps[i*n+e]!+t[e*n+j]!)) t[k]!) first
/-- The ropes that can shorten a way to the goal on open ground: the column and the row of the place at which each one begins, and the least cost from there over the rope to the goal. -/
private def hangs (goal : Nat) : Array (Nat × Nat × Nat) := Id.run do
  let l := s.ends
  let n := l.size
  let links := if s.links.size = n*n then s.links else s.linked
  let rest := l.map fun (_,b,_) => s.bound b goal
  let mut out := #[]
  for i in [0:n] do
    let a := (l[i]!).1
    let mut best := s.bound a goal
    let old := best
    for j in [0:n] do best := min best (links[i*n+j]!+rest[j]!)
    if best < old then out := out.push ((a%s.flat)%s.cols,(a%s.flat)/s.cols,best)
  return out

/-- The cheapest way to one goal. The search looks in the direction of the goal first, so it reads much fewer places than `spread` on a large level. The cost is the same. Without a way
it reads the whole level, unless `most` limits the cost. Without `ropes` the way uses no rope. -/
@[specialize] def route (from_ goal : Nat) (held : List String) (closed : Nat → Bool := fun _ => false) (climb : Float := 1e9) (most : Nat := 1000000000) (ropes : Bool := true) : Option (Nat × Array Nat) := Id.run do
  let far := 1000000000
  if from_ = goal then return some (0,#[])
  let locked := s.rooms.map fun q => !q.needs.all held.contains
  let (flat,cols) := (s.flat,s.cols)
  let hangs := if ropes && !s.ropes.isEmpty then s.hangs goal else #[]
  let (gx,gy) := ((goal%flat)%cols,(goal%flat)/cols)
  let rest (d : Nat) : Nat :=
    let d := if d < flat then d else d%flat
    let (x,y) := (d%cols,d/cols)
    let steps (x y gx gy : Nat) : Nat :=
      let (x,y) := (if x < gx then gx-x else x-gx,if y < gy then gy-y else y-gy)
      if x < y then 2*y+x else 2*x+y
    let n := steps x y gx gy
    if hangs.isEmpty then n else hangs.foldl (fun n (a,b,k) => min n (steps x y a b+k)) n
  let pass (c d : Nat) : Bool := !locked[s.cells.rooms[d]!]! && !closed d && s.rises climb c d && (ropes || (s.ropeOf c d).isNone)
  let mut cost := (Table.filled s.cells.size far).set from_ 0
  let mut back := Table.filled s.cells.size from_
  -- The number of the list of an entry is its cost with the least rest, modulo twice the span, because one step changes it by less than that. A rope can also lead away from the goal.
  let turn := 2*s.span + if hangs.isEmpty then 0 else s.ropes.foldl (fun n r => max n (s.bound r.from_ r.to)) 0
  let mut wheel : Array (Array Nat) := (Array.replicate turn #[]).set! (rest from_%turn) #[entry from_ 0]
  let mut now := rest from_
  let mut idle := 0
  while idle < turn && now ≤ most do
    let slot := now%turn
    let mut l := wheel[slot]!
    if l.isEmpty then idle := idle+1 else
      idle := 0
      wheel := wheel.set! slot #[]
      while h : 0 < l.size do
        let e := l[l.size-1]
        let (c,n) := (e/1073741824,e%1073741824)
        l := l.pop
        if cost[c]! = n then
          if c = goal then return some (n,Id.run do
            let mut out := #[]
            let mut c := goal
            while c != from_ do
              out := out.push c
              c := back[c]!
            return out.reverse)
          let (i,j) := (s.first[c]!,s.first[c+1]!)
          let (l',x,y,z) := reaches pass rest s.steps c n turn slot (j-i) i l cost back wheel
          l := l'
          cost := x
          back := y
          wheel := z
    now := now+1
  return none

/-- The places on the way to a goal, without the start. -/
def path (back : Table) (goal : Nat) : Array Nat := Id.run do
  let mut out := #[]
  let mut c := goal
  for _ in [0:(256*back.parts.size)] do
    if back[c]! = c then break
    out := out.push c
    c := back[c]!
  return out.reverse
end Site

/-- Work out `n` entries. A long list is prepared in parts at the same time. -/
private def spread_ {A : Type} (n : Nat) (f : Nat → A) : Array A :=
  if n < 2000 then (Array.range n).map f else
    let part := n/32+1
    let tasks := (List.range 32).map fun k => Gamelib.spawn fun _ => (Array.range' (k*part) (min part (n-k*part))).map f
    tasks.foldl (fun out t => out ++ t.get) (Array.mkEmpty n)

/-- The rooms with their neighbors, and the borders between them. -/
private def roomsOf {F : Type} (l : Sectors F) (body : Body) (name : F → String) : Array Site.Room × Array Site.Edge := Id.run do
  let n := l.rooms.length
  let kinds := (l.rooms.map (·.kind)).toArray
  let mut rooms : Array Site.Room := (l.rooms.map fun r => {
    name := r.name, floor := toFloat r.floor, ceiling := toFloat r.ceiling, door := r.kind == .door, lift := match r.kind with | .lift low => some (toFloat low) | _ => none
    hush := r.hush, hurts := r.hurts, secret := r.secret, needs := r.needs.map name, swims := (match r.kind with | .water d _ => body.eye ≤ d | _ => false), dives := (match r.kind with | .water d _ => body.height + 8 ≤ d | _ => false), flow := (match r.kind with | .water _ f => spot f | _ => ⟨0,0⟩), pieces := (r.shape.map fun c => (c.map spot).toArray).toArray}).toArray
  let edges : Array Site.Edge := l.borders.map fun e =>
    let j := e.beside.getD n
    let window := kinds[e.room]! == .window || (kinds[j]?).any (· == .window)
    {a := spot e.a, b := spot e.b, room := e.room, beside := if window then n else j, glass := if window then j else n}
  for e in edges do
    if e.beside < n && !rooms[e.room]!.next.contains e.beside then
      rooms := rooms.modify e.room fun r => {r with next := r.next.push e.beside}
  return (rooms,edges)

/-- The decks. Each one lies one level above the decks below it. -/
private def decksOf {F : Type} (l : Sectors F) : Array Site.Deck := Id.run do
  let mut decks : Array Site.Deck := #[]
  for d in l.decks do
    let (a,b,c,e) := Menu.Shape.bounds d.shape
    let (least,most) : Spot × Spot := (⟨toFloat a,toFloat b⟩,⟨toFloat c,toFloat e⟩)
    let under := decks.filter fun q => q.least.x < most.x && least.x < q.most.x && q.least.y < most.y && least.y < q.most.y
    decks := decks.push {name := d.name, floor := toFloat d.floor, under := toFloat (d.floor-d.thick), least, most, level := under.foldl (fun n q => max n (q.level+1)) 1, pieces := (d.shape.map fun c => (c.map spot).toArray).toArray}
  return decks

/-- The place on the ground at the middle of a cell. Without room for the body the cell belongs to no room. -/
private def groundCell (s : Site) (body : Body) (c : Nat) : Site.Cell :=
  let n := s.rooms.size
  let p := s.spotOf c
  match (s.feel p (toFloat body.radius) fun _ => false).bind (fun x => s.feelAt p (toFloat body.radius) x.1 (toFloat body.height) fun _ => false),s.roomAt p with
  | some (top,roof,_),some i => if roof - top < toFloat body.height then ⟨n,0,0⟩ else ⟨i,top,roof⟩
  | _,_ => ⟨n,0,0⟩

/-- The places on the decks of each level, one level after the other. -/
private def deckCells (s : Site) (body : Body) (cells : Array Site.Cell) : Array Site.Cell :=
  let n := s.rooms.size
  let levels := s.decks.foldl (fun n d => max n d.level) 0
  (Array.range levels).flatMap fun k => spread_ (s.cols*s.rows) fun c =>
    let p := s.spotOf c
    match s.decks.find? (fun d => d.level = k+1 && d.touches p 0.01),s.roomAt p with
    | some d,some i => match s.feelAt p (toFloat body.radius) d.floor (toFloat body.height) fun _ => false with
      | some (top,roof,_) => if roof - top < toFloat body.height || top == cells[c]!.floor && cells[c]!.room < n then ⟨n,0,0⟩ else ⟨i,top,roof⟩
      | none => ⟨n,0,0⟩
    | _,_ => ⟨n,0,0⟩

/-- The ropes whose two ends a body can reach. The cost of a rope compares it with a walk. -/
private def ropesOf {F : Type} (l : Sectors F) (s : Site) (pace : Rat) : Array Site.Rope :=
  (l.ropes.filterMap fun q => do
    let (a,b,low,high) := (spot q.a,spot q.b,toFloat q.low,toFloat q.high)
    let (c,d) := (← s.stand a (some low),← s.stand b (some high))
    let size := ((a.far b)*(a.far b)+(high-low)*(high-low)).sqrt
    return {name := q.name, a, b, low, high, speed := toFloat q.speed, back := q.back, free := q.free, from_ := c, to := d
            cost := max 1 (min 4000 (size/8*toFloat pace/max 0.01 (toFloat q.speed)).ceil.toUInt64.toNat)}).toArray

/-- Prepare a level for the simulation. `climb` is the height that a body gains with its best jump. With it the ways also lead up ledges and over gaps.
`pace` is the way of a walking body in one tick. It tells whether a rope is faster than a walk, and whether a body can swim against a current. A swimmer has half of this speed. -/
def site {F : Type} (l : Sectors F) (body : Body) (name : F → String) (climb : Rat := 0) (pace : Rat := 6) : Site := Id.run do
  let n := l.rooms.length
  let (rooms,edges) := roomsOf l body name
  let (a,b,c,d) := Menu.Shape.bounds (l.rooms.flatMap (·.shape))
  let left := (toFloat a/Site.coarse).floor*Site.coarse - Site.coarse
  let low := (toFloat b/Site.coarse).floor*Site.coarse - Site.coarse
  let wide := ((toFloat c-left)/Site.coarse).ceil.toUInt64.toNat + 1
  let high := ((toFloat d-low)/Site.coarse).ceil.toUInt64.toNat + 1
  let half := Site.coarse/2
  let middle (k : Nat) : Spot := ⟨left+Site.coarse*(k%wide).real+half,low+Site.coarse*(k/wide).real+half⟩
  -- A cell lies in a circle of this radius around its middle.
  let ring := half*1.42
  let near := spread_ (wide*high) fun k => (Array.range edges.size).filter fun i => edges[i]!.near (middle k) (ring + Site.reach)
  let inside := spread_ (wide*high) fun k =>
    let l := near[k]!
    let around := l.filterMap fun i => if edges[i]!.near (middle k) ring then some edges[i]!.room else none
    (Array.range n).filter fun i => around.contains i || rooms[i]!.holds (middle k)
  let (cols,rows) := (wide*8,high*8)
  let plain : Site := {body, pace := toFloat pace, size := toFloat body.height, step := toFloat body.step, radius := toFloat body.radius, rooms, edges, lines := edges.foldl (fun l e => (((l.push e.a.x).push e.a.y).push e.b.x).push e.b.y) .empty, left, low, wide, high, near, inside, cols, rows, cells := {}, climb := toFloat climb}
  let decks := decksOf l
  let panels : Array Site.Panel := (l.panels.map fun p => {a := spot p.a, b := spot p.b, low := toFloat p.low, high := toFloat p.high, clear := p.clear}).toArray
  let wideReach := ring + Site.reach
  let near_ (f : Spot → Bool) (k : Nat) : Bool := f (middle k)
  let over := if decks.isEmpty then #[] else (Array.range (wide*high)).map fun k => (Array.range decks.size).filter fun i => near_ (decks[i]!.touches · wideReach) k
  let fences := if panels.isEmpty then #[] else (Array.range (wide*high)).map fun k => (Array.range panels.size).filter fun i =>
    near_ (fun p => let f := panels[i]!; Site.Edge.far {a := f.a, b := f.b, room := 0, beside := 0, glass := 0} p ≤ wideReach) k
  let plain := {plain with decks, panels, over, fences}
  let cells := spread_ (cols*rows) (groundCell plain body)
  let s := {plain with cells := Site.Grid.of (cells ++ deckCells plain body cells)}
  let ropes := ropesOf l s pace
  let s := {s with ropes, span := ropes.foldl (fun n (r : Site.Rope) => max n (r.cost+1)) 25, pools := rooms.any (·.swims), gated := rooms.any fun r => !r.needs.isEmpty || r.lift.isSome}
  let gates := (Array.range edges.size).filter fun i => let e := edges[i]!; e.beside < n && rooms[e.room]!.door
  let s := {s with links := s.linked, gates, waters := if !s.pools then #[] else (Array.range s.flat).filter fun c => let r := s.cells.rooms[c]!; r < n && rooms[r]!.swims}
  let steps := spread_ s.cells.size fun c => if s.cells[c]!.room < n then
      (if ropes.isEmpty then s.stepsOf c else s.stepsOf c ++ ropes.flatMap fun r => (if r.from_ = c then #[r.to*Site.unit+r.cost] else #[]) ++ if r.back && r.to = c then #[r.from_*Site.unit+r.cost] else #[])
    else #[]
  let first := steps.foldl (fun (l : Array Nat × Nat) x => (l.1.push l.2,l.2+x.size)) (Array.mkEmpty (steps.size+1),0)
  return {s with steps := steps.foldl (· ++ ·) #[], first := first.1.push first.2}

end Gamelib.Sectors
