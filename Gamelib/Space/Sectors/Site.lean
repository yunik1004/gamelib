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
def sub (a b : Spot) : Spot := ⟨a.x-b.x,a.y-b.y⟩
def add (a b : Spot) : Spot := ⟨a.x+b.x,a.y+b.y⟩
def scale (k : Float) (a : Spot) : Spot := ⟨k*a.x,k*a.y⟩
def dot (a b : Spot) : Float := a.x*b.x+a.y*b.y
def cross (a b : Spot) : Float := a.x*b.y-a.y*b.x
def size (a : Spot) : Float := (a.dot a).sqrt
def far (a b : Spot) : Float := (a.sub b).size
def unit (a : Spot) : Spot := let n := a.size; if n < 1e-9 then ⟨0,0⟩ else a.scale (1/n)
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
  /-- No step costs as much as this number. -/
  span : Nat := 16
  /-- The cost of the fastest rope in 256 parts of the cost of a straight way on open ground. -/
  haste : Nat := 256
  /-- Some room has water in which bodies swim. -/
  pools : Bool := false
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

/-- The point lies on the inner side of the last `n` sides of a piece. `b` is the end of the side before them. This loop runs for each step of each body, so it makes no object. -/
private def within (c : @& Array Spot) (x y slack : Float) : Nat → Spot → Bool
  | 0,_ => true
  | n+1,b =>
    let a := c[n]!
    if (b.x-a.x)*(y-a.y)-(b.y-a.y)*(x-a.x) < -slack then false else within c x y slack n a
def Room.holds (r : Room) (p : Spot) : Bool := r.pieces.any fun c => within c p.x p.y slack c.size c[0]!

/-- The distance of a point from an edge. -/
def Edge.far (e : Edge) (p : Spot) : Float :=
  let v := e.b.sub e.a
  let t := max 0 (min 1 ((p.sub e.a).dot v/v.dot v))
  p.far (e.a.add (v.scale t))

variable (s : Site)

private def bin (p : Spot) : Option Nat :=
  let x := ((p.x-s.left)/coarse).floor
  let y := ((p.y-s.low)/coarse).floor
  if x < 0 || y < 0 || s.wide.real ≤ x || s.high.real ≤ y then none else some (y.toUInt64.toNat*s.wide + x.toUInt64.toNat)

/-- The number of the room at a point. -/
def roomAt (p : Spot) : Option Nat := do (s.inside[← s.bin p]?.getD #[]).find? fun i => s.rooms[i]!.holds p

/-- What a circle touches: the highest floor, the lowest ceiling and the lowest floor. `none` means a wall. `shut` tells whether a door is closed. A lift counts as a floor
at any height between its ends. -/
def feel (p : Spot) (radius : Float) (shut : Nat → Bool) : Option (Float × Float × Float) := Id.run do
  let some i := s.roomAt p | return none
  let r := s.rooms[i]!
  if r.door && shut i then return none
  let mut top := r.floor
  let mut roof := r.ceiling
  let mut low := r.lift.getD r.floor
  let list := if radius ≤ reach then (s.bin p).bind (s.near[·]?) |>.getD #[] else Array.range s.edges.size
  for k in list do
    let e := s.edges[k]!
    if e.far p < radius - slack then
      if s.rooms.size ≤ e.beside then return none
      let q := s.rooms[e.beside]!
      if q.door && shut e.beside then return none
      top := match q.lift with | some _ => top | none => max top q.floor
      roof := min roof q.ceiling
      low := min low (q.lift.getD q.floor)
  return some (top,roof,low)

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

/-- Like `feel` for a body whose feet are at the height `z`. A deck that the body can step on is a floor, and one above it is a ceiling. A panel beside the body is a wall. -/
def feelAt (p : Spot) (radius z height : Float) (shut : Nat → Bool) : Option (Float × Float × Float) := do
  let (top,roof,low) ← s.feel p radius shut
  if !s.layered then return (top,roof,low)
  let k := (s.bin p).getD s.near.size
  let all := radius ≤ reach
  let mut top := top
  let mut roof := roof
  let mut wall := false
  for i in (if all then s.over[k]?.getD #[] else Array.range s.decks.size) do
    let d := s.decks[i]!
    if d.touches p radius then
      if d.floor ≤ z + s.step + 0.01 then top := max top d.floor else roof := min roof d.under
  for i in (if all then s.fences[k]?.getD #[] else Array.range s.panels.size) do
    let f := s.panels[i]!
    if z + s.step + 0.01 < f.high && f.low < z + height then
      let v := f.b.sub f.a
      let t := max 0 (min 1 ((p.sub f.a).dot v/v.dot v))
      if p.far (f.a.add (v.scale t)) < radius-slack then wall := true
  if wall then none else return (top,roof,low)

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
  let p := vx*s.lines.get! (4*i+1) - vy*s.lines.get! (4*i) - c
  let q := vx*s.lines.get! (4*i+3) - vy*s.lines.get! (4*i+2) - c
  (1e-3 < p && 1e-3 < q) || (p < -1e-3 && q < -1e-3)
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

/-- An eye at height `eye` sees a part of a body between `low` and `high`. On a large level only the edges near the line count. An edge that two parts of the line find changes nothing the second time. -/
def sees (a : Spot) (eye : Float) (b : Spot) (low high : Float) (shut : Nat → Bool) : Bool := Id.run do
  let v := b.sub a
  -- A point each 64 units is less than 123 units away from the middle of a cell that lists each edge on its part of the line, and a cell lists all edges up to 138 units away.
  let n := (v.size/64).ceil.toUInt64.toNat + 1
  if s.edges.size < 48*n || 4096 < n then return s.seesAll a eye b low high shut
  let mut l := low - eye
  let mut h := high - eye
  let mut last := s.near.size
  for i in [0:n+1] do
    match s.bin (a.add (v.scale (i.real/n.real))) with
    | none => return s.seesAll a eye b low high shut
    | some k =>
      if k != last then
        last := k
        for i in s.near[k]?.getD #[] do
          if !s.beside v.x v.y (v.x*a.y - v.y*a.x) i then
            match s.through a v eye shut s.edges[i]! l h with
            | none => return false
            | some (x,y) =>
              l := x
              h := y
  return l < h && s.some_ a eye b l h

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
/-- The nearest standing place around a point. A body near an edge names its height `z`, so the places on its own floor win. A body in the air gets the highest place under it. -/
def stand (p : Spot) (z : Option Float := none) : Option Nat := do
  let c ← s.cellAt p
  let around := (List.range 5).flatMap fun j => (List.range 5).filterMap fun i =>
    let (x,y) := (c%s.cols+i,c/s.cols+j)
    if x < 2 || y < 2 || s.cols + 2 ≤ x || s.rows + 2 ≤ y then none else some ((y-2)*s.cols+x-2)
  let around := if s.cells.size ≤ s.flat then around else (List.range (s.cells.size/s.flat)).flatMap fun k => around.map (k*s.flat + ·)
  let good := around.filter fun k => s.cells[k]!.room < s.rooms.size
  let same := good.filter fun k => z.any fun z => (s.cells[k]!.floor - z).abs ≤ s.step
  let good := if !same.isEmpty then same else if s.climb == 0 && !s.layered then good else match z with
    | none => let l := good.filter (· < s.flat); if l.isEmpty then good else l
    | some z =>
      let under := good.filter fun k => s.cells[k]!.floor ≤ z + s.step
      let top := under.foldl (fun n k => max n s.cells[k]!.floor) (-1e18)
      if under.isEmpty then good else under.filter fun k => top - s.step ≤ s.cells[k]!.floor
  good.foldl (fun b k => match b with | none => some k | some b => if (s.spotOf k).far p < (s.spotOf b).far p then some k else some b) none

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
                  if clear then out := out.push (e*unit + min 15 (cost*k + (if s.step < b.floor-a.floor then 3 else 1)) )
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
def ropeOf (c d : Nat) : Option (Nat × Bool) := if s.ropes.isEmpty then none else (List.range s.ropes.size).findSome? fun i =>
  let r := s.ropes[i]!
  if r.from_ = c && r.to = d then some (i,true) else if r.back && r.to = c && r.from_ = d then some (i,false) else none

/-- A body that jumps `climb` high gets from one place to the next one. -/
@[inline] private def rises (climb : Float) (c d : Nat) : Bool := s.climb == 0 || 1e8 < climb ||
  s.cells[d]!.floor - s.cells[c]!.floor ≤ max climb s.step || s.rooms[s.cells[d]!.room]!.lift.isSome || (s.ropeOf c d).isSome

/-- The costs of the ways from one place to all others, and the place before each one. The hero does not enter the places in `closed` and the rooms whose keys are missing.
With `enough` the search ends as soon as it has all costs up to this number. Greater costs are then not reliable. `climb` is the height that the body gains with its jumps, and nothing greater than the best jump of the level counts. -/
def spread (from_ : Nat) (held : List String) (closed : Nat → Bool := fun _ => false) (enough : Option Nat := none) (climb : Float := 1e9) : Table × Table := Id.run do
  let far := 1000000000
  let locked := s.rooms.map fun q => !q.needs.all held.contains
  let pass (c d : Nat) : Bool := !locked[s.cells[d]!.room]! && !closed d && s.rises climb c d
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

/-- The least cost with all ropes taken into account. -/
@[inline] private def least (a b : Nat) : Nat := if s.haste = 256 then s.bound a b else s.bound a b*s.haste/256

/-- The cheapest way to one goal. The search looks in the direction of the goal first, so it reads much fewer places than `spread` on a large level. The cost is the same. Without a way
it reads the whole level, unless `most` limits the cost. Without `ropes` the way uses no rope. -/
def route (from_ goal : Nat) (held : List String) (closed : Nat → Bool := fun _ => false) (climb : Float := 1e9) (most : Nat := 1000000000) (ropes : Bool := true) : Option (Nat × Array Nat) := Id.run do
  let far := 1000000000
  if from_ = goal then return some (0,#[])
  let locked := s.rooms.map fun q => !q.needs.all held.contains
  let mut cost := (Table.filled s.cells.size far).set from_ 0
  let mut back := Table.filled s.cells.size from_
  -- An entry holds a place and its cost. The number of its list is the cost with the bound, modulo twice the span, because one step changes it by less than that.
  let turn := 2*s.span
  let mut wheel : Array (Array (Nat × Nat)) := (Array.replicate turn #[]).set! (s.least from_ goal%turn) #[(from_,0)]
  let mut now := s.least from_ goal
  let mut idle := 0
  while idle < turn && now ≤ most do
    let mut l := wheel[now%turn]!
    if l.isEmpty then idle := idle+1 else
      idle := 0
      while h : 0 < l.size do
        let (c,n) := l[l.size-1]
        l := l.pop
        wheel := wheel.set! (now%turn) #[]
        if cost[c]! = n then
          if c = goal then return some (n,Id.run do
            let mut out := #[]
            let mut c := goal
            while c != from_ do
              out := out.push c
              c := back[c]!
            return out.reverse)
          for i in [s.first[c]!:s.first[c+1]!] do
            let e := s.steps[i]!
            let d := e/unit
            let m := n+e%unit
            if m < cost[d]! && !locked[s.cells[d]!.room]! && !closed d && s.rises climb c d && (ropes || (s.ropeOf c d).isNone) then
              cost := cost.set d m
              back := back.set d c
              let k := m+s.least d goal
              if k%turn = now%turn then l := l.push (d,m) else wheel := wheel.modify (k%turn) (·.push (d,m))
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
  let near := spread_ (wide*high) fun k => (Array.range edges.size).filter fun i => edges[i]!.far (middle k) ≤ ring + Site.reach
  let inside := spread_ (wide*high) fun k =>
    let l := near[k]!
    let around := l.filterMap fun i => if edges[i]!.far (middle k) ≤ ring then some edges[i]!.room else none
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
  let s := {s with ropes, span := ropes.foldl (fun n (r : Site.Rope) => max n (r.cost+1)) 16, haste := ropes.foldl (fun n (r : Site.Rope) => min n (256*r.cost/max 1 (s.bound r.from_ r.to))) 256, pools := rooms.any (·.swims)}
  let steps := spread_ s.cells.size fun c => if s.cells[c]!.room < n then
      (if ropes.isEmpty then s.stepsOf c else s.stepsOf c ++ ropes.flatMap fun r => (if r.from_ = c then #[r.to*Site.unit+r.cost] else #[]) ++ if r.back && r.to = c then #[r.from_*Site.unit+r.cost] else #[])
    else #[]
  let first := steps.foldl (fun (l : Array Nat × Nat) x => (l.1.push l.2,l.2+x.size)) (Array.mkEmpty (steps.size+1),0)
  return {s with steps := steps.foldl (· ++ ·) #[], first := first.1.push first.2}

end Gamelib.Sectors
