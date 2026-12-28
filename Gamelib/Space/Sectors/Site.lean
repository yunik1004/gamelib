import Gamelib.Core.Decimal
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
  pieces : Array (Array Spot)
  /-- The rooms that share an opening with it. -/
  next : Array Nat := #[]
  deriving Repr, Inhabited

/-- A place on the grid where the hero can stand. `room` is the number of rooms if nobody can stand there. -/
structure Site.Cell where
  room : Nat
  floor : Float
  ceiling : Float
  deriving Repr, Inhabited

structure Site where
  body : Body
  /-- The height, the step and the radius of the body. -/
  size : Float
  step : Float
  radius : Float
  rooms : Array Site.Room
  edges : Array Site.Edge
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
  cells : Array Site.Cell
  /-- The steps from each place, with the floors, the ceilings and the lifts taken into account but not the keys. An entry is the next place multiplied by 16, plus the cost of the step. -/
  steps : Array (Array Nat) := #[]
  deriving Inhabited

namespace Site

/-- The length of a coarse and of a fine cell, and the greatest radius that the coarse grid serves. -/
def coarse : Float := 128
def fine : Float := 16
def reach : Float := 48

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

/-- An eye at height `eye` sees a part of a body between `low` and `high`. -/
def sees (a : Spot) (eye : Float) (b : Spot) (low high : Float) (shut : Nat → Bool) : Bool := Id.run do
  let v := b.sub a
  let mut l := low - eye
  let mut h := high - eye
  for e in s.edges do
    let w := e.b.sub e.a
    let k := v.cross w
    if k != 0 then
      let d := e.a.sub a
      let t := d.cross w/k
      if 0 < t && t < 1 then
        let u := d.cross v/k
        if 0 ≤ u && u ≤ 1 then
          let j := min e.beside e.glass
          if s.rooms.size ≤ j then return false
          let (q,r) := (s.rooms[j]!,s.rooms[e.room]!)
          if (q.door && shut j) || (r.door && shut e.room) then return false
          l := max l ((max q.floor r.floor - eye)/t)
          h := min h ((min q.ceiling r.ceiling - eye)/t)
          if h ≤ l then return false
  return l < h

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
def spotOf (c : Nat) : Spot := ⟨s.left+fine*(c%s.cols).real,s.low+fine*(c/s.cols).real⟩
/-- The nearest standing place around a point. A body near an edge names its height `z`, so the places on its own floor win. -/
def stand (p : Spot) (z : Option Float := none) : Option Nat := do
  let c ← s.cellAt p
  let around := (List.range 5).flatMap fun j => (List.range 5).filterMap fun i =>
    let (x,y) := (c%s.cols+i,c/s.cols+j)
    if x < 2 || y < 2 || s.cols + 2 ≤ x || s.rows + 2 ≤ y then none else some ((y-2)*s.cols+x-2)
  let good := around.filter fun k => s.cells[k]!.room < s.rooms.size
  let same := good.filter fun k => z.any fun z => (s.cells[k]!.floor - z).abs ≤ s.step
  let good := if same.isEmpty then good else same
  good.foldl (fun b k => match b with | none => some k | some b => if (s.spotOf k).far p < (s.spotOf b).far p then some k else some b) none

/-- The body fits through the step from one standing place to the next one. Keys are another question. -/
def fits (a b : Cell) : Bool :=
  b.room < s.rooms.size && (let q := s.rooms[b.room]!
    (b.floor ≤ a.floor + s.step || (q.lift.any (· ≤ a.floor + s.step))) &&
    s.size ≤ min a.ceiling b.ceiling - max b.floor (if q.lift.isSome then b.floor else a.floor))

/-- The steps from a place, the straight ones first. A straight step costs two and a diagonal one three. A floor that hurts costs four times as much. -/
def stepsOf (c : Nat) : Array Nat :=
  let a := s.cells[c]!
  let (x,y) := (c%s.cols,c/s.cols)
  if 0 < x && 0 < y && x+1 < s.cols && y+1 < s.rows then
    #[(c+1,2),(c-1,2),(c+s.cols,2),(c-s.cols,2),(c+1+s.cols,3),(c+1-s.cols,3),(c-1+s.cols,3),(c-1-s.cols,3)].filterMap fun (d,n) =>
      let b := s.cells[d]!
      if s.fits a b then some (d*16 + if s.rooms[b.room]!.hurts = 0 then n else 4*n) else none
  else #[]

/-- Take all steps from the place `c`, whose cost is `now`. `pass` tells whether the hero can enter a place. -/
@[specialize] private def fan (pass : Nat → Bool) (l : @& Array Nat) (c now : @& Nat) : Nat → Nat → Array Nat → Array Nat → Array (Array Nat) → Array Nat × Array Nat × Array (Array Nat)
  | 0,_,cost,back,wheel => (cost,back,wheel)
  | k+1,i,cost,back,wheel =>
    let e := l[i]!
    let d := e/16
    let n := now+e%16
    if n < cost[d]! && pass d then fan pass l c now k (i+1) (cost.set! d n) (back.set! d c) (wheel.modify (n%16) (·.push d))
    else fan pass l c now k (i+1) cost back wheel

/-- The costs of the ways from one place to all others, and the place before each one. The hero does not enter the places in `closed` and the rooms whose keys are missing. -/
def spread (from_ : Nat) (held : List String) (closed : Nat → Bool := fun _ => false) : Array Nat × Array Nat := Id.run do
  let far := 1000000000
  let locked := s.rooms.map fun q => !q.needs.all held.contains
  let pass (d : Nat) : Bool := !locked[s.cells[d]!.room]! && !closed d
  let mut cost := (Array.replicate s.cells.size far).set! from_ 0
  let mut back := Array.replicate s.cells.size from_
  let mut wheel : Array (Array Nat) := (Array.replicate 16 #[]).set! 0 #[from_]
  let mut now := 0
  let mut idle := 0
  while idle < 16 do
    let l := wheel[now%16]!
    if l.isEmpty then idle := idle+1 else
      idle := 0
      wheel := wheel.set! (now%16) #[]
      for c in l do
        if cost[c]! = now then
          let steps := match s.steps[c]? with | some l => if l.isEmpty then s.stepsOf c else l | none => s.stepsOf c
          let (x,y,z) := fan pass steps c now steps.size 0 cost back wheel
          cost := x
          back := y
          wheel := z
    now := now+1
  return (cost,back)

/-- The places on the way to a goal, without the start. -/
def path (back : Array Nat) (goal : Nat) : Array Nat := Id.run do
  let mut out := #[]
  let mut c := goal
  for _ in [0:back.size] do
    if back[c]! = c then break
    out := out.push c
    c := back[c]!
  return out.reverse
end Site

/-- Prepare a level for the simulation. -/
def site {F : Type} (l : Sectors F) (body : Body) (name : F → String) : Site := Id.run do
  let n := l.rooms.length
  let kinds := (l.rooms.map (·.kind)).toArray
  let mut rooms : Array Site.Room := (l.rooms.map fun r => {
    name := r.name, floor := toFloat r.floor, ceiling := toFloat r.ceiling, door := r.kind == .door, lift := match r.kind with | .lift low => some (toFloat low) | _ => none
    hush := r.hush, hurts := r.hurts, secret := r.secret, needs := r.needs.map name, pieces := (r.shape.map fun c => (c.map spot).toArray).toArray}).toArray
  let edges : Array Site.Edge := l.borders.map fun e =>
    let j := e.beside.getD n
    let window := kinds[e.room]! == .window || (kinds[j]?).any (· == .window)
    {a := spot e.a, b := spot e.b, room := e.room, beside := if window then n else j, glass := if window then j else n}
  for e in edges do
    if e.beside < n && !rooms[e.room]!.next.contains e.beside then
      rooms := rooms.modify e.room fun r => {r with next := r.next.push e.beside}
  let (a,b,c,d) := Menu.Shape.bounds (l.rooms.flatMap (·.shape))
  let left := (toFloat a/Site.coarse).floor*Site.coarse - Site.coarse
  let low := (toFloat b/Site.coarse).floor*Site.coarse - Site.coarse
  let wide := ((toFloat c-left)/Site.coarse).ceil.toUInt64.toNat + 1
  let high := ((toFloat d-low)/Site.coarse).ceil.toUInt64.toNat + 1
  let half := Site.coarse/2
  let middle (k : Nat) : Spot := ⟨left+Site.coarse*(k%wide).real+half,low+Site.coarse*(k/wide).real+half⟩
  -- A cell lies in a circle of this radius around its middle.
  let ring := half*1.42
  let near := (Array.range (wide*high)).map fun k => (Array.range edges.size).filter fun i => edges[i]!.far (middle k) ≤ ring + Site.reach
  let inside := (Array.range (wide*high)).map fun k => (Array.range n).filter fun i => rooms[i]!.holds (middle k) || edges.any fun e => e.room = i && e.far (middle k) ≤ ring
  let (cols,rows) := (wide*8,high*8)
  let plain : Site := {body, size := toFloat body.height, step := toFloat body.step, radius := toFloat body.radius, rooms, edges, left, low, wide, high, near, inside, cols, rows, cells := #[]}
  let cells := (Array.range (cols*rows)).map fun c =>
    let p := plain.spotOf c
    match plain.feel p (toFloat body.radius) (fun _ => false),plain.roomAt p with
    | some (top,roof,_),some i => if roof - top < toFloat body.height then ⟨n,0,0⟩ else ⟨i,top,roof⟩
    | _,_ => ⟨n,0,0⟩
  let s := {plain with cells}
  return {s with steps := (Array.range cells.size).map fun c => if s.cells[c]!.room < n then s.stepsOf c else #[]}

end Gamelib.Sectors
