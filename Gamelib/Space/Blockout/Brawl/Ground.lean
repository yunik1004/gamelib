import Gamelib.Core.Decimal
import Gamelib.Space.Blockout.Fight
import Gamelib.Verification.Balance.Sample

/-! Read the floor, the pits and the walls of a room from its solids, with the shortest ways and the lines of sight between all places. -/

namespace Gamelib.Blockout.Brawl

/-- The room from above in cells of one meter: walls, edges, pits and floor, the next step of the shortest way between all cells and the free lines
of sight between them. An edge is a place beside a wall where nobody can stand. -/
structure Ground where
  low : Vec := {}
  wide : Nat := 0
  deep : Nat := 0
  kind : ByteArray := .empty
  /-- For a goal and a cell: zero without a way, or the number of the direction plus one. -/
  turn : ByteArray := .empty
  sight : ByteArray := .empty
  deriving Inhabited

namespace Ground
variable (g : Ground)

/-- The number of cells. -/
def size : Nat := g.wide*g.deep

/-- The cell of a place. The result is `size` outside the room. -/
def cell (p : Vec) : Nat :=
  let x := p.x - g.low.x + 0.5
  let y := p.y - g.low.y + 0.5
  if x < 0 || y < 0 then g.size else
    let (i,j) := (x.toUInt64.toNat,y.toUInt64.toNat)
    if i < g.wide && j < g.deep then j*g.wide + i else g.size

def middle (k : Nat) : Vec := ⟨g.low.x + (k % g.wide).real,g.low.y + (k / g.wide).real,0⟩

private def byte (a : ByteArray) (i : Nat) : UInt8 := if h : i < a.size then a[i] else 0

/-- A body can stand here. -/
def floor (p : Vec) : Bool := byte g.kind (g.cell p) == 3
/-- Nothing is below this place, but a dash or a missile can cross it. -/
def pit (p : Vec) : Bool := byte g.kind (g.cell p) == 2
/-- A missile stops here. Places outside the room are walls too. -/
def wall (p : Vec) : Bool := byte g.kind (g.cell p) == 0
/-- A free line of sight between two places on the floor. -/
def sees (a b : Vec) : Bool := byte g.sight (g.cell a*g.size + g.cell b) == 1

private def ways : Array (Int × Int) := #[(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)]

/-- The next place on the shortest way over the floor, or `none` without a way or at the goal. -/
def next? (from_ goal : Vec) : Option Vec :=
  let k := g.cell from_
  match byte g.turn (g.cell goal*g.size + k) with
  | 0 => none
  | n => (ways[n.toNat-1]?).map fun (x,y) => g.middle k + ⟨.ofInt x,.ofInt y,0⟩

/-- Go straight for this distance and stop before the first place without a floor. -/
def slide (p dir : Vec) (length : Float) : Vec := Id.run do
  let e := dir.flat
  if e.length < 1e-6 then return p
  let e := e.unit
  let mut last := p
  let count := parts (length/0.25) 400
  for i in [0:count] do
    let q := p + e.scale (min length ((i+1).real*0.25))
    if !g.floor q then return last
    last := q
  return last

/-- Take one step. Beside a wall the step keeps the part along the wall. -/
def step (p dir : Vec) (length : Float) : Vec :=
  let d := dir.flat
  if d.length < 1e-6 then p else
  let d := d.unit.scale length
  if g.floor (p + d) then p + d
  else if g.floor (p + ⟨d.x,0,0⟩) then p + ⟨d.x,0,0⟩
  else if g.floor (p + ⟨0,d.y,0⟩) then p + ⟨0,d.y,0⟩
  else p

/-- The end of a dash. It crosses pits, stops before walls and ends on a floor. -/
def leap (p dir : Vec) (length : Float) : Vec := Id.run do
  let e := dir.flat
  if e.length < 1e-6 then return p
  let e := e.unit
  let mut last := p
  for i in [0:parts (length/0.25) 400] do
    let q := p + e.scale (min length ((i+1).real*0.25))
    if g.floor q then last := q else if !g.pit q then return last
  return last

/-- The end of a push, and whether it met a wall or a pit. -/
def shove (p dir : Vec) (length : Float) : Vec × Bool × Bool := Id.run do
  let e := dir.flat
  if e.length < 1e-6 then return (p,false,false)
  let e := e.unit
  let mut last := p
  for i in [0:parts (length/0.25) 400] do
    let q := p + e.scale (min length ((i+1).real*0.25))
    if g.pit q then return (last,false,true)
    if !g.floor q then return (last,true,false)
    last := q
  return (last,false,false)

/-- The share of floor cells from which nobody sees a player who stands at `p`. Without a floor the share is zero. -/
def cover (p : Vec) : Float :=
  let cells := (List.range g.size).filter fun k => g.floor (g.middle k)
  if cells.isEmpty then 0 else (cells.countP fun k => !g.sees (g.middle k) p).real/cells.length.real
end Ground

/-- Read the ground of a level from above. Each of the `seeds` starts a search for the floor, so list a place on each island. A person can stand on a cell if the body fits
in its middle, so make each passage and each pit at least two meters wide. A smaller pit is no pit here. The lines of sight need time and memory with the square of the number of cells. A room of 20 by 20 meters is no problem. -/
def survey (level : Blockout) (seeds : List Vec) (radius : Float := 40) : Ground := Id.run do
  let some origin := seeds.head? | return {}
  let first := level.nav origin radius
  let mut nav := first
  for s in seeds.drop 1 do
    let k := nav.key s
    if !nav.floor.contains k then
      let more := level.nav ⟨origin.x + .ofInt k.1,origin.y + .ofInt k.2,s.z⟩ radius
      for (q,z) in more.floor.toList do
        let to := (k.1+q.1,k.2+q.2)
        if !nav.floor.contains to then nav := {nav with floor := nav.floor.insert to z}
      for (a,b) in more.shut.toList do
        nav := {nav with shut := nav.shut.insert ((k.1+a.1,k.2+a.2),(k.1+b.1,k.2+b.2))}
  let keys := nav.floor.toList.map (·.1)
  let some one := keys.head? | return {}
  let (x0,x1,y0,y1) := keys.foldl (init := (one.1,one.1,one.2,one.2)) fun (a,b,c,d) (x,y) => (min a x,max b x,min c y,max d y)
  let (x0,y0) := (x0-1,y0-1)
  let wide := (x1+2-x0).toNat
  let deep := (y1+2-y0).toNat
  let size := wide*deep
  let low : Vec := ⟨origin.x + .ofInt x0,origin.y + .ofInt y0,0⟩
  let at_ (k : Nat) : Int × Int := (x0 + (k % wide : Nat),y0 + (k / wide : Nat))
  let number (k : Int × Int) : Nat := (k.2-y0).toNat*wide + (k.1-x0).toNat
  let mut kind := ByteArray.emptyWithCapacity size
  for k in [0:size] do
    let q := at_ k
    let p := nav.place q
    kind := kind.push <|
      if nav.floor.contains q then 3
      else if !level.sees (p + ⟨0,0,1⟩) (p + ⟨0,0,1.06⟩) then 0
      else if level.sees (p + ⟨0,0,1⟩) (p - ⟨0,0,1.5⟩) then 2 else 1
  -- The ways: spread from each goal over the links of the floor.
  let dirs := Ground.ways
  let links : Array (Array (Nat × Nat × Float)) := (Array.range size).map fun k =>
    let q := at_ k
    if !nav.floor.contains q then #[] else
    let near := nav.links q
    dirs.zipIdx.filterMap fun ((x,y),i) =>
      let to := (q.1+x,q.2+y)
      let free := if x = 0 || y = 0 then near.contains to else
        near.contains (q.1+x,q.2) && near.contains (q.1,q.2+y) &&
          (nav.links (q.1+x,q.2)).contains to && (nav.links (q.1,q.2+y)).contains to
      -- The way back from `to` has the opposite direction.
      let back := (dirs.findIdx? (· == (-x,-y))).getD 0
      if free then some (number to,back+1,if x = 0 || y = 0 then 1 else 1.4142135623730951) else none
  let row (scene : Array Scene) (goal : Nat) : ByteArray × ByteArray := Id.run do
    let mut turn : ByteArray := ⟨Array.replicate size 0⟩
    let mut sight : ByteArray := ⟨Array.replicate size 0⟩
    if Ground.byte kind goal != 3 then return (turn,sight)
    let mut far : FloatArray := ⟨Array.replicate size 1e9⟩
    far := far.set! goal 0
    let mut queue := #[goal]
    let mut i := 0
    while h : i < queue.size do
      let k := queue[i]
      let d := far.get! k
      for (to,back,way) in links.getD k #[] do
        if d + way + 1e-6 < far.get! to then
          far := far.set! to (d + way)
          turn := turn.set! to back.toUInt8
          queue := queue.push to
      i := i+1
    -- A line of sight has no direction, so half of them are enough.
    let p := nav.place (at_ goal) + ⟨0,0,1.2⟩
    for k in [goal:size] do
      if Ground.byte kind k == 3 && Scene.clear scene p (nav.place (at_ k) + ⟨0,0,1.2⟩) then sight := sight.set! k 1
    return (turn,sight)
  -- Each task has its own copy of the solids.
  let rows := Lab.sweepWith size (fun _ => Scene.blocks level) row
  let mut turn := ByteArray.emptyWithCapacity (size*size)
  let mut sight := ByteArray.emptyWithCapacity (size*size)
  for (a,b) in rows do
    turn := turn ++ a
    sight := sight ++ b
  for a in [0:size] do
    for b in [a+1:size] do
      if Ground.byte sight (a*size+b) == 1 then sight := sight.set! (b*size+a) 1
  return {low,wide,deep,kind,turn,sight}

end Gamelib.Blockout.Brawl
