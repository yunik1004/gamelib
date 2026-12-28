import Gamelib.Core.Decimal
import Gamelib.Space.Blockout.Crew.Bound.Model

/-! The level of a crew as cells for `Crew.chart`: the limits of the bodies, the use of each solid, the blocked cells, the rooms between doors and presses, and the borders of the rooms. -/

namespace Gamelib.Blockout.Crew.Bound

/-! ## Solids -/

/-- The solid has its own movement. -/
def moves (s : Solid) : Bool := (s.drive matches .spin ..) || (s.drive matches .swing ..) || (s.drive matches .path ..)

/-- The solid reacts to forces. -/
def loose (s : Solid) : Bool := s.drive matches .free ..

/-- Half of the size of a solid. A shape that is no box counts with its greatest reach. -/
def half (s : Solid) : Vec := match s.shape with | .box v => v.scale 0.5 | shape => ⟨shape.reach,shape.reach,shape.reach⟩

/-- Stop at the first solid for which the chart has no rule. -/
def check (g : Blockout) : Except Unknown Unit := do
  for s in g.solids do
    let plain := s.turns.isEmpty && s.launch == 0 && s.breaks.isNone && s.gone.isNone && s.toss.isNone && (s.shape matches .box _)
    match s.kind with
    | .item armor flight => if 0 < armor || 0 < flight || s.drive != .still then throw (.solid s.name)
    | .block | .cloud =>
      if s.hurts then
        if 0 < s.launch || !(s.drive == .still || moves s) then throw (.solid s.name)
      else if !plain || !(s.drive == .still || loose s) then throw (.solid s.name)
    | _ => throw (.solid s.name)
    for n in s.needs do if !g.solids.any fun k => k.name == n && k.kind matches .item .. then throw (.solid s.name)

/-- The players with a power of the kind `e`, the power and the number of its solid. A statue uses no power. -/
def owners (c : Crew) (e : Effect) : List (Nat × Power × Nat) := c.mates.zipIdx.flatMap fun (m,j) =>
  if m.statue then [] else m.powers.filterMap fun p => if p.effect == e then (c.level.index? p.solid).map (j,p,·) else none

/-- The crates that the whole crew can push. A belt or a moving solid can also move a heavy crate. A belt that leads away from every plate does not help. -/
def crates (c : Crew) (plates : List Solid) : List Solid :=
  let g := c.level
  let grips := g.solids.foldl (fun (a,b) s => if s.kind.stands then (min a s.grip,max b s.grip) else (a,b)) ((1 : Float),(1 : Float))
  let limit := c.pushLimit (c.mates.map (·.name)) grips.1 grips.2
  let mass (s : Solid) : Float := match s.drive with | .free m _ => m | _ => 0
  g.solids.toList.filter fun s => loose s && !(s.kind matches .item ..) && (mass s ≤ limit*1.05 ||
    g.solids.any fun b => (moves b && (b.at_ - s.at_).length < b.shape.reach + s.shape.reach + 8) ||
      (b.belt != {} && !(plates.all fun k => b.belt.dot ((k.at_ - s.at_).flat) ≤ 0)))

/-- A crate lies on this plate or next to it. -/
def weighted (g : Blockout) (plate : Solid) : Bool := g.solids.any fun s => loose s && !(s.kind matches .item ..) &&
  let (a,b) := (half s,half plate)
  let d := s.at_ - plate.at_
  d.x.abs < a.x + b.x + 0.3 && d.y.abs < a.y + b.y + 0.3 && d.z.abs < a.z + b.z + 0.3

/-! ## The limits of the crew -/

/-- The limits of the bodies and the use of each solid. A solid stands here with its number in the level. -/
structure Site where
  crew : Crew
  /-- The edge of a cell. -/
  cell : Float
  bodies : Array Runner
  tall : Float
  short : Float
  wide : Float
  thin : Float
  run : Float
  jump : Float
  /-- The least change of the speed in the air. -/
  ease : Float
  /-- The solids that only a power shows, and those that a power can hide. -/
  hidden : List Nat
  gone : List Nat
  plates : List Nat
  /-- The plates that a crate can hold down. -/
  held : List Nat
  light : List Solid
  /-- The height and the width of all crates that the crew can push. They count as steps that can be everywhere. -/
  stack : Float
  /-- Still solids that always stay, and those that can go away. -/
  walls : List Nat
  doors : List Nat
  /-- The solids on which a player can stand. -/
  floors : List Nat
  /-- Solids that hurt and only move up and down. -/
  presses : List Nat

/-- Collect the limits, or tell why the chart does not cover the crew. -/
def Site.of (c : Crew) (cell : Float) : Except Unknown Site := do
  let g := c.level
  let bodies := c.mates.toArray.map (·.body)
  if c.issues.any fun i => !(i matches .lost _) then throw .crew
  if bodies.isEmpty || !(0 < cell) then throw .crew
  let greatest (f : Runner → Float) := bodies.foldl (fun m b => max m (f b)) 0
  let least (f : Runner → Float) := bodies.foldl (fun m b => min m (f b)) 1e9
  let (run,ease) := (greatest (·.speed),least fun b => min b.airAccel (b.drag.getD b.airAccel))
  if !(0 < ease && 0 < run) then throw .crew
  if !g.pools.isEmpty then throw .open_
  check g
  let solid (i : Nat) : Solid := g.solids.getD i default
  let hidden := c.hidden.filterMap g.index?
  let shown := (owners c .show_).map (·.2.2)
  let gone := (owners c .hide).map (·.2.2)
  let plates := (g.solids.toList.flatMap (·.pressed)).eraseDups.filterMap g.index?
  let light := crates c (plates.map solid)
  let away (i : Nat) : Bool := !(solid i).needs.isEmpty || !(solid i).pressed.isEmpty || gone.contains i
  let all := List.range g.solids.size
  let blocks := all.filter fun i => (solid i).kind == .block && (solid i).drive == .still && !(solid i).hurts && !hidden.contains i
  let rises (s : Solid) : Bool := match s.drive,s.shape with
    | .path stops _ _,.box _ => s.turns.isEmpty && stops.all fun v => v.flat.length == 0
    | _,_ => false
  return {
    crew := c,cell,bodies,run,ease,hidden,gone,plates,light
    tall := greatest (·.height),short := least (·.height),wide := greatest (·.radius),thin := least (·.radius),jump := greatest (·.jump)
    held := plates.filter fun k => !light.isEmpty || weighted g (solid k)
    stack := light.foldl (fun (m : Float) s => m + 2*s.shape.reach) 0
    walls := blocks.filter (!away ·),doors := blocks.filter away
    floors := all.filter fun i => (solid i).kind.stands && !(solid i).hurts && (!hidden.contains i || shown.contains i)
    presses := all.filter fun i => (solid i).hurts && (solid i).kind.stands && !(hidden.contains i) && rises (solid i)}

namespace Site
variable (x : Site)

def level : Blockout := x.crew.level
def side : Bool := x.crew.side
def solid (i : Nat) : Solid := x.level.solids.getD i default
def top (i : Nat) : Float := (x.solid i).at_.z + (half (x.solid i)).z
/-- The number of players who can help one player. -/
def friends : Nat := x.bodies.size-1
/-- The greatest speed upwards after a touch of a corner. -/
def bump : Float := (x.jump + (x.jump*x.jump + x.run*x.run).sqrt)/2

/-- The greatest height of the feet, without a look at the distances. -/
def cap : Float := Id.run do
  let g := x.level
  let rise := after x.bump g.gravity g.tick (natFloor (x.bump/(g.gravity*g.tick))) + slack
  let heads := x.friends.real*x.tall + x.stack
  let mut h := x.crew.mates.foldl (fun m a => max m a.start.z) (-1e9)
  for _ in x.floors do h := x.floors.foldl (fun m i => if x.top i - x.tall ≤ m + heads + rise then max m (x.top i) else m) h
  return h + heads + rise + x.cell

/-- The cells around all solids that stay in the level. A player below the lowest cell touches no top and never comes up again. -/
def frame (cap : Float) : Except Unknown Grid := do
  let cell := x.cell
  let hull := x.level.solids.toList.filter fun s => s.kind.stands && !loose s
  let low : Vec := hull.foldl (fun m s => let p := s.at_ - half s; ⟨min m.x p.x,min m.y p.y,min m.z p.z⟩) ⟨1e9,1e9,1e9⟩
  let high : Vec := hull.foldl (fun m s => let p := s.at_ + half s; ⟨max m.x p.x,max m.y p.y,max m.z p.z⟩) ⟨-1e9,-1e9,-1e9⟩
  let dead := (x.floors.foldl (fun m i => min m (x.top i)) 1e9) - x.tall - 0.2
  let low := {low with z := max (low.z - cell) dead}
  let low := if x.side then {low with y := (x.crew.mates.head?.map (·.start.y)).getD 0} else low
  if x.side && x.crew.mates.any (·.start.y != low.y) then throw .crew
  let cells (a b : Float) : Nat := natFloor ((b-a)/cell) + 1
  let grid : Grid := {low, size := cell, nx := cells low.x high.x, ny := if x.side then 1 else cells low.y high.y, nz := cells low.z (max low.z cap), side := x.side}
  if !((high - low).length.isFinite) || 3000000 < grid.count then throw .places
  return grid

variable (grid : Grid)

/-- The least distance between the surface of a solid and the axis of a body whose feet are at `p`. -/
def gap (i : Nat) (p : Vec) (h r : Float) : Float :=
  let s := x.solid i
  let f := s.start
  [r,h/2,h-r].foldl (fun m z => min m (s.shape.gap (f.toLocal (p + ⟨0,0,z⟩))).1) 1e9

/-- The cells next to a solid, at most `more` meters away from it. -/
def near (i : Nat) (more : Float) : List Nat :=
  let s := x.solid i
  let v := half s + ⟨more,more,more⟩
  let low := grid.low
  let span (a b base : Float) (n : Nat) : List Nat :=
    let u := natFloor (max 0 ((a-base)/x.cell))
    let w := if b < base then 0 else min n (natFloor ((b-base)/x.cell) + 1)
    List.range' u (w-u)
  let (a,b) := (s.at_ - v,s.at_ + v)
  if x.side && (low.y < a.y || b.y < low.y) then [] else
  (span (a.z-x.tall) b.z low.z grid.nz).flatMap fun z => (if x.side then [0] else span a.y b.y low.y grid.ny).flatMap fun y =>
    (span a.x b.x low.x grid.nx).map fun x => x + grid.nx*(y + grid.ny*z)

/-- The cells below and above a press. -/
def column (i : Nat) : List Nat :=
  let s := x.solid i
  let v := half s
  let e := x.thin - 0.1
  (if x.side then [0] else List.range grid.ny).flatMap fun y => (List.range grid.nx).flatMap fun a =>
    let p := grid.middle (a + grid.nx*y)
    if (p.x - s.at_.x).abs ≤ v.x + e && (x.side || (p.y - s.at_.y).abs ≤ v.y + e) then (List.range grid.nz).map fun z => a + grid.nx*(y + grid.ny*z) else []

/-- Mark the cells: 0 is open, 1 is blocked and 2 belongs to a door or a press. A cell is blocked if every place in it is deep in a solid that always stays.
The second answer holds the door or press of each cell with a 2. -/
def carve : Except Unknown (Array UInt8 × Std.HashMap Nat Nat) := do
  let fills (i k : Nat) : Bool := x.gap i (grid.middle k) x.short x.thin + grid.half < x.thin - 0.15
  let mut state : Array UInt8 := .replicate grid.count 0
  for i in x.walls do
    for k in x.near grid i 0 do
      if fills i k then state := state.set! k 1
  let mut core : Std.HashMap Nat Nat := ∅
  for i in x.doors do
    for k in x.near grid i 0 do
      if state.getD k 1 = 0 && fills i k then
        core := core.insert k i
        state := state.set! k 2
  for i in x.presses do
    for k in x.column grid i do
      if state.getD k 1 = 2 then throw .crowded
      if state.getD k 1 = 0 then
        core := core.insert k i
        state := state.set! k 2
  for (k,i) in core do
    if (grid.around k).any fun j => (core.get? j).any (· != i) then throw .crowded
  return (state,core)

end Site

/-! ## Rooms -/

/-- All stays below one press share the cells. -/
def body (part : Part) : Part := match part with | .press i _ _ => .press i 0 true | p => p

/-- The rooms next to each door or press, each with the lowest cells at the border. -/
abbrev Borders := List (Nat × List (Nat × List Nat))

/-- The cells of a level with their rooms. -/
structure Cells extends Site where
  grid : Grid
  cap : Float
  /-- The marks of `Site.carve`. -/
  state : Array UInt8
  /-- The room of each cell, from one on. -/
  label : Array Nat
  rooms : Nat
  /-- The doors and presses in the order of the bits of `marks`. -/
  zones : List Part
  /-- One number for all parts of a cell. -/
  marks : Array Nat
  /-- The cells of each press. -/
  below : List (Nat × List Nat)
  /-- The lowest cells of each press. -/
  lows : List (Nat × List Nat)
  doorSides : Borders
  pressSides : Borders

/-- A lower cell is easier to reach, so the lowest cell of each column stands for the others in the same parts. -/
def lowest (grid : Grid) (marks : Array Nat) (l : List Nat) : List Nat := Id.run do
  let mut best : Std.HashMap (Nat × Nat) Nat := ∅
  let flat := grid.nx*grid.ny
  for k in l do
    let key := (marks.getD k 0,k % flat)
    if (best.get? key).all (k < ·) then best := best.insert key k
  return (best.toList.map (·.2)).mergeSort

/-- The rooms next to the cells `own`, each with its cells at the border. -/
def border (grid : Grid) (label : Array Nat) (own : List Nat) : List (Nat × List Nat) :=
  let round := once (own.flatMap fun k => (k :: grid.around k).filter fun j => 0 < label.getD j 0)
  let labels := (once (round.map fun k => label.getD k 0)).filter (0 < ·)
  labels.map fun l => (l,round.filter fun k => label.getD k 0 = l)

/-- The open cells in which a body touches a solid. -/
def Site.touch (x : Site) (grid : Grid) (state : Array UInt8) (i : Nat) : List Nat :=
  (x.near grid i (x.wide+grid.half)).filter fun k => state.getD k 1 != 1 && x.gap i (grid.middle k) x.tall x.wide ≤ x.wide + grid.half + 0.03

/-- Players can go from a start over the outer edge of the solids into the open. -/
def Site.leaks (x : Site) (grid : Grid) (cap : Float) (state : Array UInt8) (label : Array Nat) : Bool :=
  let homes := x.crew.mates.filterMap fun m => (grid.key? (m.start + ⟨0,0,x.cell/2⟩)).map fun j => label.getD j 0
  (List.range grid.count).any fun k =>
    let (a,b,_) := grid.split k
    state.getD k 1 = 0 && (a = 0 || a+1 = grid.nx || (!x.side && (b = 0 || b+1 = grid.ny))) && (grid.middle k).z < cap - x.cell && homes.contains (label.getD k 0)

/-- Cut the space into rooms. A doorway holds all places in which a body touches the door. -/
def Cells.of (x : Site) : Except Unknown Cells := do
  let cap := x.cap
  let grid ← x.frame cap
  let (state,core) ← x.carve grid
  let (label,rooms) := grid.rooms fun k => state.getD k 1 = 0
  if x.leaks grid cap state label then throw .open_
  let doorway := x.doors.map fun i => (i,x.touch grid state i)
  let below := x.presses.map fun i => (i,(core.toList.filter (·.2 = i)).map (·.1))
  let mut marks : Array Nat := label.map (· * 2^(x.doors.length + x.presses.length))
  for ((_,l),n) in (doorway ++ below).zipIdx do for k in l do marks := marks.modify k (· + 2^n)
  let lowest := lowest grid marks
  let sides (l : List (Nat × List Nat)) : Borders := l.map fun (i,own) => (i,(border grid label own).map fun (r,s) => (r,lowest s))
  return {x with
    grid,cap,state,label,rooms,marks,below
    zones := x.doors.map .door ++ x.presses.map fun i => .press i 0 true
    lows := below.map fun (i,l) => (i,lowest l)
    doorSides := sides doorway,pressSides := sides below}

namespace Cells
variable (x : Cells)

/-- A body can be in this cell. -/
def free (k : Nat) : Bool := x.state.getD k 1 != 1
def lowest (l : List Nat) : List Nat := Bound.lowest x.grid x.marks l

/-- The cell belongs to the part. -/
def has (part : Part) (k : Nat) : Bool := match part with
  | .room l => x.label.getD k 0 = l
  | p => match x.zones.findIdx? (· == body p) with | some n => (x.marks.getD k 0).testBit n | none => false

/-- The middle of the cell is over the top of the solid `i`, with a margin of a body and half a cell. -/
def over (i k : Nat) : Bool :=
  let p := x.grid.middle k
  let s := x.solid i
  let v := half s
  (p.x-s.at_.x).abs ≤ v.x + x.wide + x.cell/2 && (x.side || (p.y-s.at_.y).abs ≤ v.y + x.wide + x.cell/2)

/-! ## Presses -/

/-- The longest pause of a press in ticks, if nobody can pass above it. With holes in the ground, or with room for two players above each other, there is no such rule. -/
def pause (i : Nat) : Option Nat :=
  let s := x.solid i
  let v := half s
  let under := x.floors.filter fun k => !x.hidden.contains k && (x.solid k).drive == .still &&
    let d := (x.solid k).at_ - s.at_
    let u := half (x.solid k)
    d.x.abs ≤ u.x + v.x + x.wide && (x.side || d.y.abs ≤ u.y + v.y + x.wide) && x.top k ≤ x.cap
  let base := under.foldl (fun m k => min m (x.top k)) 1e9
  match s.drive with
  | .path stops time _ =>
    let dt := x.level.tick
    let ticks := parts (time/dt)
    let poses := (List.range ticks).map fun n => (s.pose (s.wait + n.real*dt)).at_.z
    let lowTop := poses.foldl (fun m z => min m (z + v.z)) 1e9
    let highest := poses.foldl (fun m z => max m (z - v.z)) (-1e9)
    if under.isEmpty || stops.isEmpty || lowTop ≤ x.cap || !(highest - base < x.tall + x.short - 0.3) ||
        (((x.below.find? (·.1 = i)).map (·.2)).getD []).any (fun k => (x.grid.middle k).z + x.cell < base - 0.3) then none else
    let clear := poses.map fun z => decide (x.short - 0.1 ≤ z - v.z - base)
    let (m,_) := (clear ++ clear).foldl (fun (m,n) (free : Bool) => if free then (max m (n+1),n+1) else (m,0)) (0,0)
    if ticks ≤ m then none else some m
  | _ => none

/-- The rooms next to a door or a press. -/
def sidesOf (b : Borders) (i : Nat) : List (Nat × List Nat) := ((b.find? (·.1 = i)).map (·.2)).getD []

/-- The press `i` stops a clean run from the room `a` to the room `b`: its longest pause is shorter than this run. -/
def stops (i a b : Nat) : Bool := (x.pause i).any fun n =>
  let sides := sidesOf x.pressSides i
  let bounds (l : Nat) : Vec × Vec := (((sides.find? (·.1 = l)).map (·.2)).getD []).foldl (fun (m,w) k =>
    let p := x.grid.middle k; ((⟨min m.x p.x,min m.y p.y,0⟩ : Vec),(⟨max w.x p.x,max w.y p.y,0⟩ : Vec))) (⟨1e9,1e9,0⟩,⟨-1e9,-1e9,0⟩)
  let ((a,b),(u,w)) := (bounds a,bounds b)
  let belts := x.level.solids.foldl (fun m s => max m s.belt.flat.length) 0
  let add := x.friends.real*x.run + x.stack
  (n+1).real*(x.run+belts)*x.level.tick + add*add/(2*x.ease) + slack < apart a b u w - 2*x.cell

/-- The parts next to a part, with the cells in which a player can change. -/
def next (part : Part) : List (Part × List Nat) := match part with
  | .room l =>
    (x.doorSides.filterMap fun (i,s) => (s.find? (·.1 = l)).map fun (_,k) => (Part.door i,k)) ++
    (x.pressSides.filterMap fun (i,s) => (s.find? (·.1 = l)).map fun (_,k) => (Part.press i l false,k))
  | .door i => (sidesOf x.doorSides i).map fun (l,k) => (.room l,k)
  | .press i l calm =>
    ((sidesOf x.pressSides i).filter fun (m,_) => calm || m = l || !x.stops i l m).map (fun (m,k) => (.room m,k)) ++
      if calm then [] else [(.press i l true,((x.lows.find? (·.1 = i)).map (·.2)).getD [])]

end Cells
end Gamelib.Blockout.Crew.Bound
