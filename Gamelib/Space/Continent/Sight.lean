import Gamelib.Space.Blockout.Solid
import Gamelib.Space.Continent.World

/-! What a traveller sees in a large open world, how a game loads the land around the traveller, and the detailed map of a place.

A line of sight looks at one point for each cell. Trees and houses hide what lies behind them. Weather, darkness and the curve of the earth do not count.
The camera of a game can look higher than the eyes, so give the height of the camera. -/

namespace Gamelib.Continent

namespace Ground
variable (g : Ground)
/-- The line from `eye` centimeters above one cell to `top` centimeters above another one meets no land, no trees and no houses. Trees in the first cell and the last one do not count, because the
traveller stands between them. -/
def sees (a b : Nat) (eye : Nat := 300) (top : Nat := 200) : Bool := Id.run do
  let (ax,ay,bx,b_y) : Int × Int × Int × Int := (a%g.across,a/g.across,b%g.across,b/g.across)
  let n := max (bx-ax).natAbs (b_y-ay).natAbs
  let (za,zb) := (g.top a+eye,g.top b+top)
  for k in [1:n] do
    let i := (ay+(2*(b_y-ay)*k+n)/(2*n)).toNat*g.across+(ax+(2*(bx-ax)*k+n)/(2*n)).toNat
    let cover := g.covers.getD g.cover[i]! default
    if za+(zb-za)*k/n < g.top i+100*cover.tall then return false
  return true
end Ground

namespace World
variable (w : World)
/-- The landmarks in sight from a cell, up to `far` meters away. -/
def landmarks (cell : Nat) (eye : Nat := 300) (far : Nat := 6000) : List String := (List.range w.places.size).filterMap fun i =>
  let p := w.places[i]!
  let s := w.spots[i]!
  if 0 < p.tall && s ≠ cell && w.ground.far cell s ≤ far && w.ground.sees cell s eye (100*p.tall) then some p.name else none
/-- The places that a traveller at each place sees up to `far` meters away. Tall places count up to 6000 meters away. A place also counts within its `notice` without a line of sight. -/
def views (far : Nat := 700) (eye : Nat := 300) : Array (List Nat) := Id.run do
  let n := w.places.size
  let one (i : Nat) : List Nat := (List.range n).filter fun k =>
    let (a,b) := (w.spots[i]!,w.spots[k]!)
    let d := w.ground.far a b
    let p := w.places[k]!
    i ≠ k && (d ≤ p.notice || (d ≤ far || 0 < p.tall && d ≤ 6000) && w.ground.sees a b eye (max 200 (100*p.tall)))
  let tasks := (List.range 16).map fun t => Task.spawn fun _ => ((List.range n).filter (·%16 = t)).map fun i => (i,one i)
  let mut out := .replicate n []
  for t in tasks do for (i,l) in t.get do out := out.set! i l
  return out
/-- Each `every` tenths of a second of a way: the time, the landmarks in sight, and whether the goal at the end of the way is in sight. `tall` is the height of a sign over the goal in centimeters. -/
def sights (way : List (Nat × Nat)) (every : Nat := 100) (eye : Nat := 300) (tall : Nat := 200) : List (Nat × List String × Bool) := Id.run do
  let some (goal,_) := way.getLast? | return []
  let mut next := 0
  let mut out := #[]
  for (i,t) in way do
    if next ≤ t then
      out := out.push (t,w.landmarks i eye,i = goal || w.ground.sees i goal eye tall)
      next := t+every
  return out.toList
end World

/-! ## Loading -/

/-- How a game keeps the land in memory. The world is cut into tiles of `tile` by `tile` cells. The game keeps all tiles up to `ring` tiles away and asks for the nearest one first. -/
structure Stream where
  tile : Nat := 8
  ring : Nat := 3
  /-- The tiles that a player must never see without their content. -/
  near : Nat := 1
  /-- Kilobytes that the drive delivers in a tenth of a second. -/
  rate : Nat := 10000
  /-- Kilobytes for the land, and for one more ring that the game has not dropped yet. -/
  budget : Nat := 1000000
  /-- Kilobytes of a coarse picture of the whole land, which always stays in memory and shows all that lies behind the last tile. -/
  far : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- `peak` is the greatest memory in kilobytes, `late` the longest wait for a near tile in tenths of a second, with the cell where the traveller was. -/
structure Stream.Result where
  peak : Nat := 0
  peakAt : Nat := 0
  late : Nat := 0
  lateAt : Nat := 0
  deriving Repr, DecidableEq, Inhabited

namespace World
variable (w : World)
/-- The kilobytes of each tile: the ground and the places on it. -/
def tiles (s : Stream) : Array Nat := Id.run do
  let g := w.ground
  let c := max 1 s.tile
  let n := (g.across+c-1)/c
  let mut out : Array Nat := .replicate (n*((g.down+c-1)/c)) 0
  let at_ (i : Nat) := i/g.across/c*n+i%g.across/c
  for i in [0:g.size] do out := out.modify (at_ i) (·+(g.covers.getD g.cover[i]! default).weight)
  for (p,i) in w.places.zip w.spots do if i < g.size then out := out.modify (at_ i) (·+p.weight)
  return out
/-- The tiles up to `ring` tiles around a cell, the nearest ones first. -/
private def ringOf (s : Stream) (cell ring : Nat) : List Nat :=
  let c := max 1 s.tile
  let (n,m) := ((w.ground.across+c-1)/c,(w.ground.down+c-1)/c)
  let (x,y) := (cell%w.ground.across/c,cell/w.ground.across/c)
  (List.range (ring+1)).flatMap fun r => (List.range' (y-r) (min (y+r+1) m-(y-r))).flatMap fun (v : Nat) => (List.range' (x-r) (min (x+r+1) n-(x-r))).filterMap fun (u : Nat) =>
    if max ((u : Int)-x).natAbs ((v : Int)-y).natAbs = r then some (v*n+u) else none
/-- Kilobytes around a cell, with one more ring for tiles that the game still holds. -/
def heap (s : Stream) (tiles : Array Nat) (cell : Nat) : Nat := ((w.ringOf s cell (s.ring+1)).map (tiles.getD · 0)).sum+s.far
/-- Tenths of a second until all tiles around a place are loaded, for a player who comes by the map. -/
def loading (s : Stream) (tiles : Array Nat) (cell : Nat) : Nat := ((w.ringOf s cell s.ring).map (tiles.getD · 0)).sum/max 1 s.rate
/-- Travel along a way and load the tiles one after another. The tiles around the start are ready. -/
def stream (s : Stream) (tiles : Array Nat) (way : List (Nat × Nat)) : Stream.Result := Id.run do
  let some (first,_) := way.head? | return {}
  -- The time at which each tile is ready.
  let mut ready : Array Nat := .replicate tiles.size never
  for t in w.ringOf s first s.ring do ready := ready.set! t 0
  let mut free := 0
  let mut out : Stream.Result := {}
  for (i,now) in way do
    let ring := w.ringOf s i s.ring
    for t in ring do if ready[t]! = never then
      free := max free now+(tiles[t]!+s.rate-1)/max 1 s.rate
      ready := ready.set! t free
    -- The game forgets the tiles that lie two rings behind.
    let keep := w.ringOf s i (s.ring+1)
    let heap := (keep.map fun t => if ready[t]! = never then 0 else tiles[t]!).sum+s.far
    if out.peak < heap then out := {out with peak := heap,peakAt := i}
    for t in ring.take ((2*s.near+1)^2) do if out.late < ready[t]!-now then out := {out with late := ready[t]!-now,lateAt := i}
    for t in w.ringOf s i (s.ring+3) do if ready[t]! ≠ never && !keep.contains t then ready := ready.set! t never
  return out
end World

/-! ## Detailed maps -/

open Blockout in
/-- The land around a point as one solid thing, `edge` meters wide in each direction, with a height each `cell` meters. The point has the coordinates zero, and the heights stay as in the
world.
So a detailed map stands on the same ground as the world. -/
def Ground.patch (g : Ground) (at_ : Int × Int) (edge : Nat) (cell : Nat := 4) : Gamelib.World.Thing :=
  let n := 2*edge/max 1 cell
  Solid.of "land" (.ground cell.toFloat n n fun x y => g.smooth (Float.ofInt at_.1-edge.toFloat+x) (Float.ofInt at_.2-edge.toFloat+y)/100) ⟨-edge.toFloat,-edge.toFloat,0⟩

/-- The detailed map of a place. The middle of the cell of the place has the coordinates zero, and the sea has the height zero. `door` is the point where the way of the world ends and the detailed
map begins. -/
structure Detail where
  place : String
  level : Gamelib.World
  door : Blockout.Vec
  deriving Inhabited

inductive Detail.Issue where
  | unknown (place : String)
  /-- The solids have mistakes, see `Blockout.Solid.issues`. -/
  | badLevel (place : String)
  /-- The door lies more than `gap` centimeters over or under the ground of the world. -/
  | offGround (place : String) (gap : Nat)
  deriving Repr, DecidableEq
/-- Mistakes in the links from places to detailed maps. A door may lie half a meter over or under the ground. -/
def World.detailIssues (w : World) (l : List Detail) : List Detail.Issue := l.flatMap fun d =>
  if !w.index.contains d.place then [.unknown d.place] else
  let (x,y) := w.ground.middle (w.cell d.place)
  let gap := (w.ground.smooth (Float.ofInt x+d.door.x) (Float.ofInt y+d.door.y)-100*d.door.z).abs.round.toUInt64.toNat
  (if (Blockout.Solid.issues d.level.things.toList).isEmpty then [] else [.badLevel d.place]) ++ if gap ≤ 50 then [] else [.offGround d.place gap]
end Gamelib.Continent
