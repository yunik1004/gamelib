import Gamelib.Core.Decimal
import Gamelib.Space.Blockout.Trek
import Gamelib.Space.Board

/-! Read a board of cells from solids in meters. So the walls in the picture, the free cells, the cover and the lines of sight come from the same data and cannot differ. -/

namespace Gamelib.Board
open Blockout (Vec Zone)

/-- How the cells lie on the ground. `cell` is the width of a cell in meters and `corner` the corner with the lowest coordinates of the first cell. A solid between `step` and `body` meters over the
ground at the middle of a cell closes the cell. So a unit walks through a door and under a bridge, if nothing hangs lower than `body`. Walls that are thinner than a cell can stand between two middles
and close nothing. `cover` gives the cover of a closed cell from the height of its solid. `eye` is the height of both ends of a line of sight. `most` is the greatest distance of a line in cells. -/
structure Layout where
  board : Board
  cell : Float := 2
  corner : Vec := {}
  step : Float := 0.5
  /-- The free height that a unit needs, in meters. -/
  body : Float := 2
  eye : Float := 1.7
  most : Nat := 10
  cover : Float → Nat := fun _ => 0

/-- Everything that a game on cells asks: neighbors, steps, cover and sight. `steps` is zero for a closed cell. -/
structure Ground where
  board : Board
  links : Links
  steps : Array Nat
  cover : Array Nat
  sight : Sight
  deriving Inhabited

namespace Layout
variable (l : Layout)
/-- The middle of a cell, `up` meters over the ground. On a hex board, rows lie nearer together, so that all six neighbors have the same distance. -/
def spot (c : Nat) (up : Float := 0) : Vec :=
  let (x,y) := (l.board.x c,l.board.y c)
  let (dx,dy) := match l.board.shape with | .hex => (if y%2 = 1 then 0.5 else 0,0.8660254037844386) | _ => (0,1)
  l.corner + ⟨(x.real+0.5+dx)*l.cell,(y.real*dy+0.5)*l.cell,up⟩
/-- The cell that holds a point on the ground of a square board. -/
def cellAt (p : Vec) : Nat := let q := p - l.corner; l.board.at_ (q.x/l.cell).floor.toUInt64.toNat (q.y/l.cell).floor.toUInt64.toNat
/-- The height of the highest solid that begins below `body` at the middle of a cell, up to five meters and rounded to a tenth of a meter. Zero means that nothing stands lower than `body`. A beam
over a crate does not count. -/
def rises (scene : Array Blockout.Scene) (c : Nat) : Float :=
  let full (k : Nat) : Bool := let p := l.spot c ((k.real+0.5)/10); scene.any fun s => (s.solid.shape.gap (s.now.toLocal p)).1 ≤ 0
  let low (k : Nat) : Bool := (k.real+0.5)/10 < l.body
  match (List.range 50).reverse.find? fun k => low k && full k with
  | none => 0
  | some k => ((k+((List.range (50-k)).takeWhile fun i => full (k+i)).length).real)/10
/-- Read the board. `terrain` lists areas with the steps for one cell, such as water with two steps. If areas overlap, the greatest number counts. The solids are those at time zero. -/
def ground (level : Blockout) (terrain : List (Zone × Nat) := []) : Ground :=
  let scene := Blockout.Scene.blocks level
  let high := l.board.cells.map (l.rises scene)
  let steps := (l.board.cells.zip high).map fun (c,h) => if l.step < h then 0 else
    terrain.foldl (fun n (z,s) => let p := l.spot c; let d := p - z.at_; if d.x.abs ≤ z.size.x/2 && d.y.abs ≤ z.size.y/2 then max n s else n) 1
  let steps := steps.toArray
  let cover := (high.map fun h => if l.step < h then l.cover h else 0).toArray
  let links := l.board.links
  {board := l.board,links,steps,cover
   sight := l.board.sight links (fun c => steps.getD c 0 ≠ 0) (fun c d => Blockout.Scene.clear scene (l.spot c l.eye) (l.spot d l.eye)) (cover.getD · 0) l.most}
end Layout

namespace Ground
variable (g : Ground)
def open_ (c : Nat) : Bool := g.steps.getD c 0 ≠ 0
def cost (c : Nat) : Nat := g.steps.getD c 0
/-- The same ground in new memory. Give each task its own copy, because tasks that read one table at once slow each other down. -/
def copy : Ground := {g with board := g.board.copy,links := g.links.copy,steps := #[] ++ g.steps,cover := #[] ++ g.cover,sight := g.sight.copy}
theorem copy_eq : g.copy = g := by simp [copy,Board.copy_eq,Links.copy_eq,Sight.copy_eq]
/-- The movement range of a unit that treats all open ground by the steps of the board. -/
def range (start budget : Nat) (shut : List Nat := []) : Range := Board.range g.links (fun c => if shut.contains c then 0 else g.cost c) start budget
end Ground
end Gamelib.Board
