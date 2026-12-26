import Gamelib.Verification.Balance.Draw

/-! Boards of tiles that disappear in lines or in groups while the others fall. Levels, blockers, powers and pairs of powers are data.

The module covers four controls: swap two neighbors, tap a group, draw a line through neighbors, and drop tiles from above. In each of them the tiles lie on a grid of squares and fall
straight down. These games do not fit: a grid of hexagons, gravity that changes its direction, tiles that move freely during one long drag, squares of two by two
that count as a line, blockers that grow, and tiles with a countdown.

A cell is a number: `row*(width+2) + column`, with rows and columns from one. The cells around the board are closed, so each open cell has eight neighbors in the arrays. -/

namespace Gamelib.TileMatch
open Lab

/-! ## Levels -/

/-- A block of cells. `x` is the column and `y` the row of its upper left cell, both from zero. -/
structure Zone where
  x : Nat
  y : Nat
  w : Nat := 1
  h : Nat := 1
  deriving Repr, DecidableEq, Inhabited

def Zone.has (z : Zone) (x y : Nat) : Bool := z.x ≤ x && x < z.x+z.w && z.y ≤ y && y < z.y+z.h

/-- Things that a goal can count. `under` counts layers below the tiles, `crate` broken crates and `drop` pieces that left at the bottom. -/
inductive What where
  | tile
  | color (c : Nat)
  | under
  | crate
  | drop
  | fired (power : Nat)
  | pair
  deriving Repr, DecidableEq, Inhabited

structure Goal where
  what : What
  amount : Nat
  deriving Repr, DecidableEq, Inhabited

/-- If two zones of one list cover a cell, the first one counts. `Engine.issues` reports this. -/
structure Level where
  name : String
  width : Nat := 7
  height : Nat := 8
  /-- Closed cells. Tiles fall through them to the next open cell. -/
  holes : List Zone := []
  /-- Layers below the tiles. A tile that disappears takes one layer with it. -/
  under : List (Zone × Nat) := []
  /-- Crates with the hits that they need. A crate fills its cell, does not fall and stops falling tiles. -/
  crates : List (Zone × Nat) := []
  /-- Held tiles with the hits that they need. A held tile can match, but it does not move. -/
  clamps : List (Zone × Nat) := []
  /-- Columns with a drop piece in the top cell at the start. It cannot match or break. It leaves at the bottom of its column. -/
  drops : List Nat := []
  /-- Colors from one to at most 14. -/
  colors : Nat := 5
  /-- How often each color comes. An empty list gives each color the same chance. -/
  weights : List Nat := []
  /-- Rows without tiles at the top of the start board. -/
  bare : Nat := 0
  goals : List Goal
  moves : Nat
  deriving Repr, DecidableEq, Inhabited

/-! ## Rules -/

/-- Cells that a power hits. Its own cell is the center. -/
inductive Area where
  /-- The row, and `wide` rows on each side of it. -/
  | row (wide : Nat := 0)
  | column (wide : Nat := 0)
  | block (radius : Nat)
  /-- All tiles of one color: the color of the partner of a swap, or the most frequent one. -/
  | color
  | all
  deriving Repr, DecidableEq, Inhabited

structure Power where
  name : String
  area : Area
  /-- The power has no color, so it cannot match. A swap with any tile fires it. -/
  gray : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Tiles that make a power. -/
inductive Shape where
  /-- A line of at least this size. `row` limits it to rows (`true`) or columns (`false`). -/
  | line (size : Nat) (row : Option Bool := none)
  /-- A row line and a column line with a common cell. -/
  | cross
  | group (size : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- What a swap of two powers does. -/
inductive Pair where
  /-- Hit these areas around the second cell. -/
  | hit (areas : List Area)
  /-- Each tile with the color of the partner becomes one of these powers in turn. Then all of them fire. -/
  | turn (powers : List Nat)
  deriving Repr, DecidableEq, Inhabited

inductive Control where
  /-- Swap two neighbors. The swap needs a match or a power that allows it. -/
  | swap
  /-- Tap a tile. Its group of at least `least` tiles disappears. A tap on a power fires it. -/
  | tap (least : Nat := 2)
  /-- Draw through at least `least` neighbors of one color. -/
  | draw (least : Nat := 3) (diagonal : Bool := true)
  /-- Drop `count` new tiles (one or two) from above: a tower in one column, or two tiles in neighboring columns. -/
  | drop (count : Nat := 2)
  deriving Repr, DecidableEq, Inhabited

/-- Tiles that disappear without an act of the player. -/
inductive Find where
  | line (least : Nat := 3)
  | group (least : Nat := 4)
  /-- Nothing disappears by itself. -/
  | none
  deriving Repr, DecidableEq, Inhabited

/-- The rules of a game. Power number one is the first entry of `powers`. The defaults describe a common swap game. -/
structure Rules where
  control : Control := .swap
  find : Find := .line 3
  /-- New tiles come from above. -/
  refill : Bool := true
  /-- A tile slides to the side into an empty cell that nothing can reach from above. -/
  slides : Bool := true
  /-- Tiles that disappear in a match damage the crates next to them. -/
  beside : Bool := true
  powers : List Power := [⟨"row",.row,false⟩,⟨"column",.column,false⟩,⟨"burst",.block 1,false⟩,⟨"prism",.color,true⟩]
  /-- Earlier entries win. Each match makes at most one power. -/
  births : List (Shape × Nat) := [(.line 5,4),(.cross,3),(.line 4 (some true),1),(.line 4 (some false),2)]
  /-- Pairs in any order. A pair without an entry fires both powers from the second cell. -/
  pairs : List ((Nat × Nat) × Pair) := [((1,1),.hit [.row,.column]),((1,2),.hit [.row,.column]),((2,2),.hit [.row,.column]),((1,3),.hit [.row 1,.column 1]),((2,3),.hit [.row 1,.column 1]),
    ((3,3),.hit [.block 2]),((1,4),.turn [1,2]),((2,4),.turn [1,2]),((3,4),.turn [3]),((4,4),.hit [.all])]
  /-- A board without a legal act is shuffled. If not, the game ends there. -/
  shuffles : Bool := true
  /-- The greatest number of steps in one cascade with new tiles. `Settled.calm` is false if the cascade does not end before. -/
  most : Nat := 60
  deriving Repr, DecidableEq, Inhabited

/-! ## Boards -/

/-- A tile is its color plus 16 times the number of its power. Zero is no tile. -/
def tile (color : Nat) (power : Nat := 0) : Nat := color+16*power
/-- A piece that must reach the bottom. -/
def dropPiece : Nat := 15
/-- The number of the power of a tile, or zero. -/
def kindOf (p : Nat) : Nat := p/16
/-- The color, or zero for a drop piece, a gray power and an empty cell. -/
def colorOf (p : Nat) : Nat := if p%16 = 15 then 0 else p%16

/-- The cells of a level, computed once. -/
structure Grid where
  /-- The distance from a cell to the one below it. -/
  row : Nat
  size : Nat
  open_ : Array Bool
  /-- Open cells from the top to the bottom, and from the left to the right in a row. -/
  cells : Array Nat
  /-- The first and the last open cell of each column that has one. -/
  ends : Array (Nat × Nat)
  deriving Repr, Inhabited

def Level.grid (l : Level) : Grid :=
  let row := l.width+2
  let size := row*(l.height+2)
  let isOpen (i : Nat) : Bool := let x := i%row; let y := i/row
    1 ≤ x && x ≤ l.width && 1 ≤ y && y ≤ l.height && !l.holes.any (·.has (x-1) (y-1))
  let cells := (Array.range size).filter isOpen
  {row,size,open_ := (Array.range size).map isOpen,cells,
    ends := (Array.range l.width).filterMap fun x => let c := cells.filter (·%row == x+1); match c[0]?,c.back? with | some a,some b => some (a,b) | _,_ => none}

/-- A state of play. `got` counts what happened, and `Board.count` reads it. `hand` holds the next tiles of a drop game. -/
structure Board where
  piece : Array Nat
  under : Array Nat
  crate : Array Nat
  clamp : Array Nat
  got : Array Nat
  hand : List Nat := []
  dice : Dice
  deriving Repr, DecidableEq, Inhabited

def What.slot : What → Nat
  | .tile => 0 | .color c => c | .under => 15 | .crate => 16 | .drop => 17 | .pair => 18 | .fired p => 18+p
def Board.count (b : Board) (w : What) : Nat := b.got.getD w.slot 0
def Board.add (b : Board) (w : What) (n : Nat := 1) : Board := {b with got := b.got.modify w.slot (· + n)}
/-- A tile that can fall and that a player can move. -/
def Board.loose (b : Board) (i : Nat) : Bool := b.piece.getD i 0 != 0 && b.clamp.getD i 0 == 0
/-- Goal items that are left. -/
def Board.missing (b : Board) (goals : List Goal) : Nat := goals.foldl (fun n g => n+(g.amount-b.count g.what)) 0

/-- A level with its rules. `next` gives the new tile of a column. A game can replace it, for example to help after a bad start. -/
structure Engine where
  level : Level
  rules : Rules
  grid : Grid
  next : Nat → Dice → Nat × Dice

/-- A color by the weights of the level. -/
def Level.roll (l : Level) (d : Dice) : Nat × Dice :=
  if l.weights.isEmpty then let (c,d) := d.roll l.colors; (c+1,d) else
  let (c,d) := d.pick ((l.weights.take l.colors).zipIdx.map fun (w,i) => (i+1,w))
  (c.getD 1,d)

def Level.engine (l : Level) (rules : Rules := {}) (next : Option (Nat → Dice → Nat × Dice) := none) : Engine :=
  {level := l,rules,grid := l.grid,next := next.getD fun _ d => l.roll d}

/-- An act of the player. -/
inductive Act where
  | swap (a b : Nat)
  | tap (cell : Nat)
  | draw (cells : List Nat)
  /-- Columns from zero and the tiles that fall there, the lowest one first. -/
  | drop (tiles : List (Nat × Nat))
  deriving Repr, DecidableEq, Inhabited

/-- Tiles that disappear together. `row` is `none` for a group. -/
structure Match where
  cells : List Nat
  row : Option Bool := none
  deriving Repr, DecidableEq, Inhabited

/-! ## Matches -/

namespace Grid
-- Many threads read one grid. A borrowed grid needs no count of its references, and games run up to twice as fast.
variable (g : @& Grid)

/-- Cells that belong to a line or group with a cell: the neighbors of the same color. -/
def beside (i : Nat) (diagonal : Bool := false) : List Nat :=
  [i-1,i+1,i-g.row,i+g.row] ++ if diagonal then [i-g.row-1,i-g.row+1,i+g.row-1,i+g.row+1] else []

private def walk (ps : Array Nat) (c : Nat) (next : Nat → Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,i => let j := next i; if colorOf (ps.getD j 0) == c then j :: walk ps c next n j else []

/-- The line of one color through a cell, in steps of `d`, from its start to its end. It is empty for a cell without a color. -/
def line (ps : Array Nat) (i d : Nat) : List Nat :=
  let c := colorOf (ps.getD i 0)
  if c == 0 then [] else (walk ps c (· - d) g.size i).reverse ++ i :: walk ps c (· + d) g.size i

/-- The connected tiles of one color around a cell. -/
def group (ps : Array Nat) (i : Nat) (diagonal : Bool := false) : List Nat := Id.run do
  let c := colorOf (ps.getD i 0)
  if c == 0 then return []
  let mut seen := (Array.replicate g.size false).setIfInBounds i true
  let mut out := #[i]
  for k in [0:g.size] do
    let some j := out[k]? | break
    for n in g.beside j diagonal do
      if colorOf (ps.getD n 0) == c && !seen.getD n true then
        seen := seen.setIfInBounds n true
        out := out.push n
  return out.toList

/-- All matches of a board. -/
def matches_ (f : Find) (ps : Array Nat) : List Match :=
  match f with
  | .none => []
  | .line least => g.cells.toList.flatMap fun i =>
    let c := colorOf (ps.getD i 0)
    if c == 0 then [] else [(1,true),(g.row,false)].filterMap fun (d,row) =>
      -- Only the first cell of a line reports it.
      if colorOf (ps.getD (i-d) 0) == c || colorOf (ps.getD (i+d) 0) != c then none else
        let l := g.line ps i d
        if least ≤ l.length then some ⟨l,some row⟩ else none
  | .group least => (g.cells.foldl (init := (([] : List Match),Array.replicate g.size false)) fun (out,seen) i =>
    if seen.getD i true || colorOf (ps.getD i 0) == 0 then (out,seen) else
      let l := g.group ps i
      -- `i` is the first cell of the group already. This form shows it to the proof below.
      (if least ≤ l.length then ⟨i :: l.filter (· != i),none⟩ :: out else out,l.foldl (·.setIfInBounds · true) seen)).1.reverse

/-- A match goes through this cell. -/
def matchedAt (f : Find) (ps : Array Nat) (i : Nat) : Bool := match f with
  | .none => false
  | .line least => least ≤ (g.line ps i 1).length || least ≤ (g.line ps i g.row).length
  | .group least => least ≤ (g.group ps i).length

/-- The open cells of a block around a cell. -/
def around (i dx dy : Nat) : List Nat :=
  let x := i%g.row; let y := i/g.row
  ((List.range (2*dy+1)).filter (dy < y + ·)).flatMap fun k => (List.range (2*dx+1)).filterMap fun m =>
    let j := (y+k-dy)*g.row+(x+m-dx); if dx < x+m && x+m-dx < g.row && g.open_.getD j false then some j else none
def ofColor (ps : Array Nat) (c : Nat) : List Nat := g.cells.toList.filter fun i => c != 0 && colorOf (ps.getD i 0) == c
/-- The most frequent color. The lower number wins a tie. -/
def common (ps : Array Nat) : Nat :=
  let n := g.cells.foldl (fun (a : Array Nat) i => a.modify (colorOf (ps.getD i 0)) (· + 1)) (Array.replicate 16 0)
  (List.range 14).foldl (fun best c => if n.getD best 0 < n.getD (c+1) 0 then c+1 else best) 1
/-- The cells of an area. -/
def area (ps : Array Nat) (i : Nat) (a : Area) (color : Option Nat := none) : List Nat := match a with
  | .row w => g.around i g.row w
  | .column w => g.around i w (g.size/g.row)
  | .block r => g.around i r r
  | .color => g.ofColor ps (color.getD (g.common ps))
  | .all => g.cells.toList
end Grid
end Gamelib.TileMatch
