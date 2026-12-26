import Gamelib.Verification.Balance.Lab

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

/-- If two zones of one list cover a cell, the first one counts. `Level.faults` reports this. -/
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
  let w := (l.weights ++ List.replicate l.colors 0).take l.colors
  let (n,d) := d.roll w.sum
  ((w.foldl (fun (s : Nat × Nat) x => (s.1+x,if s.1+x ≤ n then s.2+1 else s.2)) (0,1)).2,d)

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
variable (g : Grid)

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

/-! ## Falling -/

/-- One motion of a fall. The list of motions tells an animation which tile goes where. -/
inductive Motion where
  /-- A tile moves into an empty cell. -/
  | go (src dst : Nat)
  /-- A new tile comes into an empty cell. -/
  | pour (cell tile : Nat)
  /-- A drop piece leaves the board. -/
  | leave (cell : Nat)
  deriving Repr, DecidableEq, Inhabited

namespace Motion
/-- Do the motion. A motion into a full cell does nothing. -/
def run (ps : Array Nat) : Motion → Array Nat
  | .go a b => if ps.getD b 1 = 0 then ps.swapIfInBounds a b else ps
  | .pour i t => if ps.getD i 1 = 0 then ps.setIfInBounds i t else ps
  | .leave i => if ps.getD i 0 = dropPiece then ps.setIfInBounds i 0 else ps

/-- Tiles of one kind that this motion adds, and tiles that it takes away. -/
def adds (ps : Array Nat) (t : Nat) : Motion → Nat
  | .pour i u => if ps.getD i 1 = 0 ∧ u = t then 1 else 0
  | _ => 0
def takes (ps : Array Nat) (t : Nat) : Motion → Nat
  | .leave i => if ps.getD i 0 = dropPiece ∧ t = dropPiece then 1 else 0
  | _ => 0

private theorem count_swap (ps : Array Nat) (a b t : Nat) : (ps.swapIfInBounds a b).count t = ps.count t := by
  unfold Array.swapIfInBounds
  split
  · split
    · rw [← Array.count_toList,← Array.count_toList]; exact (Array.perm_iff_toList_perm.mp (Array.swap_perm ..)).count_eq t
    · rfl
  · rfl

/-- A motion loses no tile and doubles none. -/
theorem run_count (ps : Array Nat) (m : Motion) {t : Nat} (real : t ≠ 0) :
    (m.run ps).count t + m.takes ps t = ps.count t + m.adds ps t := by
  cases m with
  | go a b => simp only [run,takes,adds]; split <;> simp [count_swap]
  | pour i u =>
    simp only [run,takes,adds]
    by_cases h : ps.getD i 1 = 0
    · have lt : i < ps.size := by
        apply Classical.byContradiction; intro no
        simp [Array.getD,no] at h
      have e : ps[i] = 0 := by simpa [Array.getD,lt] using h
      simp only [h,ite_true,true_and,Array.setIfInBounds,lt,dite_true,Nat.add_zero]
      rw [Array.count_set]
      have : ¬ (ps[i] == t) = true := by simp [e]; omega
      simp [this]
    · simp only [h,ite_false,false_and]
  | leave i =>
    simp only [run,takes,adds]
    by_cases h : ps.getD i 0 = dropPiece
    · have lt : i < ps.size := by
        apply Classical.byContradiction; intro no
        simp [Array.getD,no,dropPiece] at h
      have e : ps[i] = dropPiece := by simpa [Array.getD,lt] using h
      simp only [h,ite_true,true_and,Array.setIfInBounds,lt,dite_true,Nat.add_zero]
      rw [Array.count_set]
      have z : ¬ (0 == t) = true := by simp; omega
      by_cases d : t = dropPiece
      · subst d
        have : 0 < ps.count dropPiece := Array.count_pos_iff.mpr (e ▸ Array.getElem_mem lt)
        simp [e,z]; omega
      · have : ¬ (ps[i] == t) = true := by simp [e]; exact fun h => d h.symm
        simp [this,z,d]
    · simp only [h,ite_false,false_and]

/-- Do a list of motions and count the tiles of one kind that come and leave. -/
def tally (t : Nat) (ps : Array Nat) : List Motion → Nat × Nat
  | [] => (0,0)
  | m :: l => let r := tally t (m.run ps) l; (r.1+m.adds ps t,r.2+m.takes ps t)

/-- A fall keeps all tiles: the tiles after it and those that left are the tiles before it and the new ones. -/
theorem fall_count (ps : Array Nat) (l : List Motion) {t : Nat} (real : t ≠ 0) :
    (l.foldl run ps).count t + (tally t ps l).2 = ps.count t + (tally t ps l).1 := by
  induction l generalizing ps with
  | nil => rfl
  | cons m l ih =>
    have a := ih (m.run ps)
    have b := run_count ps m real
    simp only [List.foldl_cons,tally]
    omega
end Motion

namespace Engine
variable (e : Engine)

/-- The motions of a fall, the longest way in cells and the next dice. All tiles first fall straight, column by column from the left, and new tiles fill each column from its lowest empty cell. Then one tile
slides into the lowest empty cell, from the left if possible, and all fall again. Drop pieces leave at the last open cell of a column. -/
def motions (b : Board) : Array Motion × Nat × Dice := Id.run do
  let g := e.grid
  let mut ps := b.piece
  let mut dice := b.dice
  let mut out := #[]
  let mut far := 0
  let stops (i : Nat) : Bool := 0 < b.crate.getD i 0 || 0 < b.clamp.getD i 0
  for _ in [0:(g.cells.size+e.level.drops.length+1)*(e.level.height+2)] do
    for x in [0:g.ends.size] do
      let (top,bottom) := g.ends.getD x (1,0)
      -- `goal` is the lowest cell that may still be empty.
      let mut goal := bottom
      let mut i := bottom
      while top ≤ i do
        if g.open_.getD i false then
          if stops i then goal := i-g.row
          else if ps.getD i 0 != 0 then
            while top < goal && !g.open_.getD goal false do goal := goal-g.row
            if goal != i then
              let m := Motion.go i goal
              ps := m.run ps
              out := out.push m
              far := max far ((goal-i)/g.row)
            goal := goal-g.row
        i := i-g.row
      if e.rules.refill then
        let mut deep := 0
        while top ≤ goal do
          if g.open_.getD goal false then
            let (t,d) := e.next (goal%g.row-1) dice
            dice := d
            let m := Motion.pour goal t
            ps := m.run ps
            out := out.push m
            if deep == 0 then deep := (goal-top)/g.row+1
          goal := goal-g.row
        far := max far deep
    let mut slid := false
    if e.rules.slides then
      for i in g.cells.reverse do
        if !slid && ps.getD i 0 == 0 && b.crate.getD i 0 == 0 then
          for j in [i-g.row-1,i-g.row+1] do
            if !slid && ps.getD j 0 != 0 && b.clamp.getD j 0 == 0 then
              let m := Motion.go j i
              ps := m.run ps
              out := out.push m
              slid := true
    if slid then far := far+1
    else
      let gone := g.ends.filter fun (_,i) => ps.getD i 0 == dropPiece && !stops i
      if gone.isEmpty then break
      for (_,i) in gone do
        ps := (Motion.leave i).run ps
        out := out.push (.leave i)
  return (out,far,dice)

/-- The motions as a list. Without `refill` it holds no new tile. -/
def way (b : Board) : List Motion := if e.rules.refill then (e.motions b).1.toList else (e.motions b).1.toList.filter fun | .pour .. => false | _ => true

/-- Let all tiles fall. The second result is the longest way in cells. -/
def fall (b : Board) : Board × Nat :=
  let l := e.way b
  let r := (e.motions b).2
  ({b with piece := l.foldl Motion.run b.piece,dice := r.2}.add .drop (l.countP fun | Motion.leave _ => true | _ => false),r.1)

/-- The fall keeps all tiles, for any level, any rules and any new tiles. -/
theorem fall_keeps (b : Board) {t : Nat} (real : t ≠ 0) :
    (e.fall b).1.piece.count t + (Motion.tally t b.piece (e.way b)).2 = b.piece.count t + (Motion.tally t b.piece (e.way b)).1 :=
  Motion.fall_count b.piece _ real

/-! ## Clearing -/

def power? (p : Nat) : Option Power := if kindOf p = 0 then none else e.rules.powers[kindOf p-1]?
def area (ps : Array Nat) (i : Nat) (a : Area) (color : Option Nat := none) : List Nat := e.grid.area ps i a color

/-- New powers with their cells. The power appears on a cell that the player moved or drew last, on the crossing, or in the middle of the match. A held tile stays in its cell, so the power then takes another cell of the match.
If all tiles of the match are held, no power appears. -/
def births (ps : Array Nat) (ms : List Match) (moved : List Nat) (held : Nat → Bool := fun _ => false) : List (Nat × Nat) := Id.run do
  let give (i p : Nat) : Nat × Nat := (i,let gray := ((e.rules.powers[p-1]?).map (·.gray)).getD false; tile (if gray then 0 else colorOf (ps.getD i 0)) p)
  let place (m : Match) (first : List Nat := []) : Nat := ((first ++ moved.filter m.cells.contains ++ m.cells.drop (m.cells.length/2) ++ m.cells).find? (!held ·)).getD 0
  let mut rest := ms
  let mut out := []
  for (s,p) in e.rules.births do
    match s with
    | .line n row =>
      let (yes,no) := rest.partition fun m => m.row.isSome && n ≤ m.cells.length && row.all (some · == m.row)
      out := out ++ yes.map fun m => give (place m) p
      rest := no
    | .group n =>
      let (yes,no) := rest.partition fun m => m.row.isNone && n ≤ m.cells.length
      out := out ++ yes.map fun m => give (place m) p
      rest := no
    | .cross =>
      for a in rest do if a.row == some true && rest.contains a then
        for c in rest do if c.row == some false && rest.contains c && rest.contains a then
          if let some i := a.cells.find? c.cells.contains then
            out := out ++ [give (place ⟨a.cells ++ c.cells,none⟩ [i]) p]
            rest := rest.filter fun m => m != a && m != c
  return out

/-- All cells that these hits reach, because a hit power fires too. The second result lists the powers that fire. A held power does not fire. -/
def spread (b : Board) (start : List Nat) : Array Bool × List Nat := Id.run do
  let mut hit := Array.replicate b.piece.size false
  let mut fired := []
  let mut todo := start.toArray
  let mut k := 0
  -- Each cell fires at most once and adds at most all cells.
  for _ in [0:start.length+b.piece.size*b.piece.size] do
    let some i := todo[k]? | break
    k := k+1
    unless hit.getD i true do
      hit := hit.setIfInBounds i true
      if b.clamp.getD i 0 == 0 then
        if let some p := e.power? (b.piece.getD i 0) then
          fired := kindOf (b.piece.getD i 0) :: fired
          for j in e.area b.piece i p.area do
            unless hit.getD j true do todo := todo.push j
  return (hit,fired)

/-- Damage one cell. -/
def _root_.Gamelib.TileMatch.Board.hitCell (b : Board) (i : Nat) : Board :=
  if 0 < b.crate.getD i 0 then
    let c := {b with crate := b.crate.modify i (· - 1)}
    if c.crate.getD i 0 = 0 then c.add .crate else c
  else if 0 < b.clamp.getD i 0 then {b with clamp := b.clamp.modify i (· - 1)}
  else
    let c := if 0 < b.under.getD i 0 then {b with under := b.under.modify i (· - 1)}.add .under else b
    let p := c.piece.getD i 0
    if p = dropPiece ∨ p = 0 then c else
      let c := {c with piece := c.piece.setIfInBounds i 0}.add .tile
      if colorOf p = 0 then c else c.add (.color (colorOf p))

/-- All that a cascade can take away: tiles, and the hits that crates and clamps still need. -/
def _root_.Gamelib.TileMatch.Board.weight (b : Board) : Nat := b.piece.toList.countP (· != 0)+b.crate.toList.sum+b.clamp.toList.sum

/-- Damage all hit cells once. A crate or a clamp takes the hit for its cell. `near` holds the cells of matches, which also damage the crates next to them. -/
def strike (b : Board) (hit : Array Bool) (near : List Nat) : Board :=
  let struck := if e.rules.beside then ((near.flatMap fun i => e.grid.beside i).filter fun j => 0 < b.crate.getD j 0 && !hit.getD j false).eraseDups else []
  (struck ++ (e.grid.cells.toList.filter fun i => hit.getD i false || near.contains i)).foldl Board.hitCell b

/-- A step of a cascade: the tiles that disappeared and the longest way of a tile in cells. -/
structure _root_.Gamelib.TileMatch.Step where
  cleared : Nat
  far : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Hit cells, make the new powers of the matches and count what happened. Nothing falls yet. A step always takes away more than it adds: with rules that turn a match of one tile into a power, that power does not appear. -/
def burst (b : Board) (hits : List Nat) (ms : List Match) (moved : List Nat) : Board :=
  let near := ms.flatMap (·.cells)
  let new := e.births b.piece ms moved fun i => 0 < b.clamp.getD i 0
  let (hit,fired) := e.spread b (hits ++ near)
  let c := e.strike b hit near
  let new := if new.isEmpty then [] else new.take (b.weight-c.weight-1)
  {fired.foldl (fun b p => b.add (.fired p)) c with piece := new.foldl put c.piece}
where
  put (ps : Array Nat) (x : Nat × Nat) : Array Nat := if ps.getD x.1 1 = 0 then ps.setIfInBounds x.1 x.2 else ps

/-- All matches of the present board. -/
def found (b : Board) : List Match := e.grid.matches_ e.rules.find b.piece

structure _root_.Gamelib.TileMatch.Settled where
  board : Board
  steps : List Step
  /-- The cascade came to its end. -/
  calm : Bool
  deriving Repr, Inhabited

/-- Clear matches and let the tiles fall until no match is left, at most `fuel` times. -/
def settle (moved : List Nat) (b : Board) : Nat → Settled
  | 0 => ⟨b,[],(e.found b).isEmpty⟩
  | n+1 =>
    let ms := e.found b
    if ms.isEmpty then ⟨b,[],true⟩ else
      let c := e.burst b [] ms moved
      let (d,far) := e.fall c
      let r := settle [] d n
      {r with steps := ⟨c.count .tile-b.count .tile,far⟩ :: r.steps}

/-- A calm board has no match. -/
theorem settle_calm {moved : List Nat} {b : Board} {n : Nat} (h : (e.settle moved b n).calm = true) :
    e.found (e.settle moved b n).board = [] := by
  induction n generalizing b moved with
  | zero => simpa [settle] using h
  | succ n ih =>
    simp only [settle] at h ⊢
    split
    · rename_i none_; simpa using none_
    · rename_i some_
      simp only [some_] at h
      exact ih h

/-! ## The end of a cascade -/

private theorem sum_modify (l : List Nat) (i : Nat) : (l.modify i (· - 1)).sum ≤ l.sum ∧ (0 < l[i]?.getD 0 → (l.modify i (· - 1)).sum < l.sum) := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      have := ih i
      simp only [List.modify_succ_cons,List.sum_cons,List.getElem?_cons_succ]
      omega

private theorem count_set (l : List Nat) (i : Nat) (x : Nat) :
    (l.set i 0).countP (· != 0) ≤ l.countP (· != 0) ∧ (l[i]?.getD 0 ≠ 0 → (l.set i 0).countP (· != 0) < l.countP (· != 0)) ∧ (l.set i x).countP (· != 0) ≤ l.countP (· != 0)+1 := by
  induction l generalizing i with
  | nil => simp
  | cons y l ih =>
    cases i with
    | zero => by_cases h : y = 0 <;> by_cases k : x = 0 <;> simp [h,k] <;> try omega
    | succ i =>
      have := ih i
      simp only [List.set_cons_succ,List.countP_cons,List.getElem?_cons_succ]
      omega

private theorem hitCell_less (b : Board) (i : Nat) :
    ((b.hitCell i).piece = b.piece ∧ (b.hitCell i).crate = b.crate ∧ (b.hitCell i).clamp = b.clamp ∧ colorOf (b.piece.getD i 0) = 0) ∨ (b.hitCell i).weight < b.weight := by
  have cr := sum_modify b.crate.toList i
  have cl := sum_modify b.clamp.toList i
  have pc := count_set b.piece.toList i 0
  have get (a : Array Nat) : a.toList[i]?.getD 0 = a.getD i 0 := by simp [Array.getD_eq_getD_getElem?]
  rw [get] at cr cl pc
  unfold Board.hitCell
  split
  · rename_i h
    right
    simp only
    split <;> simp only [Board.weight,Board.add,Array.toList_modify] <;> omega
  split
  · rename_i h
    right
    simp only [Board.weight,Array.toList_modify]
    omega
  simp only
  have same : (if 0 < b.under.getD i 0 then {b with under := b.under.modify i (· - 1)}.add .under else b).piece = b.piece ∧
      (if 0 < b.under.getD i 0 then {b with under := b.under.modify i (· - 1)}.add .under else b).crate = b.crate ∧
      (if 0 < b.under.getD i 0 then {b with under := b.under.modify i (· - 1)}.add .under else b).clamp = b.clamp := by split <;> simp [Board.add]
  generalize (if 0 < b.under.getD i 0 then {b with under := b.under.modify i (· - 1)}.add .under else b) = c at same ⊢
  obtain ⟨sp,sc,sl⟩ := same
  rw [sp]
  split
  · rename_i h
    left
    refine ⟨sp,sc,sl,?_⟩
    rcases h with h | h <;> rw [h] <;> decide
  · rename_i h
    right
    split <;> simp only [Board.weight,Board.add,Array.toList_setIfInBounds,sc,sl] <;> omega

private theorem hits_less (l : List Nat) (b : Board) :
    ((l.foldl Board.hitCell b).piece = b.piece ∧ (l.foldl Board.hitCell b).crate = b.crate ∧ (l.foldl Board.hitCell b).clamp = b.clamp ∧ ∀ i ∈ l, colorOf (b.piece.getD i 0) = 0) ∨
      (l.foldl Board.hitCell b).weight < b.weight := by
  induction l generalizing b with
  | nil => exact .inl ⟨rfl,rfl,rfl,by simp⟩
  | cons i l ih =>
    rw [List.foldl_cons]
    rcases hitCell_less b i with ⟨p,c,k,z⟩ | h <;> rcases ih (b.hitCell i) with ⟨p',c',k',z'⟩ | h'
    · refine .inl ⟨p'.trans p,c'.trans c,k'.trans k,fun j m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact z
      · rw [← p]; exact z' j m
    · have : (b.hitCell i).weight = b.weight := by simp only [Board.weight,p,c,k]
      exact .inr (by omega)
    · have : (l.foldl Board.hitCell (b.hitCell i)).weight = (b.hitCell i).weight := by simp only [Board.weight,p',c',k']
      exact .inr (by omega)
    · exact .inr (by omega)

private theorem put_weight (l : List (Nat × Nat)) (ps : Array Nat) : (l.foldl burst.put ps).toList.countP (· != 0) ≤ ps.toList.countP (· != 0)+l.length := by
  induction l generalizing ps with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons]
    refine Nat.le_trans (ih _) ?_
    have := (count_set ps.toList x.1 x.2).2.2
    unfold burst.put
    split <;> simp only [Array.toList_setIfInBounds,List.length_cons] <;> omega

/-- A step that clears a tile with a color on an open cell takes away more than it adds. -/
theorem burst_less {b : Board} {ms : List Match} {m : Match} {i : Nat} (mem : m ∈ ms) (here : i ∈ m.cells) (cell : i ∈ e.grid.cells) (color : colorOf (b.piece.getD i 0) ≠ 0)
    (hits moved : List Nat) : (e.burst b hits ms moved).weight < b.weight := by
  have less (hit : Array Bool) : (e.strike b hit (ms.flatMap (·.cells))).weight < b.weight := by
    refine (hits_less _ b).resolve_left fun h => color (h.2.2.2 i ?_)
    refine List.mem_append_right _ (List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr cell,?_⟩)
    have : (ms.flatMap (·.cells)).contains i = true := List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨m,mem,here⟩)
    rw [this,Bool.or_true]
  have fire (l : List Nat) (c : Board) : (l.foldl (fun b p => b.add (.fired p)) c).crate = c.crate ∧ (l.foldl (fun b p => b.add (.fired p)) c).clamp = c.clamp := by
    induction l generalizing c with
    | nil => exact ⟨rfl,rfl⟩
    | cons x l ih => exact ih _
  unfold burst
  simp only
  generalize e.spread b _ = s
  have l := less s.1
  generalize e.strike b s.1 _ = c at l ⊢
  generalize e.births _ _ _ _ = new
  have f := fire s.2 c
  have w := put_weight (if new.isEmpty then [] else new.take (b.weight-c.weight-1)) c.piece
  have n : (if new.isEmpty then [] else new.take (b.weight-c.weight-1)).length ≤ b.weight-c.weight-1 := by
    split
    · exact Nat.zero_le _
    · exact List.length_take_le ..
  simp only [Board.weight,f.1,f.2] at l n w ⊢
  omega

/-- Without new tiles a fall adds nothing. -/
theorem fall_weight (still : e.rules.refill = false) (b : Board) : (e.fall b).1.weight ≤ b.weight := by
  have run (l : List Motion) (ps : Array Nat) (none_ : ∀ m ∈ l, ∀ i t, m ≠ .pour i t) : (l.foldl Motion.run ps).toList.countP (· != 0) ≤ ps.toList.countP (· != 0) := by
    induction l generalizing ps with
    | nil => exact Nat.le_refl _
    | cons m l ih =>
      rw [List.foldl_cons]
      refine Nat.le_trans (ih _ fun m h => none_ m (List.mem_cons_of_mem _ h)) ?_
      cases m with
      | go a b =>
        simp only [Motion.run]
        split
        · unfold Array.swapIfInBounds
          split
          · split
            · exact Nat.le_of_eq ((Array.perm_iff_toList_perm.mp (Array.swap_perm ..)).countP_eq _)
            · exact Nat.le_refl _
          · exact Nat.le_refl _
        · exact Nat.le_refl _
      | pour i t => exact absurd rfl (none_ _ List.mem_cons_self i t)
      | leave i =>
        simp only [Motion.run]
        split
        · rw [Array.toList_setIfInBounds]; exact (count_set _ i 0).1
        · exact Nat.le_refl _
  have w := run (e.way b) b.piece (by
    intro m h i t eq
    subst eq
    simp [way,still] at h)
  simp only [fall,Board.weight,Board.add]
  omega

/-- Each match has a tile with a color on an open cell. -/
theorem found_cell {b : Board} {m : Match} (h : m ∈ e.found b) : ∃ i ∈ m.cells, i ∈ e.grid.cells ∧ colorOf (b.piece.getD i 0) ≠ 0 := by
  unfold found Grid.matches_ at h
  split at h
  · cases h
  · obtain ⟨i,cell,h⟩ := List.mem_flatMap.mp h
    simp only at h
    split at h
    · cases h
    rename_i color
    obtain ⟨⟨d,row⟩,-,h⟩ := List.mem_filterMap.mp h
    simp only at h
    split at h
    · cases h
    split at h
    · cases h
      refine ⟨i,?_,Array.mem_toList_iff.mp cell,by simpa using color⟩
      simp only [Grid.line]
      rw [ite_eq_right color]
      simp
    · cases h
  · rename_i least _
    rw [List.mem_reverse,← Array.foldl_toList] at h
    have all (l : List Nat) (s : List Match × Array Bool) (sub : ∀ i ∈ l, i ∈ e.grid.cells) (ok : ∀ m ∈ s.1, ∃ i ∈ m.cells, i ∈ e.grid.cells ∧ colorOf (b.piece.getD i 0) ≠ 0) :
        ∀ m ∈ (l.foldl (fun (out,seen) i => if seen.getD i true || colorOf (b.piece.getD i 0) == 0 then (out,seen) else
          let l := e.grid.group b.piece i
          (if least ≤ l.length then ⟨i :: l.filter (· != i),none⟩ :: out else out,l.foldl (·.setIfInBounds · true) seen)) s).1,
          ∃ i ∈ m.cells, i ∈ e.grid.cells ∧ colorOf (b.piece.getD i 0) ≠ 0 := by
      induction l generalizing s with
      | nil => exact ok
      | cons i l ih =>
        rw [List.foldl_cons]
        apply ih _ fun j h => sub j (List.mem_cons_of_mem _ h)
        obtain ⟨out,seen⟩ := s
        simp only
        split
        · exact ok
        · rename_i free
          simp only [Bool.or_eq_true,beq_iff_eq,not_or] at free
          simp only
          split
          · intro m h
            rcases List.mem_cons.mp h with rfl | h
            · exact ⟨i,List.mem_cons_self,sub i List.mem_cons_self,free.2⟩
            · exact ok m h
          · exact ok
    exact all _ ([],_) (fun i h => Array.mem_toList_iff.mp h) (by simp) m h

/-- Without new tiles each cascade ends, for any level and any rules. The number of tiles and needed hits is enough fuel. -/
theorem settle_ends (still : e.rules.refill = false) {moved : List Nat} {b : Board} {n : Nat} (enough : b.weight ≤ n) : (e.settle moved b n).calm = true := by
  have step (b : Board) (some_ : e.found b ≠ []) (moved : List Nat) : (e.fall (e.burst b [] (e.found b) moved)).1.weight < b.weight := by
    obtain ⟨m,h⟩ := List.exists_mem_of_ne_nil _ some_
    obtain ⟨i,here,cell,color⟩ := e.found_cell h
    exact Nat.lt_of_le_of_lt (e.fall_weight still _) (e.burst_less h here cell color [] moved)
  induction n generalizing b moved with
  | zero =>
    simp only [settle,List.isEmpty_iff]
    apply Classical.byContradiction
    intro h
    have := step b h moved
    omega
  | succ n ih =>
    simp only [settle]
    split
    · rfl
    · rename_i h
      have := step b (by simpa using h) moved
      exact ih (by omega)

/-! ## Acts -/

/-- A swap of these two tiles needs no match: two powers, or a gray power and a tile with a color. -/
def special (p q : Nat) : Bool :=
  let gray (p : Nat) : Bool := (e.power? p).any (·.gray)
  (kindOf p != 0 && kindOf q != 0) || (gray p && colorOf q != 0) || (gray q && colorOf p != 0)

private def path (b : Board) (diagonal : Bool) : List Nat → Bool
  | i :: j :: l => (e.grid.beside i diagonal).contains j && colorOf (b.piece.getD i 0) == colorOf (b.piece.getD j 0) && path b diagonal (j :: l)
  | _ => true

/-- The cell in which a tile stops that falls into a column from above, or `none` if the top cell is full. -/
def landing (b : Board) (column : Nat) : Option Nat :=
  let g := e.grid
  let col := g.cells.toList.filter fun i => i%g.row == column+1
  (col.takeWhile fun i => b.piece.getD i 0 == 0 && b.crate.getD i 0 == 0).getLast?

/-- Whether the rules allow an act. -/
def legal (b : Board) : Act → Bool
  | .swap i j => e.rules.control == .swap && [i+1,i+e.grid.row,i-1,i-e.grid.row].contains j && b.loose i && b.loose j &&
    (e.special (b.piece.getD i 0) (b.piece.getD j 0) || let ps := b.piece.swapIfInBounds i j; e.grid.matchedAt e.rules.find ps i || e.grid.matchedAt e.rules.find ps j)
  | .tap i => match e.rules.control with
    | .tap least => b.loose i && ((e.power? (b.piece.getD i 0)).isSome || least ≤ (e.grid.group b.piece i).length)
    | _ => false
  | .draw l => match e.rules.control with
    | .draw least diagonal => least ≤ l.length && l.all (fun i => b.loose i && colorOf (b.piece.getD i 0) != 0) && l.eraseDups.length == l.length && path e b diagonal l
    | _ => false
  | .drop l => match e.rules.control with
    | .drop count => l.length == count && (l.map (·.2)).isPerm b.hand &&
      match l with
      | [(x,_)] => (e.landing b x).isSome
      | [(x,_),(y,_)] => (x == y || x+1 == y || y+1 == x) && (e.landing b y).isSome &&
        (e.landing b x).any fun i => x != y || (e.landing {b with piece := b.piece.setIfInBounds i 1} x).isSome
      | _ => false
    | _ => false

/-- Follow neighbors of one color. The result has all paths of exactly `n` more cells, but at most `most` of them. -/
private def paths (b : Board) (diagonal : Bool) (most : Nat) : Nat → List Nat → List (List Nat)
  | 0,l => [l]
  | n+1,l => ((e.grid.beside (l.headD 0) diagonal).filter fun j => b.loose j && !l.contains j && colorOf (b.piece.getD j 0) == colorOf (b.piece.getD (l.headD 0) 0)).foldl
      (fun out j => if most ≤ out.length then out else out ++ paths b diagonal most n (j :: l)) []

/-- Make a drawn line longer while it can go on. -/
private def extend (b : Board) (diagonal : Bool) : Nat → List Nat → List Nat
  | 0,l => l
  | n+1,l => match (e.grid.beside (l.headD 0) diagonal).find? fun j => b.loose j && !l.contains j && colorOf (b.piece.getD j 0) == colorOf (b.piece.getD (l.headD 0) 0) with
    | some j => extend b diagonal n (j :: l) | none => l

/-- Legal acts of the player. The list is complete for swaps, taps and drops. For drawn lines it holds the first shortest lines from each cell and one long line for each of them. -/
def acts (b : Board) : List Act :=
  let g := e.grid
  let all : List Act := match e.rules.control with
  | .swap => g.cells.toList.flatMap fun i => [.swap i (i+1),.swap i (i+g.row)]
  | .tap _ => g.cells.toList.map .tap
  | .draw least diagonal => (g.cells.toList.flatMap fun i => if colorOf (b.piece.getD i 0) == 0 then [] else
      (paths e b diagonal 4 (least-1) [i]).flatMap fun l => [.draw l.reverse,.draw (extend e b diagonal g.cells.size l).reverse]).eraseDups
  | .drop _ =>
    let columns := List.range e.level.width
    match b.hand with
    | [a] => columns.map fun x => .drop [(x,a)]
    | [a,c] => (columns.flatMap fun x => [.drop [(x,a),(x,c)],.drop [(x,c),(x,a)],.drop [(x,a),(x+1,c)],.drop [(x,c),(x+1,a)]]).eraseDups
    | _ => []
  all.filter (e.legal b)

/-- `acts` lists only legal acts. -/
theorem acts_legal {b : Board} {a : Act} (h : a ∈ e.acts b) : e.legal b a = true := (List.mem_filter.mp h).2

/-- The cells that a swap of a power hits, and the board with the powers that a pair makes. The second piece lies in `j` after the swap. -/
def combine (b : Board) (i j : Nat) : Board × List Nat :=
  let p := b.piece.getD i 0; let q := b.piece.getD j 0
  let clear := (b.piece.setIfInBounds i 0).setIfInBounds j 0
  let own (p : Nat) (color : Option Nat) : List Nat := match e.power? p with | some x => e.area clear j x.area color | none => []
  -- A gray partner has no color, so the most frequent one counts.
  let partner (p : Nat) : Option Nat := if colorOf p == 0 then none else some (colorOf p)
  if kindOf p == 0 || kindOf q == 0 then
    let (t,x) := if kindOf p == 0 then (p,q) else (q,p)
    ({b with piece := clear},i :: j :: own x (some (colorOf t)))
  else
    let b := b.add .pair
    let (lo,hi) := if kindOf p ≤ kindOf q then (p,q) else (q,p)
    let entry : Option Pair := (e.rules.pairs.find? fun k => k.1 == (kindOf lo,kindOf hi) || k.1 == (kindOf hi,kindOf lo)).map (·.2)
    match entry with
    | some (.hit l) => ({b with piece := clear},i :: j :: l.flatMap fun a => e.area clear j a (some (max (colorOf p) (colorOf q))))
    | some (.turn l) =>
      let c := max (colorOf p) (colorOf q)
      let cells := e.grid.ofColor clear c
      ({b with piece := cells.zipIdx.foldl (fun ps (k,n) => ps.setIfInBounds k (tile c (l.getD (n%max 1 l.length) 0))) clear},i :: j :: cells)
    | none => ({b with piece := clear},i :: j :: own p (partner q) ++ own q (partner p))

/-- The first step of a legal act, before anything falls. -/
def first (b : Board) : Act → Board
  | .swap i j =>
    if e.special (b.piece.getD i 0) (b.piece.getD j 0) then
      let (c,hits) := e.combine b i j
      -- The two pieces count as cleared tiles.
      let own := [b.piece.getD i 0,b.piece.getD j 0].foldl (fun b p => let b := b.add .tile; if colorOf p == 0 then b else b.add (.color (colorOf p))) c
      let own := [b.piece.getD i 0,b.piece.getD j 0].foldl (fun b p => if kindOf p == 0 then b else b.add (.fired (kindOf p))) own
      e.burst own hits [] []
    else let c := {b with piece := b.piece.swapIfInBounds i j}; e.burst c [] (e.found c) [j,i]
  | .tap i => if (e.power? (b.piece.getD i 0)).isSome then e.burst b [i] [] [] else e.burst b [] [⟨e.grid.group b.piece i,none⟩] [i]
  | .draw l => e.burst b [] [⟨l,none⟩] l.reverse
  | .drop l => {b with piece := l.foldl (fun ps (x,t) => match e.landing {b with piece := ps} x with | some i => ps.setIfInBounds i t | none => ps) b.piece,hand := []}

/-- New tiles for the hand of a drop game. -/
def deal (b : Board) : Board := match e.rules.control with
  | .drop count => (List.range count).foldl (fun b k => let (t,d) := e.next k b.dice; {b with hand := b.hand ++ [t],dice := d}) {b with hand := []}
  | _ => b

/-- Play an act to its end. An illegal act gives no result. -/
def play? (b : Board) (a : Act) : Option Settled :=
  if e.legal b a then
    let c := e.first b a
    let (d,far) := e.fall c
    -- Without new tiles the cascade can use all the fuel that it needs.
    let r := e.settle [] d (if e.rules.refill then e.rules.most else max e.rules.most d.weight)
    some {board := e.deal r.board,steps := ⟨c.count .tile-b.count .tile,far⟩ :: r.steps,calm := r.calm}
  else none

theorem play?_isSome (b : Board) (a : Act) : (e.play? b a).isSome = e.legal b a := by unfold play?; split <;> simp_all

/-- An act that ends calmly leaves no match. -/
theorem play?_calm {b : Board} {a : Act} {r : Settled} (h : e.play? b a = some r) (calm : r.calm = true) : e.found r.board = [] := by
  unfold play? at h
  split at h
  · cases h
    have := e.settle_calm calm
    unfold deal
    split
    · rename_i count _
      have keep (l : List Nat) (b : Board) : (l.foldl (fun b k => let (t,d) := e.next k b.dice; {b with hand := b.hand ++ [t],dice := d}) b).piece = b.piece := by
        induction l generalizing b with
        | nil => rfl
        | cons x l ih => simp only [List.foldl_cons]; rw [ih]
      simpa [found,keep] using this
    · exact this
  · cases h

/-- Without new tiles each act comes to its end. With new tiles nobody can promise this, so read `calm`. -/
theorem play?_ends (still : e.rules.refill = false) {b : Board} {a : Act} {r : Settled} (h : e.play? b a = some r) : r.calm = true := by
  unfold play? at h
  split at h
  · cases h
    simp only [still]
    exact e.settle_ends still (Nat.le_max_right ..)
  · cases h

/-! ## Start and shuffle -/

/-- A board from which the player can go on: no match lies ready, and an act is legal. -/
def ready (b : Board) : Bool := (e.found b).isEmpty && !(e.acts b).isEmpty

/-- The tile makes a line of three with the two tiles before it, to the left or above. -/
def twin (ps : Array Nat) (i : Nat) : Bool := let c := colorOf (ps.getD i 0)
  c != 0 && [1,e.grid.row].any fun d => colorOf (ps.getD (i-d) 0) == c && colorOf (ps.getD (i-2*d) 0) == c

/-- Give spot `k` a tile by chance from the spots that have none yet, and draw again while it makes a line. -/
def seat (spots : Array Nat) (k : Nat) (ps : Array Nat) (d : Dice) : Nat → Array Nat × Dice
  | 0 => (ps,d)
  | n+1 =>
    let r := d.roll (spots.size-k)
    let qs := ps.swapIfInBounds (spots.getD k 0) (spots.getD (k+r.1) 0)
    if e.twin qs (spots.getD k 0) then seat spots k qs r.2 n else (qs,r.2)

/-- Exchange the listed cells by chance. The cells get their new tiles in the order of the list. -/
def mix (spots : Array Nat) (b : Board) : Board :=
  let r := (List.range spots.size).foldl (fun s k => e.seat spots k s.1 s.2 12) (b.piece,b.dice)
  {b with piece := r.1,dice := r.2}

/-- Mix the loose tiles without a power until the board is ready. `none` says that no order was found in `tries` tries. It does not prove that none exists. -/
def shuffle? (b : Board) (tries : Nat := 100) : Option Board :=
  let spots := e.grid.cells.filter fun i => b.loose i && kindOf (b.piece.getD i 0) == 0 && b.piece.getD i 0 != dropPiece
  go spots b tries
where
  go (spots : Array Nat) (b : Board) : Nat → Option Board
  | 0 => none
  | n+1 => let c := e.mix spots b; if e.ready c then some c else go spots c n

private theorem swap_perm (ps : Array Nat) (i j : Nat) : (ps.swapIfInBounds i j).Perm ps := by
  simp only [Array.swapIfInBounds]
  split
  · split
    · exact Array.swap_perm ..
    · exact Array.Perm.refl _
  · exact Array.Perm.refl _

private theorem seat_perm (spots : Array Nat) (k n : Nat) (ps : Array Nat) (d : Dice) : (e.seat spots k ps d n).1.Perm ps := by
  induction n generalizing ps d with
  | zero => exact Array.Perm.refl _
  | succ n ih =>
    unfold seat
    simp only
    split
    · exact (ih _ _).trans (swap_perm ..)
    · exact swap_perm ..

private theorem mix_perm (spots : Array Nat) (b : Board) : (e.mix spots b).piece.Perm b.piece := by
  suffices h : ∀ (l : List Nat) (s : Array Nat × Dice), (l.foldl (fun s k => e.seat spots k s.1 s.2 12) s).1.Perm s.1 from h _ (b.piece,b.dice)
  intro l
  induction l with
  | nil => exact fun _ => Array.Perm.refl _
  | cons k l ih => exact fun s => (ih _).trans (e.seat_perm ..)

/-- A shuffled board is ready and has the same tiles. -/
theorem shuffle?_ready {b c : Board} {tries : Nat} (h : e.shuffle? b tries = some c) : e.found c = [] ∧ e.acts c ≠ [] ∧ c.piece.Perm b.piece := by
  unfold shuffle? at h
  generalize (e.grid.cells.filter _) = spots at h
  suffices all : ∀ n b, shuffle?.go e spots b n = some c → e.ready c = true ∧ c.piece.Perm b.piece by
    obtain ⟨r,p⟩ := all _ _ h
    simp only [ready,Bool.and_eq_true,List.isEmpty_iff,Bool.not_eq_true',List.isEmpty_eq_false_iff] at r
    exact ⟨r.1,r.2,p⟩
  intro n
  induction n with
  | zero => intro b h; cases h
  | succ n ih =>
    intro b h
    simp only [shuffle?.go] at h
    split at h
    · rename_i ok; cases h; exact ⟨ok,e.mix_perm spots b⟩
    · obtain ⟨r,p⟩ := ih _ h; exact ⟨r,p.trans (e.mix_perm spots b)⟩

/-- Fill the open cells with single tiles, so that no line of three lies ready. -/
def fill (dice : Dice) : Board := Id.run do
  let g := e.grid; let l := e.level
  let layer (zs : List (Zone × Nat)) : Array Nat := (Array.range g.size).map fun i =>
    if g.open_.getD i false then ((zs.find? fun (z,_) => z.has (i%g.row-1) (i/g.row-1)).map (·.2)).getD 0 else 0
  let mut b : Board := {piece := Array.replicate g.size 0,under := layer l.under,crate := layer l.crates,clamp := layer l.clamps,got := Array.replicate (19+e.rules.powers.length) 0,dice}
  for i in g.cells do if b.crate.getD i 0 == 0 && l.bare < i/g.row then
    let twin (d : Nat) : Nat := let c := b.piece.getD (i-d) 0; if c != 0 && b.piece.getD (i-2*d) 0 == c then c else 0
    let mut (t,d) := e.next (i%g.row-1) b.dice
    for _ in [0:30] do
      if t == twin 1 || t == twin g.row then (t,d) := e.next (i%g.row-1) d
    b := {b with piece := b.piece.setIfInBounds i t,dice := d}
  for x in l.drops do
    if let some (top,_) := g.ends.find? fun (a,_) => a%g.row == x+1 then b := {b with piece := b.piece.setIfInBounds top dropPiece}
  -- A clamp needs a tile.
  let clamp := b.clamp.mapIdx fun i n => if b.piece.getD i 0 == 0 then 0 else n
  return e.deal {b with clamp}

/-- The start board for some dice. `none` says that no ready board was found. -/
def start? (dice : Dice) : Option Board := let b := e.fill dice; if e.ready b then some b else e.shuffle? b

/-- A start board has no ready match and at least one legal act. -/
theorem start?_ready {dice : Dice} {b : Board} (h : e.start? dice = some b) : e.found b = [] ∧ e.acts b ≠ [] := by
  unfold start? at h
  simp only at h
  split at h
  · rename_i ok
    cases h
    simp only [ready,Bool.and_eq_true,List.isEmpty_iff,Bool.not_eq_true',List.isEmpty_eq_false_iff] at ok
    exact ok
  · exact ⟨(e.shuffle?_ready h).1,(e.shuffle?_ready h).2.1⟩

end Engine
end Gamelib.TileMatch
