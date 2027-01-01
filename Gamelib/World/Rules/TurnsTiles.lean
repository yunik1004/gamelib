import Gamelib.World.Rules.TurnsTable

/-! Puzzles of tiles as a closed game for `tables`: swap two neighbors, tap a group, draw a line, drop tiles into a column, or lay whole shapes. Tiles disappear in lines, in groups or as full
rows, the others fall, and this goes on until nothing matches. Sizes, colors, powers, blockers, goals and the limit of moves are data. One player can play for the goals, and several players take
turns for points.

Each move tells the world what it did: the events `cleared` with the color, `fired` with the name of a power, `broke` for blockers and `chain` with the number of steps. So a reaction can turn red
tiles into blows. A cell is `row*width + column`, and row 0 is the top. Limits: the grid has squares, a tile covers one cell, and tiles that a hand lays always come from the top. -/

namespace Gamelib.World.Rules.Turns
open Lab (Dice)
namespace Tiles

/-- The cells that a power hits around its own cell. `color` takes all tiles of the color that lies beside it in a swap, or of the most frequent one. -/
inductive Area where | row (wide : Nat := 0) | column (wide : Nat := 0) | block (radius : Nat) | color | all
  deriving Repr, BEq, DecidableEq, Inhabited
/-- What makes a power: a line of this size (in a row, in a column or both), a crossing of two lines, or a group. -/
inductive Shape where | line (size : Nat) (row : Option Bool := none) | cross | group (size : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited
/-- `births` lists what makes the power. A `gray` power has no color and never matches. A swap with any tile fires it. -/
structure Power where
  name : String
  area : Area
  births : List Shape := []
  gray : Bool := false
  deriving Repr, BEq, Inhabited
/-- What a swap of two powers does, in any order: hit these areas, or turn all tiles of the color of the partner into these powers and fire them. -/
inductive Pair where | hit (areas : List Area) | turn (powers : List Nat)
  deriving Repr, BEq, Inhabited
/-- Tiles that disappear by themselves. Full rows take the rows above down with them. -/
inductive Find where | line (least : Nat := 3) | group (least : Nat := 4) | rows | none
  deriving Repr, BEq, DecidableEq, Inhabited
/-- What a player does. Shapes are lists of column and row from their upper left cell. With `falls` a shape falls from the top. A player holds `hand` tiles or shapes. -/
inductive Control where
  | swap
  | tap (least : Nat := 2)
  | draw (least : Nat := 3) (diagonal : Bool := true)
  | drop (hand : Nat := 1)
  | lay (shapes : List (List (Nat × Nat))) (hand : Nat := 1) (falls : Bool := true)
  deriving Repr, BEq, Inhabited
/-- What a goal counts. `cover` are layers under the tiles, and `gift` are pieces that leave at the bottom. -/
inductive What where | tiles | color (c : Nat) | cover | crate | gift | power (p : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The way of a fall. -/
inductive Way where | down | up | left | right
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A puzzle. Colors count from 1. `crates`, `clamps` and `covers` give the hits for a cell: a crate fills its cell, a clamp holds its tile, and a cover lies under the tile. Without goals the
player with the most points wins after `moves` moves of each player. -/
structure Puzzle where
  width : Nat := 7
  height : Nat := 8
  colors : Nat := 5
  /-- How often each color comes. Without an entry it is 1. -/
  weights : List Nat := []
  control : Control := .swap
  find : Find := .line 3
  refill : Bool := true
  slides : Bool := true
  /-- Where the tiles fall, move after move: with `[.down,.left]` every second move they fall to the left. -/
  falls : List Way := [.down]
  /-- So many crates grow over neighbors after each move that breaks no crate. -/
  grows : Nat := 0
  powers : List Power := []
  pairs : List ((Nat × Nat) × Pair) := []
  holes : List Nat := []
  crates : List (Nat × Nat) := []
  clamps : List (Nat × Nat) := []
  covers : List (Nat × Nat) := []
  gifts : List Nat := []
  /-- Rows without tiles at the start, from the top. -/
  bare : Nat := 0
  goals : List (What × Nat) := []
  moves : Nat := 20
  /-- The most steps of one cascade. -/
  most : Nat := 50
  deriving Repr, Inhabited

/-- A position. A tile is its color plus 16 times the number of its power. 15 is a gift, and 0 is empty. -/
structure Board where
  seats : Nat
  tile : Array Nat
  crate : Array Nat
  clamp : Array Nat
  cover : Array Nat
  hands : Array (List Nat) := #[]
  got : List (What × Nat) := []
  points : Array Nat := #[]
  turn : Nat := 0
  stuck : Bool := false
  dice : Dice
  deriving Repr, Inhabited

/-- The color of a tile, and 0 for none. -/
def color (t : Nat) : Nat := if t % 16 = 15 then 0 else t % 16
/-- The number of the power of a tile from 1, and 0 for none. -/
def power (t : Nat) : Nat := t/16

variable (p : Puzzle)

/-- The number of cells. -/
def Puzzle.size : Nat := p.width*p.height
/-- The cell exists and is no hole. -/
def Puzzle.isOpen (c : Nat) : Bool := c < p.size && !p.holes.contains c
private def sides (c : Nat) (diagonal : Bool := false) : List Nat :=
  let (x,y) := (c % p.width,c/p.width)
  (if 0 < x then [c-1] else []) ++ (if x+1 < p.width then [c+1] else []) ++ (if 0 < y then [c-p.width] else []) ++ (if y+1 < p.height then [c+p.width] else []) ++
  if !diagonal then [] else (if 0 < x && 0 < y then [c-p.width-1] else []) ++ (if x+1 < p.width && 0 < y then [c-p.width+1] else []) ++
    (if 0 < x && y+1 < p.height then [c+p.width-1] else []) ++ if x+1 < p.width && y+1 < p.height then [c+p.width+1] else []
/-- All connected tiles of one color. -/
def group (b : Board) (c : Nat) : List Nat := Id.run do
  let k := color (b.tile.getD c 0)
  if k = 0 then return []
  let mut seen := (Array.replicate p.size false).setIfInBounds c true
  let mut out := #[c]
  for n in [0:p.size] do
    let some d := out[n]? | break
    for e in sides p d do if color (b.tile.getD e 0) == k && !seen.getD e true then
      seen := seen.setIfInBounds e true
      out := out.push e
  return out.toList
/-- The matches now. The second part is true for a row, false for a column, and missing for a group. -/
def matches_ (b : Board) : List (List Nat × Option Bool) := Id.run do
  let mut out := #[]
  let at_ (c : Nat) : Nat := color (b.tile.getD c 0)
  match p.find with
  | .none => return []
  | .rows => for y in [0:p.height] do
      let l := ((List.range p.width).map (y*p.width + ·)).filter p.isOpen
      if !l.isEmpty && l.all fun c => at_ c != 0 then out := out.push (l,some true)
  | .group least =>
    let mut seen := Array.replicate p.size false
    for c in [0:p.size] do
      if at_ c = 0 || seen.getD c true then continue
      let l := group p b c
      for d in l do seen := seen.setIfInBounds d true
      if least ≤ l.length then out := out.push (l,none)
  | .line least => for (wide,long,step,next,row) in [(p.height,p.width,p.width,1,true),(p.width,p.height,1,p.width,false)] do
      for a in [0:wide] do
        let mut run : List Nat := []
        for k in [0:long+1] do
          let c := a*step + k*next
          if k < long && at_ c != 0 && (run.head?).all (at_ · == at_ c) then run := c :: run else
            if least ≤ run.length then out := out.push (run.reverse,some row)
            run := if k < long && at_ c != 0 then [c] else []
  return out.toList
/-- The cells that a power at the cell `c` hits. `k` is the color beside it. -/
def area (b : Board) (c : Nat) (a : Area) (k : Nat := 0) : List Nat :=
  let (x,y) := (c % p.width,c/p.width)
  let near (m n d : Nat) : Bool := m ≤ n + d && n ≤ m + d
  (List.range p.size).filter fun e => p.isOpen e && match a with
    | .row d => near (e/p.width) y d
    | .column d => near (e % p.width) x d
    | .block r => near (e/p.width) y r && near (e % p.width) x r
    | .all => true
    | .color =>
      let k := if k != 0 then k else ((List.range p.colors).foldl (fun (m : Nat × Nat) i => let n := b.tile.countP (color · == i+1); if m.2 < n then (i+1,n) else m) (1,0)).1
      color (b.tile.getD e 0) == k

private def note (b : Board) (w : What) (n : Nat := 1) : Board := {b with got := if b.got.any (·.1 == w) then b.got.map fun (v,m) => if v == w then (v,m+n) else (v,m) else (w,n) :: b.got}
/-- How much of this kind the players have cleared. -/
def count (b : Board) (w : What) : Nat := (b.got.lookup w).getD 0

/-- Hit cells once. Powers that are hit fire too, and matches also damage the crates next to them. -/
private def burst (b : Board) (hits : List Nat) (found : List (List Nat × Option Bool)) (moved : List Nat) : Board := Id.run do
  let mut b := b
  let cells := (hits ++ found.flatMap (·.1)).eraseDups
  let mut hit := Array.replicate p.size false
  let mut todo := cells.toArray
  for n in [0:p.size*2] do
    let some c := todo[n]? | break
    if hit.getD c true then continue
    hit := hit.setIfInBounds c true
    if 0 < b.clamp.getD c 0 || 0 < b.crate.getD c 0 then continue
    if let some w := if power (b.tile.getD c 0) = 0 then none else p.powers[power (b.tile.getD c 0) - 1]? then
      b := note b (.power (power (b.tile.getD c 0)))
      todo := todo ++ (area p b c w.area (color (b.tile.getD c 0))).toArray
  -- New powers of the matches, on a cell that the player moved if possible.
  let mut births : List (Nat × Nat) := []
  for (l,row) in found do
    let fits : Shape → Bool
      | .line n r => row.isSome && n ≤ l.length && (r.isNone || r == row)
      | .cross => found.any fun (m,r) => row == some true && r == some false && m.any l.contains
      | .group n => row.isNone && n ≤ l.length
    let born := (p.powers.zipIdx.filterMap fun (w,i) => if w.births.any fits then some (i+1,
        (w.births.filterMap fun s => if fits s then some (match s with | .line n _ | .group n => n | .cross => 4) else none).foldl max 0) else none)
    if let some (w,_) := born.foldl (init := none) fun (m : Option (Nat × Nat)) x => if m.all (·.2 < x.2) then some x else m then
      let c := ((moved.find? l.contains).orElse fun _ => l[l.length/2]?).getD 0
      if !births.any (fun (d,_) => l.contains d) then births := (c,w) :: births
  let beside := found.flatMap fun (l,_) => l.flatMap (sides p ·)
  for c in [0:p.size] do
    if 0 < b.crate.getD c 0 then
      if hit.getD c false || beside.contains c then
        b := {b with crate := b.crate.modify c (· - 1)}
        if b.crate.getD c 0 = 0 then b := note b .crate
    else if hit.getD c false then
      if 0 < b.clamp.getD c 0 then b := {b with clamp := b.clamp.modify c (· - 1)}
      else
        let t := b.tile.getD c 0
        if t != 0 && t != 15 then
          b := note (note b .tiles) (.color (color t))
          if 0 < b.cover.getD c 0 then
            b := {b with cover := b.cover.modify c (· - 1)}
            if b.cover.getD c 0 = 0 then b := note b .cover
          let w := ((births.lookup c).getD 0)
          b := {b with tile := b.tile.setIfInBounds c (if w = 0 then 0 else 16*w + if (p.powers[w-1]?).any (·.gray) then 0 else color t)}
  if p.find == .rows then
    -- What lies above a full row goes down by one row.
    for (l,_) in found do
      let y := (l.headD 0)/p.width
      for k in [0:y] do
        let up := y - k - 1
        for x in [0:p.width] do
          let (c,d) := (up*p.width + x,(up+1)*p.width + x)
          if b.tile.getD d 1 = 0 && p.isOpen d && b.crate.getD c 0 = 0 && b.clamp.getD c 0 = 0 then b := {b with tile := (b.tile.setIfInBounds d (b.tile.getD c 0)).setIfInBounds c 0}
  return b

private def newTile (b : Board) : Nat × Board :=
  let weight (c : Nat) : Nat := p.weights.getD c 1
  let (k,dice) := b.dice.roll ((List.range p.colors).foldl (fun n c => n + weight c) 0)
  (((List.range p.colors).foldl (fun (k,c,found) i => if found then (k,c,true) else if k < weight i then (k,i+1,true) else (k - weight i,c,false)) (k,1,false)).2.1,{b with dice})

/-- The cells of the board in lanes along the fall, each from its floor to the cell where new tiles come in. -/
def Puzzle.lanes (way : Way) : Array (Array Nat) :=
  let (w,h) := (p.width,p.height)
  match way with
  | .down => (Array.range w).map fun x => (Array.range h).map fun k => (h-1-k)*w + x
  | .up => (Array.range w).map fun x => (Array.range h).map fun k => k*w + x
  | .left => (Array.range h).map fun y => (Array.range w).map fun k => y*w + k
  | .right => (Array.range h).map fun y => (Array.range w).map fun k => y*w + (w-1-k)

/-- Let all tiles fall, and let new ones come. -/
def fall (b : Board) : Board := Id.run do
  if p.find == .rows then return b
  let lanes := p.lanes (p.falls.getD (b.turn % max 1 p.falls.length) .down)
  let mut b := b
  for _ in [0:p.size] do
    let mut go := false
    for lane in lanes do
      for c in lane, k in [0:lane.size] do
        if !p.isOpen c || b.tile.getD c 1 != 0 || b.crate.getD c 0 != 0 then continue
        let mut top := true
        for j in [k+1:lane.size] do
          let d := lane.getD j 0
          if !p.isOpen d then continue
          if 0 < b.crate.getD d 0 || 0 < b.clamp.getD d 0 then
            top := false
            break
          if b.tile.getD d 0 != 0 then
            b := {b with tile := (b.tile.setIfInBounds c (b.tile.getD d 0)).setIfInBounds d 0}
            top := false
            go := true
            break
        if top && p.refill then
          let (t,n) := newTile p b
          b := {n with tile := n.tile.setIfInBounds c t}
          go := true
      -- A gift leaves at the last open cell of its lane.
      if let some c := lane.find? p.isOpen then
        if b.tile.getD c 0 = 15 then
          b := note {b with tile := b.tile.setIfInBounds c 0} .gift
          go := true
    if !go && p.slides then
      -- One tile slides into a cell that nothing reaches along its lane, and then all fall again.
      for k in [0:(lanes.getD 0 #[]).size - 1] do
        for l in [0:lanes.size] do
          let c := (lanes.getD l #[]).getD k 0
          if !go && p.isOpen c && b.tile.getD c 1 = 0 && b.crate.getD c 0 = 0 then
            for m in (if 0 < l then [l-1] else []) ++ if l+1 < lanes.size then [l+1] else [] do
              let d := (lanes.getD m #[]).getD (k+1) 0
              if !go && p.isOpen d && b.tile.getD d 0 != 0 && b.clamp.getD d 0 = 0 && b.crate.getD d 0 = 0 then
                b := {b with tile := (b.tile.setIfInBounds c (b.tile.getD d 0)).setIfInBounds d 0}
                go := true
    if !go then break
  return b

/-- Clear and fall until nothing matches: the position and the number of steps. -/
def settle (b : Board) (moved : List Nat) : Board × Nat := Id.run do
  let mut b := b
  let mut n := 0
  for _ in [0:p.most] do
    let l := matches_ p b
    if l.isEmpty then break
    b := fall p (burst p b [] l (if n = 0 then moved else []))
    n := n+1
  return (b,n)

/-- A move. `lay` and `drop` name the place in the hand and the cell or the column. -/
inductive Move where | swap (a b : Nat) | tap (c : Nat) | draw (l : List Nat) | put (hand at_ : Nat)
  deriving Repr, BEq, Inhabited
/-- A move as the text of an order. -/
def Move.text : Move → String | .swap a b => s!"swap {a} {b}" | .tap c => s!"tap {c}" | .draw l => "draw " ++ " ".intercalate (l.map toString) | .put h c => s!"put {h} {c}"
/-- The move of a text. -/
def Move.read? (s : String) : Option Move := match s.splitOn " " with
  | ["swap",a,b] => do some (.swap (← a.toNat?) (← b.toNat?))
  | ["tap",c] => do some (.tap (← c.toNat?))
  | "draw" :: l => do some (.draw (← l.mapM (·.toNat?)))
  | ["put",h,c] => do some (.put (← h.toNat?) (← c.toNat?))
  | _ => none

private def loose (b : Board) (c : Nat) : Bool := p.isOpen c && b.tile.getD c 0 != 0 && b.clamp.getD c 0 = 0 && b.crate.getD c 0 = 0
private def free (b : Board) (c : Nat) : Bool := p.isOpen c && b.tile.getD c 1 = 0 && b.crate.getD c 0 = 0
private def swapped (b : Board) (x y : Nat) : Board := {b with tile := b.tile.swapIfInBounds x y}
/-- The cells of a shape with its upper left cell at `c`, after its fall. -/
private def landing (b : Board) (shape : List (Nat × Nat)) (c : Nat) (falls : Bool) : Option (List Nat) := Id.run do
  let at_ (y : Nat) : Option (List Nat) := shape.mapM fun (dx,dy) => let (x,y) := (c % p.width + dx,y + dy); if x < p.width && y < p.height &&
      free p b (y*p.width + x) then some (y*p.width + x) else none
  if !falls then return at_ (c/p.width)
  let mut out := none
  for y in [0:p.height] do match at_ y with | some l => out := some l | none => break
  return out

/-- The position allows the move. A swap must make a match or fire a power. -/
def legal (b : Board) (m : Move) : Bool := match p.control,m with
  | .swap,.swap x y => (sides p x).contains y && loose p b x && loose p b y &&
    let (s,t) := (b.tile.getD x 0,b.tile.getD y 0)
    let gray (t : Nat) : Bool := power t != 0 && (p.powers[power t - 1]?).any (·.gray)
    power s != 0 && power t != 0 || gray s || gray t || let c := swapped b x y; (matches_ p c).any fun (l,_) => l.contains x || l.contains y
  | .tap least,.tap c => loose p b c && (power (b.tile.getD c 0) != 0 || least ≤ (group p b c).length)
  | .draw least d,.draw l => least ≤ l.length && l.eraseDups.length = l.length && l.all (fun c => loose p b c && color (b.tile.getD c 0) != 0 &&
      color (b.tile.getD c 0) == color (b.tile.getD (l.headD 0) 0)) &&
    (l.zip (l.drop 1)).all fun (x,y) => (sides p x d).contains y
  | .drop _,.put h x => x < p.width && h < (b.hands.getD (b.turn % max 1 b.seats) []).length && (landing p b [(0,0)] x true).isSome
  | .lay shapes _ falls,.put h c => match (b.hands.getD (b.turn % max 1 b.seats) [])[h]? with
    | some k => (landing p b (shapes.getD k []) c falls).isSome
    | none => false
  | _,_ => false

/-- The legal moves. For drawn lines these are the shortest ones and a long one from each cell. -/
def moves (b : Board) : List Move :=
  let cells := List.range p.size
  let hand := b.hands.getD (b.turn % max 1 b.seats) []
  let all : List Move := match p.control with
    | .swap => cells.flatMap fun c => (if c % p.width + 1 < p.width then [.swap c (c+1)] else []) ++ if c + p.width < p.size then [.swap c (c+p.width)] else []
    | .tap _ => (cells.filter fun c => power (b.tile.getD c 0) != 0 || (group p b c).head? == some c && !(group p b c).any (· < c)).map .tap
    | .draw least d => cells.flatMap fun c =>
      let next (l : List Nat) : Option Nat := (sides p (l.headD 0) d).find? fun e => !l.contains e && loose p b e && color (b.tile.getD e 0) == color (b.tile.getD c 0)
      let grow (n : Nat) : List Nat := n.repeat (fun l => match next l with | some e => e :: l | none => l) [c]
      [.draw (grow (least-1)).reverse,.draw (grow p.size).reverse]
    | .drop _ => (List.range hand.length).flatMap fun h => (List.range p.width).map (.put h)
    | .lay _ _ falls => (List.range hand.length).flatMap fun h => (List.range (if falls then p.width else p.size)).map (.put h)
  all.filter (legal p b)

private def deal (b : Board) (seat : Nat) : Board := Id.run do
  let (n,kinds) := match p.control with | .drop n => (n,p.colors) | .lay l n _ => (n,l.length) | _ => (0,0)
  let mut b := b
  for _ in [(b.hands.getD seat []).length:n] do
    let (k,dice) := b.dice.roll kinds
    b := {b with dice,hands := b.hands.modify seat (· ++ [if p.control matches .drop _ then k+1 else k])}
  return b

private def act (b : Board) (m : Move) : Board × Nat := match m with
  | .swap x y =>
    let c := swapped b x y
    let (s,t) := (c.tile.getD x 0,c.tile.getD y 0)
    let special (t : Nat) : Bool := power t != 0 && (p.powers[power t - 1]?).any (·.gray)
    let pair := if power s = 0 || power t = 0 then none else (p.pairs.find? fun (q,_) => q == (power s,power t) || q == (power t,power s)).map (·.2)
    let out (b : Board) (hits : List Nat) : Board × Nat := let (b,n) := settle p (fall p (burst p {b with tile := (b.tile.modify x color).modify y color} ([x,y] ++ hits) [] [])) []; (b,n+1)
    match pair with
    | some (.hit l) => out c (l.flatMap fun a => area p c y a (color s))
    | some (.turn l) =>
      let k := max (color s) (color t)
      let cells := (area p c y .color k).filter (loose p c)
      let c' := (cells.zipIdx).foldl (fun b (e,i) => {b with tile := b.tile.setIfInBounds e (k + 16*l.getD (i % max 1 l.length) 0)}) c
      out c' cells
    | none =>
      if power s != 0 && power t != 0 || special s || special t then
        out c ([(s,x,t),(t,y,s)].flatMap fun (u,e,v) => match if power u = 0 then none else p.powers[power u - 1]? with | some w => area p c e w.area (color v) | none => [])
      else settle p c [x,y]
  | .tap c => let b := if power (b.tile.getD c 0) != 0 then burst p b [c] [] [] else burst p b [] [(group p b c,none)] [c]
    let (b,n) := settle p (fall p b) []; (b,n+1)
  | .draw l => let (b,n) := settle p (fall p (burst p b [] [(l,none)] l.reverse)) []; (b,n+1)
  | .put h c =>
    let seat := b.turn % max 1 b.seats
    let k := (b.hands.getD seat []).getD h 0
    let (cells,t) := match p.control with | .lay shapes _ falls => (landing p b (shapes.getD k []) c falls,k % max 1 p.colors + 1) | _ => (landing p b [(0,0)] c true,k)
    let cells := cells.getD []
    settle p {b with tile := cells.foldl (fun (a : Array Nat) e => a.setIfInBounds e t) b.tile,hands := b.hands.modify seat (·.eraseIdx h)} cells

/-- Mix the loose tiles until nothing matches and a move is legal. If this fails, the puzzle is stuck. -/
private def ready (b : Board) : Board := Id.run do
  if !(moves p b).isEmpty && (matches_ p b).isEmpty then return b
  match p.control with | .drop _ | .lay .. => return {b with stuck := (moves p b).isEmpty} | _ => pure ()
  let spots := ((List.range p.size).filter fun c => loose p b c && power (b.tile.getD c 0) = 0 && b.tile.getD c 0 != 15).toArray
  let mut b := b
  for _ in [0:100] do
    for k in [0:spots.size] do
      let (j,dice) := b.dice.roll (spots.size - k)
      b := {b with dice,tile := b.tile.swapIfInBounds (spots.getD k 0) (spots.getD (k+j) 0)}
    if (matches_ p b).isEmpty && !(moves p b).isEmpty then return b
  return {b with stuck := true}

/-- The first position: no match, and at least one legal move. -/
def start (seats : Nat) (dice : Dice) : Board := Id.run do
  let row (l : List (Nat × Nat)) : Array Nat := (Array.range p.size).map fun c => (l.lookup c).getD 0
  let empty := match p.control with | .drop _ | .lay .. => true | _ => false
  let layers : Board := {seats,tile := Array.replicate p.size 0,crate := row p.crates,clamp := row p.clamps,cover := row p.covers,dice}
  let mut b := {layers with hands := Array.replicate seats [],points := Array.replicate seats 0}
  for c in [0:p.size] do
    if !p.isOpen c || 0 < b.crate.getD c 0 || c/p.width < p.bare || empty then continue
    if p.gifts.contains c then b := {b with tile := b.tile.setIfInBounds c 15} else
    for _ in [0:20] do
      let (t,n) := newTile p b
      b := {n with tile := n.tile.setIfInBounds c t}
      let same (d : Nat) : Bool := color (b.tile.getD d 0) == t
      if !(1 < c % p.width && same (c-1) && same (c-2) || 2*p.width ≤ c && same (c-p.width) && same (c-2*p.width)) then break
  for i in [0:seats] do b := deal p b i
  return ready p b

/-- Crates grow over tiles beside them, if the move from `a` to `b` has hit none. -/
private def spread (a b : Board) : Board := Id.run do
  if a.crate != b.crate then return b
  let mut b := b
  for _ in [0:p.grows] do
    let next := ((List.range p.size).filter fun c => loose p b c && b.tile.getD c 0 != 15 && (sides p c).any fun d => 0 < b.crate.getD d 0)
    if next.isEmpty then break
    let (k,dice) := b.dice.roll next.length
    let c := next.getD k 0
    b := {b with dice,tile := b.tile.setIfInBounds c 0,crate := b.crate.setIfInBounds c 1}
  return b

/-- The puzzle as a closed game. -/
def game : Closed Board Move where
  start := start p
  asks b i := b.turn % max 1 b.seats == i
  read := Move.read?
  write := Move.text
  legal b _ m := legal p b m
  step b i m :=
    let (c,n) := act p b m
    let c := spread p b c
    let c := ready p (deal p {c with turn := c.turn + 1,points := c.points.modify i (· + (count c .tiles - count b .tiles)*max 1 n)} i)
    let more (w : What) : Float := (count c w - count b w).real
    let row (kind what : String) (x : Float) : List (String × String × Float) := if 0 < x then [(kind,what,x)] else []
    (c,(List.range p.colors).flatMap (fun k => row "cleared" (toString (k+1)) (more (.color (k+1)))) ++ row "broke" "crate" (more .crate) ++ row "broke" "cover" (more .cover) ++
        row "cleared" "gift" (more .gift) ++
      (p.powers.zipIdx.flatMap fun (w,k) => row "fired" w.name (more (.power (k+1)))) ++ row "chain" "" n.real)
  over? b :=
    let all := List.range b.seats
    if !p.goals.isEmpty && p.goals.all fun (w,n) => n ≤ count b w then some all
    else if b.stuck || p.moves*b.seats ≤ b.turn then some (if !p.goals.isEmpty then [] else let m := b.points.foldl max 0; all.filter fun i => b.points.getD i 0 == m) else none
  moves b _ := moves p b
  hide b _ d := {b with dice := d}

end Tiles
end Gamelib.World.Rules.Turns
