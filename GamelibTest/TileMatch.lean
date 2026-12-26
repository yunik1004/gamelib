import Gamelib.Simulation.TileMatch

/-! Compare the board engine with a second version that is slow and simple, on random boards. Then test each rule with small boards. -/

namespace GamelibTest.TileMatchCases
open Gamelib Gamelib.Lab Gamelib.TileMatch

/-! ## A second version

It reads cells by column and row from one, moves one tile by one cell at a time and finds hit cells by repeated union. It does not use the engine. -/

structure Slow where
  w : Nat
  h : Nat
  closed : List (Nat × Nat)
  /-- Piece, layers below, crate and clamp of each cell. -/
  cell : List ((Nat × Nat) × (Nat × Nat × Nat × Nat))
  dice : Dice
  gone : Nat := 0
  /-- Cleared tiles, and the kinds of all powers that fired. -/
  cleared : Nat := 0
  fired : List Nat := []

namespace Slow
def spots (s : Slow) : List (Nat × Nat) := ((List.range s.h).flatMap fun y => (List.range s.w).map fun x => (x+1,y+1)).filter fun c => !s.closed.contains c
def look (s : Slow) (c : Nat × Nat) : Nat × Nat × Nat × Nat := (s.cell.lookup c).getD (0,0,0,0)
def put (s : Slow) (c : Nat × Nat) (v : Nat × Nat × Nat × Nat) : Slow := {s with cell := (c,v) :: s.cell.filter (·.1 != c)}
def color (s : Slow) (c : Nat × Nat) : Nat := let p := (s.look c).1 % 16; if p == 15 then 0 else p
def piece (s : Slow) (c : Nat × Nat) (p : Nat) : Slow := let (_,r) := s.look c; s.put c (p,r)
def free (s : Slow) (c : Nat × Nat) : Bool := let (p,_,k,_) := s.look c; s.spots.contains c && p == 0 && k == 0
def loose (s : Slow) (c : Nat × Nat) : Bool := let (p,_,_,q) := s.look c; p != 0 && q == 0
/-- A cell is matched if one of the triples through it has one color. -/
def matched (s : Slow) : List (Nat × Nat) :=
  let triples := s.spots.flatMap fun (x,y) => [[(x,y),(x+1,y),(x+2,y)],[(x,y),(x,y+1),(x,y+2)]]
  let good := triples.filter fun t => t.all fun c => s.color c != 0 && s.color c == s.color (t.headD (0,0))
  s.spots.filter fun c => good.any (·.contains c)
/-- The next open cell below. -/
def below (s : Slow) (c : Nat × Nat) : Option (Nat × Nat) := ((List.range s.h).map fun k => (c.1,c.2+k+1)).find? s.spots.contains
def above (s : Slow) (c : Nat × Nat) : Bool := ((List.range c.2).map fun k => (c.1,k)).any s.spots.contains
def swap (s : Slow) (a b : Nat × Nat) : Slow := let p := (s.look a).1; let q := (s.look b).1; (s.piece a q).piece b p

/-- One tile falls by one cell. -/
def drop? (s : Slow) : Option Slow := s.spots.findSome? fun c => if s.loose c then (s.below c).bind fun d => if s.free d then some (s.swap c d) else none else none
partial def sink (s : Slow) : Slow := match s.drop? with | some t => t.sink | none => s
/-- New tiles come one by one into the top cell of the first column that has room. -/
partial def pour (s : Slow) (colors : Nat) : Slow :=
  match (s.spots.filter fun c => s.free c && !s.above c).mergeSort fun a b => a.1 ≤ b.1 with
  | [] => s
  | c :: _ => let (n,d) := s.dice.roll colors; pour ({s with dice := d}.piece c (n+1)).sink colors
partial def fall (s : Slow) (colors : Nat) (refill slides : Bool) : Slow :=
  let s := if refill then s.sink.pour colors else s.sink
  let slide := if !slides then none else (s.spots.filter s.free).reverse.findSome? fun (x,y) => ([(x-1,y-1),(x+1,y-1)].find? s.loose).map (·,(x,y))
  match slide with
  | some (a,b) => (s.swap a b).fall colors refill slides
  | none =>
    let out := s.spots.filter fun c => (s.below c).isNone && s.loose c && (s.look c).1 == dropPiece
    if out.isEmpty then s else ({out.foldl (fun (s : Slow) c => s.piece c 0) s with gone := s.gone+out.length}).fall colors refill slides

/-- Cells that one power hits: a row, a column, nine cells or all tiles of the most frequent color. -/
def target (s : Slow) (c : Nat × Nat) (p : Nat) : List (Nat × Nat) := s.spots.filter fun d => match p with
  | 1 => c.2 == d.2 | 2 => c.1 == d.1 | 3 => c.1 ≤ d.1+1 && d.1 ≤ c.1+1 && c.2 ≤ d.2+1 && d.2 ≤ c.2+1
  | 4 =>
    let count (k : Nat) : Nat := s.spots.countP (s.color · == k)
    let best := ((List.range 14).map (· + 1)).foldl (fun b k => if count b < count k then k else b) 1
    s.color d == best
  | _ => false
partial def hits (s : Slow) (l : List (Nat × Nat)) : List (Nat × Nat) :=
  let more := (s.spots.filter fun c => !l.contains c && l.any fun d => (s.look d).2.2.2 == 0 && (s.target d ((s.look d).1/16)).contains c)
  if more.isEmpty then l else s.hits (l ++ more)
def strikeAt (s : Slow) (m near : List (Nat × Nat)) : Slow :=
  let hit := s.hits m
  let shots := (hit.filter fun c => (s.look c).2.2.2 == 0).map fun c => (s.look c).1/16
  let broken := hit.filter fun c => let (p,_,k,q) := s.look c; k == 0 && q == 0 && p != 0 && p != dropPiece
  let s := {s with fired := s.fired ++ shots.filter (0 < ·),cleared := s.cleared+broken.length}
  let m := near
  let near := s.spots.filter fun (x,y) => 0 < (s.look (x,y)).2.2.1 && !hit.contains (x,y) && [(x+1,y),(x,y+1),(x-1,y),(x,y-1)].any m.contains
  (hit ++ near).foldl (fun s c => match s.look c with
    | (p,u,k+1,q) => s.put c (p,u,k,q)
    | (p,u,0,q+1) => s.put c (p,u,0,q)
    | (p,u,0,0) => s.put c (if p == dropPiece then p else 0,u-1,0,0)) s
def strike (s : Slow) : Slow := s.strikeAt s.matched s.matched
/-- Swap a prism with a plain tile. The prism fires, and its two cells and all tiles of the color are hit. -/
def prism (s : Slow) (a b : Nat × Nat) : Slow :=
  let c := max (s.color a) (s.color b)
  let t := (s.piece a 0).piece b 0
  let u := t.strikeAt (a :: b :: t.spots.filter fun d => t.color d == c) []
  {u with fired := 4 :: u.fired,cleared := u.cleared+2}
def settle (s : Slow) (colors : Nat) (refill slides : Bool) : Nat → Slow
  | 0 => s
  | n+1 => if s.matched.isEmpty then s else (s.strike.fall colors refill slides).settle colors refill slides n
end Slow

/-- The engine and the second version agree on a board. -/
def same (e : Engine) (b : Board) (s : Slow) : Bool :=
  b.dice == s.dice && b.count .drop == s.gone && b.count .tile == s.cleared && [1,2,3,4].all (fun p => b.count (.fired p) == s.fired.count p) && s.spots.all fun (x,y) =>
    let i := y*e.grid.row+x
    (b.piece.getD i 0,b.under.getD i 0,b.crate.getD i 0,b.clamp.getD i 0) == s.look (x,y)
def slow (e : Engine) (b : Board) : Slow :=
  let l := e.level
  let all := (List.range l.height).flatMap fun y => (List.range l.width).map fun x => (x+1,y+1)
  {w := l.width,h := l.height,closed := all.filter fun (x,y) => l.holes.any (·.has (x-1) (y-1)),dice := b.dice,
    cell := all.map fun (x,y) => let i := y*(l.width+2)+x; ((x,y),(b.piece.getD i 0,b.under.getD i 0,b.crate.getD i 0,b.clamp.getD i 0))}

/-- A random board with holes, blockers, powers, drop pieces and empty cells. Nothing is settled. -/
def wild (seed : Nat) (refill slides : Bool) : Engine × Board := Id.run do
  let mut d := Dice.ofSeed seed
  let next (d : Dice) (n : Nat) : Nat × Dice := d.roll n
  let (w,d1) := next d 4
  let (h,d2) := next d1 4
  let (colors,d3) := next d2 2
  d := d3
  let mut holes := []
  for y in [0:h+3] do for x in [0:w+3] do
    let (r,d') := next d 9
    d := d'
    if r == 0 then holes := (⟨x,y,1,1⟩ : Zone) :: holes
  let level : Level := {name := "wild",width := w+3,height := h+3,colors := colors+2,holes,goals := [],moves := 1}
  let e := level.engine {births := [],refill,slides}
  let zero := Array.replicate e.grid.size 0
  let mut b : Board := {piece := zero,under := zero,crate := zero,clamp := zero,got := Array.replicate 23 0,dice := .ofSeed (seed+7)}
  for i in e.grid.cells do
    let (r,d1) := next d 20
    let (c,d2) := next d1 level.colors
    let (u,d3) := next d2 5
    d := d3
    if u < 2 then b := {b with under := b.under.setIfInBounds i (u+1)}
    if r < 3 then b := {b with crate := b.crate.setIfInBounds i (1+r%2)}
    else if r < 5 then b := {b with clamp := b.clamp.setIfInBounds i (1+r%2),piece := b.piece.setIfInBounds i (c+1)}
    else if r == 6 then b := {b with piece := b.piece.setIfInBounds i dropPiece}
    else if r < 11 then b := {b with piece := b.piece.setIfInBounds i (tile (if r == 10 then 0 else c+1) (r-6))}
    else if r != 11 then b := {b with piece := b.piece.setIfInBounds i (c+1)}
  return (e,b)

/-- Compare one step: matches, hits, damage and fall. Then compare the whole cascade. -/
def agrees (seed : Nat) (refill slides : Bool) : Bool :=
  let (e,b) := wild seed refill slides
  let s := slow e b
  let cells := (e.found b).flatMap (·.cells)
  let once := e.burst b [] (e.found b) []
  let whole := e.settle [] b 12
  let other := s.settle e.level.colors refill slides 12
  s.spots.all (fun (x,y) => cells.contains (y*e.grid.row+x) == s.matched.contains (x,y)) && same e once s.strike &&
    same e (e.fall once).1 (s.strike.fall e.level.colors refill slides) && same e whole.board other && whole.calm == other.matched.isEmpty

/-- Every legal swap of a prism with a plain tile gives the same result in both versions. The number counts these swaps, or it is none after a difference. -/
def prisms (seed : Nat) : Option Nat :=
  let (e,b) := wild seed true true
  let at_ (i : Nat) : Nat := b.piece.getD i 0
  let swaps := e.grid.cells.toList.flatMap fun i => ([i+1,i+e.grid.row].filter fun j => e.legal b (.swap i j) && ((at_ i == tile 0 4 && at_ j < 15) || (at_ j == tile 0 4 && at_ i < 15))).map (i,·)
  let cell (i : Nat) : Nat × Nat := (i%e.grid.row,i/e.grid.row)
  if swaps.all fun (i,j) => (e.play? b (.swap i j)).any fun r => r.board.count (.fired 4) != 0 &&
    same e r.board ((((slow e b).prism (cell i) (cell j)).fall e.level.colors true true).settle e.level.colors true true 60) then some swaps.length else none
#guard let l := sweep 30 fun k => prisms (9000+k); l.all (·.isSome) && 10 ≤ (l.map (·.getD 0)).sum

#guard (sweep 40 fun k => agrees (5000+k) true true).all id
#guard (sweep 20 fun k => agrees (6000+k) false true).all id
#guard (sweep 20 fun k => agrees (7000+k) true false).all id
-- The comparison sees a wrong rule. Here the engine slides and the second version does not.
#guard 5 ≤ (sweep 50 fun k => let (e,b) := wild (8000+k) true true; !same e (e.fall b).1 ((slow e b).fall e.level.colors true false)).countP id
-- The random boards contain matches, and some of them fire powers.
#guard 35 ≤ (sweep 100 fun k => let (e,b) := wild (5000+k) true true; !(e.found b).isEmpty).countP id
#guard 25 ≤ (sweep 100 fun k => let (e,b) := wild (5000+k) true true; let c := (e.settle [] b 12).board; [1,2,3,4].any fun p => 0 < c.count (.fired p)).countP id

/-! ## Small boards -/

/-- Put rows of tiles on an open board. -/
def board (e : Engine) (rows : List (List Nat)) : Board :=
  let b := e.fill (.ofSeed 1)
  {b with piece := (rows.zipIdx.flatMap fun (r,y) => r.zipIdx.map fun (p,x) => ((y+1)*e.grid.row+x+1,p)).foldl (fun ps (i,p) => ps.setIfInBounds i p) b.piece}
def rowsOf (e : Engine) (b : Board) : List (List Nat) := (List.range e.level.height).map fun y => (List.range e.level.width).map fun x => b.piece.getD ((y+1)*e.grid.row+x+1) 0
def small : Level := {name := "small",width := 5,height := 4,colors := 5,goals := [⟨.color 1,3⟩],moves := 3}
def e : Engine := small.engine
def at_ (x y : Nat) : Nat := y*7+x
/-- The start of most cases. No line is ready. -/
def base : List (List Nat) := [[2,3,2,4,5],[3,1,4,5,2],[1,2,1,3,4],[4,5,3,1,2]]

-- A swap needs a match, from both sides. Neighbors only.
#guard e.legal (board e base) (.swap (at_ 2 2) (at_ 2 3))
#guard e.legal (board e base) (.swap (at_ 2 3) (at_ 2 2))
#guard !e.legal (board e base) (.swap (at_ 1 1) (at_ 2 1))
#guard !e.legal (board e base) (.swap (at_ 1 3) (at_ 3 3))
#guard !e.legal (board e base) (.swap (at_ 5 1) (at_ 1 2))
#guard !e.legal (board e base) (.tap (at_ 1 1))
#guard (e.play? (board e base) (.swap (at_ 1 1) (at_ 2 1))).isNone
-- A clamp stops the swap.
#guard !e.legal {board e base with clamp := (board e base).clamp.setIfInBounds (at_ 2 2) 1} (.swap (at_ 2 2) (at_ 2 3))
-- The first step clears the line and counts it.
#guard let c := e.first (board e base) (.swap (at_ 2 2) (at_ 2 3)); rowsOf e c == [[2,3,2,4,5],[3,2,4,5,2],[0,0,0,3,4],[4,5,3,1,2]] && c.count (.color 1) == 3 && c.count .tile == 3 && c.missing small.goals == 0
#guard (e.play? (board e base) (.swap (at_ 2 2) (at_ 2 3))).any fun r => r.calm && (e.found r.board).isEmpty && !(rowsOf e r.board).flatten.contains 0

/-! Powers -/
def four : Board := board e [[2,3,2,4,5],[3,4,1,5,2],[1,1,2,1,4],[4,5,3,3,2]]
def five : Board := board e [[2,3,2,4,5],[3,4,1,5,2],[1,1,2,1,1],[4,5,3,3,2]]
def corner : Board := board e [[2,1,2,4,5],[3,1,4,5,2],[1,3,1,3,4],[4,1,3,5,2]]
def tall : Board := board e [[2,1,2,4,5],[3,1,4,5,2],[1,3,2,3,4],[4,1,3,5,2]]
#guard (e.first four (.swap (at_ 3 2) (at_ 3 3))).piece.getD (at_ 3 3) 0 == tile 1 1
#guard (e.first five (.swap (at_ 3 2) (at_ 3 3))).piece.getD (at_ 3 3) 0 == tile 0 4
#guard (e.first tall (.swap (at_ 1 3) (at_ 2 3))).piece.getD (at_ 2 3) 0 == tile 1 2
#guard let b := board e [[2,1,2,4,5],[3,1,4,5,2],[4,3,1,1,4],[4,1,3,5,2]]; (e.first b (.swap (at_ 2 3) (at_ 2 4))).piece.getD (at_ 2 3) 0 == tile 1 3
#guard rowsOf e (e.first corner (.swap (at_ 2 3) (at_ 2 4))) == [[2,0,2,4,5],[3,0,4,5,2],[0,tile 1 3,0,3,4],[4,3,3,5,2]]
-- A row power fires along its row, and a held power does not fire.
def rod (held : Nat) : Board := let b := board e [[2,3,2,4,5],[3,1,4,5,2],[1,2,tile 1 1,3,4],[4,5,3,1,2]]; {b with clamp := b.clamp.setIfInBounds (at_ 3 3) held}
#guard (rowsOf e (e.first (rod 0) (.swap (at_ 2 2) (at_ 2 3)))).getD 2 [] == [0,0,0,0,0]
#guard (rowsOf e (e.first (rod 1) (.swap (at_ 2 2) (at_ 2 3)))).getD 2 [] == [0,0,tile 1 1,3,4]
#guard (e.first (rod 0) (.swap (at_ 2 2) (at_ 2 3))).count (.fired 1) == 1
-- A gray power needs no match. It takes the color of its partner.
def prism : Board := board e [[2,3,2,4,5],[3,1,4,5,2],[1,2,tile 0 4,3,4],[4,5,3,1,2]]
#guard e.legal prism (.swap (at_ 2 3) (at_ 3 3))
#guard let c := e.first prism (.swap (at_ 2 3) (at_ 3 3)); c.count (.color 2) == 5 && c.count .tile == 6 && c.count (.fired 4) == 1 && c.count .pair == 0
-- The account of prisms: all that appear on the boards of a game fire once or are left. The numbers come from the boards and the swaps, and not from `count`.
def account (l : Level) (seed : Nat) : List Nat := Id.run do
  let e := l.engine
  let some start := e.start? (.ofSeed seed) | return []
  let prisms (b : Board) : Nat := b.piece.toList.count (tile 0 4)
  let mut b := start
  let mut dice := Dice.ofSeed seed
  let mut born := 0
  let mut swapped := 0
  let mut hit := 0
  for _ in [0:25] do
    let (a,d) := (Player.mk "careful" 100 0).pick e b dice
    dice := d
    let some (.swap i j) := a | break
    let own := [b.piece.getD i 0,b.piece.getD j 0].count (tile 0 4)
    let quiet := !e.special (b.piece.getD i 0) (b.piece.getD j 0)
    let ps := b.piece.swapIfInBounds i j
    let fives (ms : List Match) : Nat := ms.countP fun m => 5 ≤ m.cells.length
    let made := if quiet then fives (e.found {b with piece := ps}) else 0
    let mut c := e.first b (.swap i j)
    born := born+made
    swapped := swapped+own
    hit := hit+(prisms b+made-own-prisms c)
    for _ in [0:60] do
      let x := (e.fall c).1
      let ms := e.found x
      c := e.burst x [] ms []
      born := born+fives ms
      hit := hit+(prisms x+fives ms-prisms c)
      if ms.isEmpty then break
    b := c
    if (e.acts b).isEmpty then break
  return [born,swapped,hit,prisms b,b.count (.fired 4)]
def accounts : List (List Nat) := sweep 30 (fun k => account {small with width := 7,height := 8,colors := 4,goals := [⟨.color 1,900⟩],clamps := if k%2 == 0 then [(⟨1,4,5,1⟩,1)] else []} (300+k))
#guard accounts.all fun x => x.getD 0 0 == x.getD 1 0+x.getD 2 0+x.getD 3 0 && x.getD 4 0 == x.getD 1 0+x.getD 2 0
-- Most prisms fire in a swap and few by a hit. An engine that counts hits only misses most of them.
#guard let sum (k : Nat) : Nat := (accounts.map fun x => x.getD k 0).sum; 30 ≤ sum 0 && 2*sum 2 < sum 1 && 0 < sum 2
-- A line of five through a held tile still gives its prism, in a free cell.
#guard let b := {five with clamp := five.clamp.setIfInBounds (at_ 3 3) 1}; !e.legal b (.swap (at_ 3 2) (at_ 3 3)) &&
  let b := {board e [[2,3,2,4,5],[3,4,2,5,2],[1,1,1,1,1],[4,5,3,3,2]] with clamp := five.clamp.setIfInBounds (at_ 3 3) 1}
  let c := (e.burst b [] (e.found b) []); c.piece.getD (at_ 3 3) 0 == 1 && c.piece.getD (at_ 4 3) 0 == tile 0 4
-- Pairs: two rods hit a row and a column, and two prisms hit everything.
def pair (p q : Nat) (r : Engine := e) : Board := r.first (board r [[2,3,2,4,5],[3,1,4,5,2],[1,p,q,3,4],[4,5,3,1,2]]) (.swap (at_ 2 3) (at_ 3 3))
#guard (pair (tile 1 1) (tile 2 1)).count .tile == 8 && (pair (tile 1 1) (tile 2 1)).count .pair == 1
#guard (pair (tile 0 4) (tile 0 4)).count .tile == 20
-- A burst and a prism: each tile of the color becomes a burst.
#guard (pair (tile 3 3) (tile 0 4)).count (.fired 3) == 5
-- Without an entry both powers fire. The row and the nine cells hit one row and six more cells.
#guard (pair (tile 1 1) (tile 2 3) (small.engine {pairs := []})).count .tile == 11

/-! Blockers, holes and drop pieces -/
def blocked : Level := {small with crates := [(⟨1,3,1,1⟩,2)],under := [(⟨0,2,2,1⟩,2)],clamps := [(⟨2,2,1,1⟩,1)]}
def f : Engine := blocked.engine
#guard let c := f.first (board f base) (.swap (at_ 2 2) (at_ 2 3)); c.crate.getD (at_ 2 4) 0 == 1 && c.count .crate == 0 && c.count .under == 2 && c.under.getD (at_ 1 3) 0 == 1 && c.clamp.getD (at_ 3 3) 0 == 0 && c.piece.getD (at_ 3 3) 0 == 1
-- Without the rule for neighbors the crate stays whole.
#guard let g := blocked.engine {beside := false}; (g.first (board g base) (.swap (at_ 2 2) (at_ 2 3))).crate.getD (at_ 2 4) 0 == 2
def shaft : Engine := {small with width := 1,height := 4,holes := [⟨0,2,1,1⟩],drops := [0]}.engine {refill := false}
def three (l : List Nat) : Board := {shaft.fill (.ofSeed 1) with piece := ([0] ++ l.flatMap fun p => [0,0,p]).toArray ++ #[0,0,0,0]}
-- Tiles fall through a closed cell. A drop piece leaves at the bottom.
#guard (shaft.fall {three [0,0,0,0,0] with piece := #[0,0,0, 0,3,0, 0,0,0, 0,0,0, 0,0,0, 0,0,0]}).1.piece.getD 13 0 == 3
#guard let (c,far) := shaft.fall {three [] with piece := #[0,0,0, 0,dropPiece,0, 0,3,0, 0,0,0, 0,0,0, 0,0,0]}; c.piece.getD 13 0 == 3 && c.piece.getD 7 0 == dropPiece && c.count .drop == 0 && far == 2
#guard let (c,_) := shaft.fall {three [] with piece := #[0,0,0, 0,dropPiece,0, 0,0,0, 0,0,0, 0,0,0, 0,0,0]}; c.piece.all (· == 0) && c.count .drop == 1

/-! ## Start, shuffle and the end of a cascade -/
#guard (List.range 40).all fun k => (e.start? (.ofSeed k)).any fun b => (e.found b).isEmpty && !(e.acts b).isEmpty
-- Two tiles in a row can never match. The start reports it and does not run on.
#guard ({small with width := 2,height := 1}.engine.start? (.ofSeed 1)).isNone
#guard (e.shuffle? (board e [[1,2,1,2,1],[2,1,2,1,2],[3,4,3,4,3],[4,3,4,3,4]]) 0).isNone
#guard let b := board e [[1,2,3,4,5],[3,4,5,1,2],[5,1,2,3,4],[2,3,4,5,1]]; (e.acts b).isEmpty && (e.shuffle? b).any fun c => (e.acts c).length != 0 && c.piece.toList.isPerm b.piece.toList
-- Few colors make ready lines likely. The shuffle avoids them while it deals, so ten tries are enough here.
#guard let g := {small with width := 8,height := 8,colors := 4}.engine; (List.range 40).all fun k => (g.shuffle? (g.fill (.ofSeed k)) 10).isSome
-- Without new tiles even one color comes to rest, also with less fuel in the rules than the cascade needs.
def dry : Engine := small.engine {control := .tap 2,find := .group 3,births := [(.group 5,3)],refill := false,most := 1}
#guard (sweep 40 fun k => let b := dry.fill (.ofSeed k); (dry.acts b).all fun a => (dry.play? b a).any fun r => r.calm && (dry.found r.board).isEmpty).all id
#guard (sweep 40 fun k => let b := dry.fill (.ofSeed k); (dry.acts b).any fun a => (dry.play? b a).any fun r => 3 ≤ r.steps.length).any id
example (b c : Board) (a : Act) (steps : List Step) (calm : Bool) (h : dry.play? b a = some ⟨c,steps,calm⟩) : calm = true := dry.play?_ends rfl h
-- A rule that turns one tile into a power would never end. The power does not appear.
#guard let g := {small with width := 3,height := 1}.engine {control := .tap 1,find := .group 1,births := [(.group 1,1)],refill := false}; let b := {g.fill (.ofSeed 1) with piece := #[0,0,0,0,0, 0,1,2,3,0, 0,0,0,0,0]}
  let r := g.settle [] b b.weight; b.weight == 3 && r.calm && r.board.piece.all (· == 0)
-- One color never comes to rest. The cascade stops at its limit and says so.
#guard let g := {small with colors := 1}.engine; !(g.settle [] (g.fill (.ofSeed 1)) 5).calm && (g.settle [] (g.fill (.ofSeed 1)) 5).steps.length == 5
example (e : Engine) (b c : Board) (h : e.shuffle? b = some c) : e.acts c ≠ [] ∧ c.piece.Perm b.piece := ⟨(e.shuffle?_ready h).2.1,(e.shuffle?_ready h).2.2⟩
example (e : Engine) (b : Board) (a : Act) (r : Settled) (h : e.play? b a = some r) (calm : r.calm) : e.found r.board = [] := e.play?_calm h calm

/-! ## Other controls -/
-- Tap a group of at least two tiles. Diagonal neighbors do not count.
def tap : Engine := small.engine {control := .tap 2,find := .none,births := [(.group 4,3)]}
def groups : Board := board tap [[1,1,2,3,4],[1,2,1,3,4],[5,1,2,4,3],[2,3,4,5,5]]
#guard tap.legal groups (.tap (at_ 1 1)) && !tap.legal groups (.tap (at_ 3 2)) && !tap.legal groups (.swap (at_ 1 1) (at_ 2 1))
#guard (tap.acts groups).length == 9
#guard let c := tap.first groups (.tap (at_ 1 1)); c.count .tile == 3 && c.piece.getD (at_ 1 1) 0 == 0
#guard let b := board tap [[1,1,2,3,4],[1,1,1,3,4],[5,1,2,4,3],[2,3,4,5,5]]; (tap.first b (.tap (at_ 2 2))).piece.getD (at_ 2 2) 0 == tile 1 3
#guard let b := board tap [[1,1,2,3,4],[1,tile 1 3,1,3,4],[5,1,2,4,3],[2,3,4,5,5]]; (tap.first b (.tap (at_ 2 2))).count .tile == 9
-- Draw through neighbors, also diagonal ones if the rule permits it. A line cannot cross a cell twice.
def draw (diagonal : Bool) : Engine := small.engine {control := .draw 3 diagonal,find := .none,births := []}
#guard (draw true).legal groups (.draw [at_ 1 1,at_ 1 2,at_ 2 3]) && !(draw false).legal groups (.draw [at_ 1 1,at_ 1 2,at_ 2 3])
#guard !(draw true).legal groups (.draw [at_ 1 1,at_ 2 1,at_ 1 1]) && !(draw true).legal groups (.draw [at_ 1 1,at_ 2 1]) && !(draw true).legal groups (.draw [at_ 1 1,at_ 2 1,at_ 3 1])
#guard ((draw true).acts groups).contains (.draw [at_ 1 1,at_ 1 2,at_ 2 3])
#guard ((draw true).play? groups (.draw [at_ 1 1,at_ 1 2,at_ 2 3])).any fun r => r.board.count (.color 1) == 3
-- Drop two tiles. Groups of four disappear, and nothing comes from above.
def well : Engine := {small with width := 6,height := 8,bare := 8}.engine {control := .drop 2,find := .group 4,refill := false,slides := false,births := [],shuffles := false}
def cellOf (x y : Nat) : Nat := y*8+x
def stack : Board := {well.fill (.ofSeed 1) with hand := [1,2],piece := ([(1,8,1),(1,7,1),(2,8,1),(3,8,2)].foldl (fun ps (x,y,p) => ps.setIfInBounds (cellOf x y) p) (well.fill (.ofSeed 1)).piece)}
#guard well.landing stack 0 == some (cellOf 1 6) && well.landing stack 5 == some (cellOf 6 8)
#guard well.legal stack (.drop [(1,1),(2,2)]) && !well.legal stack (.drop [(1,1),(1,1)]) && !well.legal stack (.drop [(1,1),(3,2)]) && !well.legal stack (.drop [(1,1)])
#guard (well.play? stack (.drop [(1,1),(2,2)])).any fun r => r.board.count (.color 1) == 4 && r.board.piece.getD (cellOf 3 7) 0 == 2 && r.board.hand.length == 2
-- The second tile of a tower lies on the first one.
#guard let c := well.first stack (.drop [(5,1),(5,2)]); c.piece.getD (cellOf 6 8) 0 == 1 && c.piece.getD (cellOf 6 7) 0 == 2
-- A column with one free cell takes one tile and not two.
#guard let b := {stack with piece := (List.range 7).foldl (fun ps y => ps.setIfInBounds (cellOf 1 (y+2)) (1+y%2)) stack.piece}; !well.legal b (.drop [(0,1),(0,2)]) && well.legal b (.drop [(0,1),(1,2)])

/-! ## Levels and players -/
def broken : Level := {name := "broken",width := 4,height := 4,colors := 3,holes := [⟨0,0,1,1⟩,⟨0,0,2,1⟩],crates := [(⟨0,0,1,1⟩,0)],clamps := [(⟨3,3,2,1⟩,1)],drops := [9],goals := [⟨.color 4,2⟩,⟨.fired 9,1⟩],moves := 0}
#guard small.engine.issues == [] && blocked.engine.issues == []
#guard broken.engine.issues == ["no move","hole: two zones overlap","clamp: a zone is empty or leaves the board","a zone has no layer","a zone lies on a closed cell","a drop piece has no free cell","goal: no color 4","goal: no power 9"]
#guard (small.engine {births := [(.cross,7)],pairs := [((1,1),.turn [])],most := 0}).issues == ["births: unknown power","pairs: unknown power","a cascade has no step"]
#guard ({small with width := 0,colors := 15,goals := []}.engine.issues) == ["the board has no cell","the number of colors is not between 1 and 14","no goal"]
#guard blocked.parts == [.under,.thickUnder,.crate,.thickCrate,.clamp]
-- A hole in the top row is no gap: no tile falls through it.
#guard {small with holes := [⟨0,0,1,2⟩]}.parts == [] && {small with holes := [⟨0,1,1,1⟩],drops := [2]}.parts == [.drop,.gap]
#guard small.engine.unreached == [] && blocked.engine.unreached == []
-- A room of two by two cells behind a wall can hold no line. The third color does not exist.
def room : Level := {small with height := 5,holes := [⟨2,0,1,5⟩],width := 5,under := [(⟨3,0,2,2⟩,1)],goals := [⟨.under,4⟩]}
#guard room.engine.unreached == []
#guard ({room with height := 2,holes := [⟨2,0,1,2⟩]}.engine.unreached) == [(⟨.under,4⟩,0)]
#guard ({small with goals := [⟨.color 6,1⟩,⟨.drop,1⟩]}.engine.unreached).map (fun (x : Goal × Nat) => x.2) == [0,0]

def careful : Player := ⟨"careful",100,0⟩
def loosely : Player := ⟨"any act",0,0⟩
def game (k : Nat) : Game := e.play careful.pick k 10
-- `left` starts with the whole goal, never grows and ends at zero for a win.
#guard (List.range 20).all fun k => let g := game k; g.left.getD 0 0 == 3 && (List.range (g.left.size-1)).all (fun i => g.left.getD (i+1) 0 ≤ g.left.getD i 0) && g.steps.size+1 == g.left.size && g.need? == (if g.left.back? == some 0 then some (g.left.size-1) else none)
def longer : Engine := {small with width := 6,height := 6,goals := [⟨.color 1,15⟩],moves := 8}.engine
#guard rateIn 8 ((longer.games loosely 60 100).map (·.left))+1/5 < rateIn 8 ((longer.games careful 60 100).map (·.left))
#guard 0 < cascadeShare (longer.games careful 10 100) && cascadeShare [] == 0
-- A dead start is a dead game, and not a win.
#guard let g := {small with width := 2,height := 1}.engine.play careful.pick 1; g.dead && !g.wins 40
#guard (longer.walk 3 5).length == 6
-- A drop game fills up and ends.
#guard let g := {small with width := 4,height := 5,bare := 5,colors := 5,goals := [⟨.color 1,90⟩]}.engine well.rules |>.play loosely.pick 1 60; g.dead && g.left.size < 40
#guard (longer.winFrom? 5 4).any fun l => l.length ≤ 8 && (l.foldlM (fun b a => (longer.play? b a).map (·.board)) ((longer.start? (.ofSeed 5)).getD default)).any fun b => b.missing longer.level.goals == 0
#guard ({longer.level with moves := 1}.engine.winFrom? 5 4).isNone
#guard let b := (longer.start? (.ofSeed 5)).getD default; let c := longer.place [1,4] 5 b; longer.powerValue b == 0 && longer.powerValue c == 42 && c.piece.count (tile 0 4) == 1
#guard longer.powerReach 1 none 5 0 == 6 && longer.powerReach 2 none 5 0 == 6 && longer.powerReach 3 none 5 0 == 9 && longer.powerReach 1 (some 1) 5 0 == 11
#guard longer.weakPairs 5 0 == []
-- Without a board no pair shows that it is strong.
#guard longer.weakPairs 0 0 |>.contains (1,1)
#guard ({longer.level with name := "no pairs"}.engine {pairs := [((3,3),.hit [.row])]}).weakPairs 5 0 |>.contains (3,3)
end GamelibTest.TileMatchCases
