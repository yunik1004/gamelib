import Gamelib.Simulation.TileMatch.Basic
import Gamelib.Verification.Balance.Levels
import Gamelib.Verification.Balance.Plans

/-! Play levels of `TileMatch` with simple players, and check the levels: mistakes in the data, goals that nothing can reach, the parts of a level, the worth of powers and boosters, and a search for a win.

The players are models. They look at the first step of an act, or play a few acts with other dice than the real ones. Compare their rates with real players before you trust them. -/

namespace Gamelib.TileMatch
open Lab

/-! ## Mistakes in a level -/

private def Zone.cells (z : Zone) : List (Nat × Nat) := (List.range z.h).flatMap fun j => (List.range z.w).map fun i => (z.x+i,z.y+j)

/-- Mistakes in the data of a level and its rules. An empty list is no promise that the level is good or that it can be won. -/
def Engine.faults (e : Engine) : List String :=
  let l := e.level
  let say (bad : Bool) (s : String) : List String := if bad then [s] else []
  let zones := [("hole",l.holes),("under",l.under.map (·.1)),("crate",l.crates.map (·.1)),("clamp",l.clamps.map (·.1))]
  let closed (z : Zone) (zs : List Zone) : Bool := z.cells.any fun (x,y) => zs.any (·.has x y)
  let known (p : Nat) : Bool := 0 < p && p ≤ e.rules.powers.length
  say (l.width == 0 || l.height == 0) "the board has no cell" ++
  say (l.colors == 0 || 14 < l.colors) "the number of colors is not between 1 and 14" ++
  say (l.colors < l.weights.length || (!l.weights.isEmpty && l.weights.sum == 0)) "the weights do not fit the colors" ++
  say (l.moves == 0) "no move" ++ say l.goals.isEmpty "no goal" ++
  (zones.flatMap fun (n,zs) => say (zs.any fun z => z.w == 0 || z.h == 0 || l.width < z.x+z.w || l.height < z.y+z.h) s!"{n}: a zone is empty or leaves the board" ++
    say (zs.zipIdx.any fun (z,i) => closed z (zs.take i)) s!"{n}: two zones overlap") ++
  say ((l.under ++ l.crates ++ l.clamps).any (·.2 == 0)) "a zone has no layer" ++
  say (((l.under ++ l.crates ++ l.clamps).map (·.1)).any (closed · l.holes)) "a zone lies on a closed cell" ++
  say ((l.clamps.map (·.1)).any (closed · (l.crates.map (·.1)))) "a clamp lies on a crate" ++
  say (l.drops.eraseDups.length != l.drops.length) "two drop pieces start in one column" ++
  say (l.drops.any fun x => !e.grid.ends.any fun (a,_) => a%e.grid.row == x+1 && !l.crates.any (·.1.has x (a/e.grid.row-1))) "a drop piece has no free cell" ++
  (l.goals.flatMap fun g => match g.what with
    | .color c => say (c == 0 || l.colors < c) s!"goal: no color {c}"
    | .fired p => say (!known p) s!"goal: no power {p}"
    | _ => []) ++
  say (l.goals.any (·.amount == 0)) "a goal asks for nothing" ++ say ((l.goals.map (·.what)).eraseDups.length != l.goals.length) "two goals count the same" ++
  say (e.rules.births.any fun (_,p) => !known p) "births: unknown power" ++
  say (e.rules.pairs.any fun ((a,b),p) => !known a || !known b || match p with | .turn l => l.isEmpty || l.any (!known ·) | .hit _ => false) "pairs: unknown power" ++
  say (e.rules.most == 0) "a cascade has no step"

/-! ## Parts and goals of a level -/

/-- What a player must understand in a level. `thick` parts need more than one hit. A `gap` is a closed cell with an open cell above it, so tiles fall through it. -/
inductive Part where
  | under | thickUnder | crate | thickCrate | clamp | thickClamp | drop | gap
  deriving Repr, DecidableEq, Inhabited

def Level.parts (l : Level) : List Part :=
  let some_ (p : Part) (b : Bool) : List Part := if b then [p] else []
  some_ .under (!l.under.isEmpty) ++ some_ .thickUnder (l.under.any (1 < ·.2)) ++ some_ .crate (!l.crates.isEmpty) ++ some_ .thickCrate (l.crates.any (1 < ·.2)) ++
  some_ .clamp (!l.clamps.isEmpty) ++ some_ .thickClamp (l.clamps.any (1 < ·.2)) ++ some_ .drop (!l.drops.isEmpty) ++
  some_ .gap (l.holes.any fun z => (List.range z.w).any fun i => (List.range z.y).any fun y => !l.holes.any (·.has (z.x+i) y))

/-- The greatest amount of each goal that matches can reach, whatever tiles fall. `none` is no limit. A cell counts if tiles can come to it and it can be part of a match, or if it is a crate next to such a cell.
Powers can reach more cells, so a small amount is a warning and no proof. -/
def Engine.reachable (e : Engine) : List (Goal × Option Nat) := Id.run do
  let g := e.grid
  let b := e.fill (.ofSeed 0)
  let opened (i : Nat) : Bool := g.open_.getD i false
  let mut free := (Array.range g.size).map fun i => opened i && b.crate.getD i 0 == 0
  let mut hit := Array.replicate g.size false
  for _ in [0:g.cells.size+1] do
    let was := (free,hit)
    -- Cells to which tiles can come, from the top to the bottom.
    let mut fed := Array.replicate g.size false
    for i in g.cells do if free.getD i false then
      let up := ((List.range (i/g.row)).map fun k => i-(k+1)*g.row).find? opened
      let gives (j : Nat) : Bool := fed.getD j false && (b.clamp.getD j 0 == 0 || hit.getD j false)
      if !e.rules.refill || g.ends.any (·.1 == i) || up.any gives || (e.rules.slides && (gives (i-g.row-1) || gives (i-g.row+1))) || 0 < b.clamp.getD i 0 then fed := fed.setIfInBounds i true
    -- One color on all these cells shows the widest matches.
    let ps := fed.map fun x => if x then 1 else 0
    let find := match e.rules.control,e.rules.find with | .tap n,_ => .group n | .draw n _,_ => .group n | _,f => f
    for m in g.matches_ find ps do for i in m.cells do hit := hit.setIfInBounds i true
    if e.rules.beside then for i in g.cells do
      if 0 < b.crate.getD i 0 && (g.beside i).any (hit.getD · false) then free := free.setIfInBounds i true
    if was == (free,hit) then break
  let sum (f : Nat → Nat) : Nat := g.cells.foldl (fun n i => n+f i) 0
  return e.level.goals.map fun x => (x,match x.what with
    | .tile => if hit.contains true then none else some 0
    | .color c => if hit.contains true && 0 < c && c ≤ e.level.colors && (e.level.weights.isEmpty || 0 < e.level.weights.getD (c-1) 0) then none else some 0
    | .under => some (sum fun i => if hit.getD i false then b.under.getD i 0 else 0)
    | .crate => some (sum fun i => if 0 < b.crate.getD i 0 && free.getD i false then 1 else 0)
    | .drop => some (e.level.drops.countP fun x => g.cells.all fun i => i%g.row != x+1 || hit.getD i false || (g.ends.any (·.1 == i)))
    | .fired p => if e.rules.births.any (·.2 == p) then none else some 0
    | .pair => if e.rules.births.isEmpty then some 0 else none)

/-- Goals that ask for more than matches can reach, with the greatest amount. -/
def Engine.unreached (e : Engine) : List (Goal × Nat) := e.reachable.filterMap fun (g,n) => n.bind fun n => if n < g.amount then some (g,n) else none

/-! ## Players -/

/-- A rough worth of a power for the players. -/
def Power.value (p : Power) : Nat := match p.area with | .row _ | .column _ => 12 | .block _ => 16 | .color => 30 | .all => 40

namespace Engine
variable (e : Engine)

def powerValue (b : Board) : Nat := e.grid.cells.foldl (fun n i => n+((e.power? (b.piece.getD i 0)).map (·.value)).getD 0) 0

/-- What the first step of an act gives: goal items count most, then new powers, blockers and other tiles. A dropped tile falls and clears first, and it likes neighbors of its color. -/
def worth (b : Board) (a : Act) : Nat := Id.run do
  let c := match a with | .drop _ => (e.settle [] (e.first b a) e.rules.most).board | _ => e.first b a
  let wants (w : What) : Bool := e.level.goals.any fun g => g.what == w && b.count w < g.amount
  let mut n := (c.count .tile-b.count .tile)+4*(b.missing e.level.goals-c.missing e.level.goals)
  let (under,crate,drop) := (wants .under,wants .crate,wants .drop)
  for i in e.grid.cells do
    if under then n := n+6*(b.under.getD i 0-c.under.getD i 0)
    n := n+(if crate then 10 else 6)*(b.crate.getD i 0-c.crate.getD i 0)+6*(b.clamp.getD i 0-c.clamp.getD i 0)
    let (p,q) := (b.piece.getD i 0,c.piece.getD i 0)
    if p != q then
      -- A power that was already there moves with a swap, so only its new cell can count.
      if let some x := e.power? q then if kindOf p == 0 && !(match a with | .swap j k => (i == j || i == k) && (kindOf (b.piece.getD j 0) != 0 || kindOf (b.piece.getD k 0) != 0) | _ => false) then n := n+x.value
      if drop && q == 0 && (List.range (i/e.grid.row)).any fun k => b.piece.getD (i-k*e.grid.row) 0 == dropPiece then n := n+8
  if let .drop _ := a then
    let d := e.first b a
    for i in e.grid.cells do if b.piece.getD i 0 == 0 && d.piece.getD i 0 != 0 then
      n := n+3*((e.grid.beside i).countP fun j => colorOf (d.piece.getD j 0) == colorOf (d.piece.getD i 0))+(if (b.piece.getD (i-e.grid.row) 0) == 0 then i/e.grid.row else 0)
  return n
end Engine

/-- A simple player. In `careful` of 100 moves the player takes an act of the greatest worth, else any legal act. With `ahead` the player tries that many of the best acts to their end. The new tiles in these
trials come from other dice than in the game, so the player does not see the future. -/
structure Player where
  name : String
  careful : Nat
  ahead : Nat := 0
  deriving Repr, DecidableEq, Inhabited

def Player.pick (p : Player) (e : Engine) (b : Board) (dice : Dice) : Option Act × Dice := Id.run do
  let all := e.acts b
  let (care,dice) := dice.chance p.careful
  let (k,dice) := dice.roll all.length
  if !care then return (all[k]?,dice)
  let rows := (all.map fun a => (a,e.worth b a)).mergeSort fun a b => decide (b.2 ≤ a.2)
  if p.ahead == 0 then return ((rows.head?).map (·.1),dice)
  let (seed,dice) := dice.roll (2^50)
  let mut best := none
  let mut top := 0
  for (a,w) in rows.take p.ahead do
    if let some r := e.play? {b with dice := .ofSeed seed} a then
      let v := 1+10*(b.missing e.level.goals-r.board.missing e.level.goals)+e.powerValue r.board+w/4
      if top < v then best := some a; top := v
  return (best,dice)

/-- One game without a limit of moves. -/
structure Game where
  /-- The missing goal items at the start and after each move. `Lab.winsIn` and `Lab.rateIn` read it for any limit. -/
  left : Array Nat
  steps : Array (List Step) := #[]
  shuffles : Nat := 0
  /-- The number of legal acts before each later move. Drawn lines are only those that `Engine.acts` lists. -/
  choices : Array Nat := #[]
  /-- No legal act and no shuffle found one, or the rules forbid shuffles. -/
  dead : Bool := false
  /-- All cascades came to their end. -/
  calm : Bool := true
  board : Board
  deriving Repr, Inhabited

def Game.need? (g : Game) : Option Nat := Lab.need? g.left
def Game.wins (g : Game) (moves : Nat) : Bool := winsIn moves g.left

/-- Play one game to the goal, to a dead board or for `most` moves. `pick` is the player. `change` can put boosters on the start board. A player of `Player.pick` does not look at the limit of moves, so one set
of games gives the rate for each limit. -/
def Engine.play (e : Engine) (pick : Engine → Board → Dice → Option Act × Dice) (seed : Nat) (most : Nat := 45) (change : Engine → Board → Board := fun _ b => b) : Game := Id.run do
  let goals := e.level.goals
  let some b := e.start? (.ofSeed seed) | let b := e.fill (.ofSeed seed); return {left := #[b.missing goals],dead := true,board := b}
  let mut b := change e b
  let mut dice := Dice.ofSeed (seed+2^40)
  let mut g : Game := {left := #[b.missing goals],board := b}
  for _ in [0:most] do
    if b.missing goals == 0 then break
    let (a,d) := pick e b dice
    dice := d
    let some a := a | break
    let some r := e.play? b a | break
    b := r.board
    let n := (e.acts b).length
    g := {g with left := g.left.push (b.missing goals),steps := g.steps.push r.steps,choices := g.choices.push n,calm := g.calm && r.calm}
    if n == 0 && b.missing goals != 0 then
      if let some c := if e.rules.shuffles then e.shuffle? b else none then
        b := c
        g := {g with shuffles := g.shuffles+1}
      else
        g := {g with dead := true}
        break
  return {g with board := b}

/-- Games with the seeds from `first`. -/
def Engine.games (e : Engine) (p : Player) (count first : Nat) (most : Nat := 45) (change : Engine → Board → Board := fun _ b => b) (workers : Nat := 8) : List Game :=
  sweep count (fun k => e.play p.pick (first+k) most change) workers

/-- The share of all cleared tiles that disappear after the first step of a move: the gift of the cascades. -/
def cascadeShare (l : List Game) : Rat :=
  let all := l.flatMap fun g => g.steps.toList
  let sum (l : List (List Step)) : Nat := (l.map fun s => (s.map (·.cleared)).sum).sum
  (sum (all.map (·.drop 1)) : Nat)/(max 1 (sum all) : Nat)

/-- Boards before the moves of a player who takes any legal act, the last one first. Use them to test a claim about each board. -/
def Engine.walk (e : Engine) (seed moves : Nat) : List Board := Id.run do
  let some b := e.start? (.ofSeed seed) | return []
  let mut b := b
  let mut out := [b]
  let mut dice := Dice.ofSeed (seed+2^41)
  for _ in [0:moves] do
    let (a,d) := (Player.mk "any" 0 0).pick e b dice
    dice := d
    let some r := a.bind (e.play? b) | break
    b := if (e.acts r.board).isEmpty then (e.shuffle? r.board).getD r.board else r.board
    out := b :: out
  return out

/-! ## Powers and boosters -/

namespace Engine
variable (e : Engine)

/-- Give powers to single tiles by chance. A gray power replaces the color. -/
def place (powers : List Nat) (seed : Nat) (b : Board) : Board :=
  (powers.foldl (init := (b,Dice.ofSeed (seed+2^42))) fun (b,d) p =>
    let spots := e.grid.cells.filter fun i => b.loose i && kindOf (b.piece.getD i 0) == 0 && colorOf (b.piece.getD i 0) != 0
    let (k,d) := d.roll spots.size
    let i := spots.getD k 0
    let color := if ((e.rules.powers[p-1]?).map (·.gray)).getD false then 0 else colorOf (b.piece.getD i 0)
    (if spots.isEmpty then b else {b with piece := b.piece.setIfInBounds i (tile color p)},d)).1

/-- The mean number of goal items that a power removes when it fires on a tile by chance of the start board. Without a goal use `powerReach`. -/
def powerGain (p runs first : Nat) : Rat :=
  let one (k : Nat) : Nat := match e.start? (.ofSeed (first+k)) with
    | none => 0
    | some b =>
      let c := e.place [p] (first+k) b
      b.missing e.level.goals-(e.burst c (e.grid.cells.toList.filter fun i => kindOf (c.piece.getD i 0) != 0 && kindOf (b.piece.getD i 0) == 0) [] []).missing e.level.goals
  (((List.range runs).map one).sum : Nat)/(max 1 runs : Nat)

/-- The mean number of cells that a power in the middle of the start board hits, or the pair of two powers side by side. -/
def powerReach (p : Nat) (q : Option Nat) (runs first : Nat) : Rat :=
  let i := (e.level.height/2)*e.grid.row+e.level.width/2
  let own (b : Board) (i p : Nat) : Nat := tile (if ((e.rules.powers[p-1]?).map (·.gray)).getD false then 0 else colorOf (b.piece.getD i 0)) p
  let one (k : Nat) : Nat := match e.start? (.ofSeed (first+k)) with
    | none => 0
    | some b =>
      let b := {b with piece := b.piece.setIfInBounds i (own b i p)}
      let (c,l) := match q with | some q => e.combine {b with piece := b.piece.setIfInBounds (i+1) (own b (i+1) q)} i (i+1) | none => (b,[i])
      ((e.spread c l).1.toList.countP id)
  (((List.range runs).map one).sum : Nat)/(max 1 runs : Nat)

/-- Pairs of powers that hit fewer cells than one of the two alone. -/
def weakPairs (runs first : Nat) : List (Nat × Nat) :=
  let ps := (List.range e.rules.powers.length).map (· + 1)
  let alone := ps.map fun p => (p,e.powerReach p none runs first)
  (ps.flatMap fun p => (ps.filter (p ≤ ·)).map (p,·)).filter fun (p,q) => let r := e.powerReach p (some q) runs first; alone.any fun (x,a) => (x == p || x == q) && r < a

/-! ## A search for a win -/

/-- A list of acts that reaches the goals within the limit of moves, from the start board of a seed. The search keeps the `wide` best boards after each move and knows all new tiles. `none` is no proof that the
board cannot be won. The search does not shuffle. -/
def winFrom? (seed wide : Nat) : Option (List Act) := (e.start? (.ofSeed seed)).bind fun b =>
  beam e.acts (fun b a => (e.play? b a).map (·.board)) (fun b => b.missing e.level.goals == 0) (fun b => (e.powerValue b : Int)-60*b.missing e.level.goals) b wide e.level.moves

/-- A found list of acts is legal, reaches the goals and fits the limit of moves. -/
theorem winFrom?_sound {seed wide : Nat} {path : List Act} (h : e.winFrom? seed wide = some path) :
    ∃ b c, e.start? (.ofSeed seed) = some b ∧ follow (fun b a => (e.play? b a).map (·.board)) b path = some c ∧ c.missing e.level.goals = 0 ∧ path.length ≤ e.level.moves := by
  obtain ⟨b,start,found⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨c,way,goal⟩,short⟩ := beam_sound _ _ _ found
  exact ⟨b,c,start,way,by simpa using goal,short⟩
end Engine
end Gamelib.TileMatch
