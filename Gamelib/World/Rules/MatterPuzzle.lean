import Gamelib.Verification.Balance.Lab
import Gamelib.World.Rules.MatterCells
import Std.Data.HashMap

/-! A fast search through puzzles of cells: sand, water, ice, stones and fire. The world rests after each move, so a level is a short list of moves. This file has no rule.
It uses the same steps as the
rule `cells` and runs them without bodies. For puzzles with bodies, doors and people use `World.Check.Search`, which plays all rules.

`Riddle` takes any state, so the caller can put counts of tools beside the cells.
* `explore` visits each different state up to a number of moves. If it ends without a cut, no shorter solution exists, and `dead` counts the states from which no win is left.
* `beam` looks deeper along the best states only. Its empty answer proves nothing.
* `tries` plays like a person who tries, goes back and starts again. So it measures the difficulty.

The search knows to which side a grain falls. A person does not. -/

namespace Gamelib.World.Matter
open Lab (Dice)

/-- A level. `moves` lists the useful moves of a state. `use` carries one out with all that follows, and `none` forbids it. `rank` is larger nearer to the goal. Two states with the same `key` are the
same. -/
structure Riddle (S M : Type) where
  start : S
  moves : S → List M
  use : S → M → Option S
  won : S → Bool
  key : S → UInt64
  rank : S → Int := fun _ => 0

/-- What a search saw. `wins` holds the first winning moves, the shortest first. `states` counts the states and `layers` those of each number of moves. `cut` tells that the search left something out.
`dead` counts the states without a way to a win. -/
structure Explored (M : Type) where
  wins : List (List M) := []
  states : Nat := 0
  layers : List Nat := []
  cut : Bool := false
  dead : Nat := 0
  deriving Repr, Inhabited

/-- No win exists within the depth of the search. -/
def Explored.none (f : Explored M) : Bool := f.wins.isEmpty && !f.cut

/-- The habits of somebody who tries. `look` is how many moves it imagines before one. In `slip` of 100 cases it takes any move. After `patience` moves without progress it starts again. -/
structure Trying where
  look : Nat
  slip : Nat
  patience : Nat := 3
  deriving Repr, DecidableEq, Inhabited

namespace Riddle
variable {S M : Type} (p : Riddle S M)

/-- Play a list of moves from the start. -/
def follow (l : List M) : Option S := l.foldlM p.use p.start
def solves (l : List M) : Bool := (p.follow l).any p.won

/-- Visit the states, one number of moves after another, up to `depth`. It stops with a cut at `most` states. `wide` states of each layer go on, the ones with the best rank, and zero means all.
`all` goes on after the first win. -/
@[inline] def explore [Inhabited S] (depth : Nat) (most : Nat := 20000) (wide : Nat := 0) (all : Bool := false) (workers : Nat := 8) : Explored M := Id.run do
  if p.won p.start then return {wins := [[]],states := 1,layers := [1]}
  let mut seen : Std.HashMap UInt64 Nat := .ofList [(p.key p.start,0)]
  -- For each state the moves to it in reverse order, the states before it, and whether a win follows.
  let mut paths : Array (List M) := #[[]]
  let mut before : Array (List Nat) := #[[]]
  let mut alive : Array Bool := #[false]
  let mut layer : Array (Nat × S) := #[(0,p.start)]
  let mut wins := []
  let mut layers := [1]
  let mut cut := false
  for _ in [0:depth] do
    if layer.isEmpty then break
    let now := layer
    let made := (Lab.parallel (List.range now.size) (fun n =>
      let (from_,s) := now.getD n (0,default)
      (p.moves s).filterMap fun m => (p.use s m).map fun t => (from_,m,t,p.key t)) workers).flatten
    let mut next : Array (Nat × S) := #[]
    let mut fresh := 0
    for (from_,m,t,key) in made do
      match seen[key]? with
      | some i => before := before.modify i (from_ :: ·)
      | none =>
        let i := paths.size
        let path := m :: paths.getD from_ []
        seen := seen.insert key i
        paths := paths.push path
        before := before.push [from_]
        fresh := fresh+1
        let won := p.won t
        alive := alive.push won
        if won then wins := path.reverse :: wins else next := next.push (i,t)
    layers := fresh :: layers
    if !all && !wins.isEmpty then break
    if most < paths.size then
      cut := !next.isEmpty
      break
    if wide != 0 && wide < next.size then
      cut := true
      next := (((next.toList.map fun x => (p.rank x.2,x)).mergeSort fun a b => decide (b.1 ≤ a.1)).take wide).toArray.map (·.2)
    layer := next
  let mut queue := (Array.range alive.size).filter fun i => alive.getD i false
  let mut at_ := 0
  while at_ < queue.size do
    for b in before.getD (queue.getD at_ 0) [] do
      if !(alive.getD b true) then
        alive := alive.setIfInBounds b true
        queue := queue.push b
    at_ := at_+1
  return {wins := wins.reverse,states := paths.size,layers := layers.reverse,cut,dead := alive.countP (!·)}

/-- Look for a win along the `wide` best states of each depth. -/
@[inline] def beam [Inhabited S] (wide depth : Nat) (workers : Nat := 8) : Option (List M) := (p.explore depth 1000000 wide false workers).wins.head?

/-- The same level in which a win does not count if `idea` holds at the end. So a solution of it goes around the idea of the level. -/
def shortcuts (idea : S → Bool) : Riddle S M := {p with won := fun s => p.won s && !idea s}
/-- The same level without some moves, for example without one tool. -/
def without (ban : M → Bool) : Riddle S M := {p with moves := fun s => (p.moves s).filter (!ban ·)}

/-- Play until a win and count the moves of all tries, or nothing after `most` moves. -/
def tries (h : Trying) (most seed : Nat) : Option Nat := Id.run do
  let mut s := p.start
  let mut dice := Dice.ofSeed seed
  let mut idle := 0
  let mut best := p.rank s
  for n in [0:most] do
    if p.won s then return some n
    let moves := (p.moves s).toArray
    let (x,d) := dice.roll 100
    dice := d
    let mut next : Option (Int × S) := none
    for _ in [0:if x < h.slip then 1 else max 1 h.look] do
      let (k,d) := dice.roll (max 1 moves.size)
      dice := d
      if let some t := (moves[k]?).bind (p.use s) then
        let r := if p.won t then 1000000000 else p.rank t
        if next.all (·.1 < r) then next := some (r,t)
    match next with
    | some (r,t) =>
      s := t
      idle := if best < r then 0 else idle+1
      best := max best r
    | none => idle := h.patience
    if h.patience ≤ idle && !p.won s then
      s := p.start
      idle := 0
      best := p.rank s
  return if p.won s then some most else none

/-- What is wrong with a level, as far as `explore` reaches. `idea` must hold at the end of each solution. -/
def issues [Inhabited S] (depth : Nat) (idea : S → Bool) (most : Nat := 20000) : List String :=
  let f := p.explore depth most
  let around := (p.shortcuts idea).explore depth most
  (if p.won p.start then ["the level is won before the first move"] else []) ++
  (if f.wins.isEmpty then [if f.cut then s!"no solution among {f.states} states, and the search was cut" else s!"no solution with {depth} moves"] else []) ++
  (match around.wins with | [] => [] | l :: _ => [s!"a solution with {l.length} moves goes around the idea"])

end Riddle

/-- The cells of a level and how often each tool can still be used. -/
structure Board where
  cells : Cells
  tools : Array Nat := #[]
  deriving Inhabited

/-- A move on a board: use tool `tool` at a cell. -/
structure Act where
  tool : Nat
  cell : Nat
  deriving Repr, BEq, Inhabited

/-- A tool changes cells of the materials in `from_` into `into`. It works on the cell, and with `reach` also on all connected cells of the same material. -/
structure Tool where
  name : String
  from_ : List String
  into : String
  heat : Float := 0
  whole : Bool := false
  deriving Repr, Inhabited

/-- A level of a land: each move uses one of `tools` at a cell, as often as `counts` says, and then the land runs until it rests, for at most `most` steps. `goal` and `rank` read the material of each
cell. `near` chooses the cells at which a tool is useful, for example the shown side of a cave. -/
def Land.riddle (l : Land) (tools : Array Tool) (counts : Array Nat) (goal : (Nat → String) → Bool) (rank : (Nat → String) → Int := fun _ => 0) (near : Nat → Bool := fun _ => true)
    (most : Nat := 400) (calm : Nat := 4) : Riddle Board Act :=
  let name (b : Board) (i : Nat) : String := (l.law.stuff (b.cells.cells.getD i 0)).name
  let rest (s : Cells) : Cells := let s := (l.settle s most calm).1; {s with time := 0,born := s.born.map fun _ => 0}
  {start := {cells := rest l.begin_,tools := counts}
   moves := fun b => (List.range tools.size).flatMap fun t => if b.tools.getD t 0 = 0 then [] else
     (List.range l.law.size).filterMap fun i => if near i && ((tools[t]?).any fun x => x.from_.contains (name b i)) then some ⟨t,i⟩ else none
   use := fun b m => do
     let t ← tools[m.tool]?
     let k ← l.law.id? t.into
     guard (0 < b.tools.getD m.tool 0 && t.from_.contains (name b m.cell))
     let cells := if t.whole then l.law.pool b.cells.cells m.cell else #[m.cell]
     return {cells := rest (cells.foldl (fun s i => s.become l i k t.heat) b.cells),tools := b.tools.modify m.tool (· - 1)}
   won := fun b => goal (name b)
   rank := fun b => rank (name b)
   key := fun b => hash (b.cells.cells,b.tools,b.cells.heat.data.map fun x => x.round.toInt64.toInt)}

/-- Run a land twice, once with a look at the cells that are awake and once with a look at all of them. An empty answer shows for these steps that no change was missed, and that the materials
without a reaction keep their amount. -/
def Land.faults (l : Land) (steps : Nat) : List String := Id.run do
  let mut a := l.begin_
  let mut b := a
  let first := a.cells
  for n in [0:steps] do
    a := (l.tick a).1
    b := (l.tick {b with awake := .range l.law.size}).1
    if a.cells != b.cells then return [s!"in step {n+1} the cells that are awake miss a change"]
  return (List.range l.law.stuffs.size).filterMap fun k => if a.cells.count k == first.count k then none else some s!"the amount of {(l.law.stuff k).name} has changed"

end Gamelib.World.Matter
