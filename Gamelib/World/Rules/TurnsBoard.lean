import Gamelib.Space.Board
import Gamelib.World.Rules.TurnsText

/-! Cells on any land. A board is a thing with the stat `cell`, the width of a cell in meters, and the stats `columns` and `rows`. Its fact `grid` is `square`, `diagonal` or `hex`. The place of
the thing is the middle of the board. The deck of a ship can be a board, and then the cells go with the ship. The height of each cell comes from the land below it, at most `tall` meters (3) over
and under the thing. Fixed things without a side and without meters are land. The land gives the steps to enter a cell with its stat `cost`: 1 without it, and 0 closes the cell. Walls close the
way between two cells, and so does a difference of height of more than `ledge` meters (1).

The order `move` walks to a cell: its `aim` is the way to the place, or its `what` is the number of the cell. It costs the meter `steps` if the thing has one. Otherwise the stat `steps` is the
limit of each order. The stat `cost:KIND` of a walker is added in an area of that kind, and a walker with the stat `fly` needs 1 step for each cell. Enemies close their cells. Friends let others
pass.

The walker goes with its stat `walk` in meters per second, or one cell in each tick without it. The fact `way` lists the cells that are left. Each cell gives the event `stepped`, and the last one
the event `arrived`, so a ready shot or a trap is a reaction to `stepped`. The stat `halt` above 0 stops the walk at the next cell. A walk never ends on a taken cell. Bodies take the cell that is
nearest to them, also if they came there without this rule. Blows, cover and sight do not need the cells at all.

With the stat `undo` of the board, the order `undo` takes a finished walk back with its steps. Any other event in the world closes this way back, for example a blow, a door or a shot at the walker, so
nobody can scout with it. -/

namespace Gamelib.World.Rules.Turns
open Blockout (Vec Frame)
open Text

/-- What the land says about the cells of a board. The places are in the axes of the board thing, so they stay right when it moves. Dig or build on the board, and the rule looks again. -/
structure Cells where
  id : Id
  board : Board
  wide : Float
  spots : Array (Option Vec)
  cost : Array Nat
  links : Board.Links
  /-- The neighbors without regard to walls and heights, for things that fly. -/
  plain : Board.Links
  deriving Repr, Inhabited

namespace Cells

/-- A thing that moves over the land or stands on it, and is no part of it. -/
private def piece (t : Thing) : Bool := t.side != "" || !t.meters.isEmpty || t.stats.any fun (k,_) => k == "steps" || k == "each:steps"
private def isLand (w : World) (b i : Id) : Bool := i == b || (w.thing? i).any fun t => t.solid && !piece t && (t.mass ≤ 0 && t.on.isNone || t.on.isSome && (root w.things i == b ||
    (w.thing? (root w.things i)).any (·.mass ≤ 0)))
/-- The middle of a cell in the axes of the board, without a height. -/
def flat (b : Board) (wide : Float) (c : Nat) : Vec :=
  let (x,y) := ((b.x c).real,(b.y c).real)
  let shift : Float := if b.shape == .hex then (if b.y c % 2 = 1 then 0.5 else 0) + 0.25 else 0.5
  let high : Float := if b.shape == .hex then 0.8660254037844386 else 1
  ⟨(x + shift - b.width.real/2)*wide,(y + 0.5 - b.height.real/2)*wide*high,0⟩

/-- Look at the land of a board. -/
def look? (w : World) (id : Id) : Option Cells := do
  let t ← w.thing? id
  let wide := t.base "cell"
  guard (0 < wide)
  let n (k : String) : Nat := (t.base k).toUInt64.toNat
  let shape : Board.Shape := match t.fact? "grid" with | some "hex" => .hex | some "diagonal" => .eight | _ => .four
  let board : Board := ⟨n "columns",n "rows",shape⟩
  let tall := t.base "tall" 3
  let ledge := t.base "ledge" 1
  let skip := fun i => !isLand w id i
  let rows := (Array.range board.size).map fun c =>
    match w.ray (t.frame.toWorld (flat board wide c + ⟨0,0,tall⟩)) ⟨0,0,-1⟩ (2*tall) skip with
    | some s => (some (t.frame.toLocal s.at_),(w.stat s.id "cost" 1).toUInt64.toNat)
    | none => (none,0)
  let spots := rows.map (·.1)
  let plain := board.links
  let free (c d : Nat) : Bool := match spots.getD c none,spots.getD d none with
    | some p,some q =>
      let a := t.frame.toWorld p + ⟨0,0,0.5*wide + 0.2⟩
      let way := t.frame.toWorld q + ⟨0,0,0.5*wide + 0.2⟩ - a
      (p.z - q.z).abs ≤ ledge + 1e-6 && (w.ray a way.unit way.length skip).isNone
    | _,_ => false
  return {id,board,wide,spots,cost := rows.map (·.2),plain,links := .ofLists ((List.range board.size).map fun c => (plain.next c).filter (free c))}

variable (b : Cells)

/-- The place of a cell in the world now, on the ground. -/
def place (w : World) (c : Nat) : Option Vec := do some ((← w.thing? b.id).frame.toWorld (← b.spots.getD c none))
/-- The cell that is nearest to a place, if the place is above or near the board. -/
def cell? (w : World) (p : Vec) : Option Nat := do
  let q := ((← w.thing? b.id).frame.toLocal p)
  let high : Float := if b.board.shape == .hex then 0.8660254037844386 else 1
  let y := (q.y/(b.wide*high) + b.board.height.real/2).floor
  let mut best : Option (Nat × Float) := none
  for dy in [-1.0,0,1] do
    let y := y + dy
    if y < 0 || b.board.height.real ≤ y then continue
    let row := y.toUInt64.toNat
    let shift : Float := if b.board.shape == .hex then (if row % 2 = 1 then 0.5 else 0) + 0.25 else 0.5
    let x := (q.x/b.wide + b.board.width.real/2 - shift + 0.5).floor
    if x < 0 || b.board.width.real ≤ x then continue
    let c := b.board.at_ x.toUInt64.toNat row
    let d := (flat b.board b.wide c - q).flat.length
    if best.all (d < ·.2) then best := some (c,d)
  let (c,d) ← best
  guard (d ≤ 0.8*b.wide)
  return c
/-- Who stands on which cell: things in play with a body that are no land. -/
def taken (w : World) : Array (Id × Nat) := w.all.filterMap fun (i,t) =>
  if inPlay t && !isLand w b.id i && (!t.parts.isEmpty || piece t) && t.kind != "card" && t.kind != "scene" && t.kind != "link" then (b.cell? w t.at_).map (i,·) else none

/-- The cells that somebody can reach with its steps. -/
def range (w : World) (i : Id) (budget : Nat) : Board.Range :=
  let start := (((w.thing? i).bind fun t => b.cell? w t.at_)).getD b.board.size
  let shut := (b.taken w).filterMap fun (j,c) => if w.hostile i j || w.hostile j i || (w.thing? j).any (·.side == "") && j != i then some c else none
  let fly := 0 < w.stat i "fly"
  let more := ((w.thing? i).map fun t => t.stats.filter fun (k,_) => k.startsWith "cost:").getD []
  let extra (c : Nat) : Float := if more.isEmpty || fly then 0 else match b.place w c with
    | none => 0
    | some p => w.areas.foldl (init := 0) fun n a => match more.find? fun (k,_) => k == s!"cost:{a.kind}" with
      | some (k,_) => if a.holds w.gravity w.time (p + ⟨0,0,0.1⟩) then n + w.stat i k else n
      | none => n
  let cost := (Array.range b.board.size).map fun c => if shut.contains c || (b.spots.getD c none).isNone then 0 else if fly then 1 else
    let n := b.cost.getD c 0
    let x := n.real + extra c
    if n = 0 || x < 1 then 0 else x.toUInt64.toNat
  Board.range (if fly then b.plain else b.links) (cost.getD · 0) start budget

/-- The steps that somebody has now. -/
def budget (w : World) (i : Id) : Nat := ((w.thing? i).map fun t => match t.meter? "steps" with | some m => m.value.toUInt64.toNat | none => (w.stat i "steps").toUInt64.toNat).getD 0
/-- All orders `move` that are possible now, the nearest cells first, without the order to stay. -/
def orders (w : World) (i : Id) : Array Order :=
  if w.stat i "act" 1 ≤ 0 && w.stat i "asked" ≤ 0 || budget w i = 0 then #[] else
  let r := b.range w i (budget w i)
  let taken := (b.taken w).map (·.2)
  (r.cells.filter fun c => c != r.start && !taken.contains c).map fun c => {who := i,verb := "move",what := toString c}
/-- The cells on which enemies can hit a body in their next turn: each one walks first and then reaches so many meters with a free line. Show them to the player. Enemies that block each other can
hit fewer cells. -/
def threatened (w : World) (i : Id) (reach : Id → Float) : List Nat :=
  let others := (b.taken w).filterMap fun (j,c) => if j == i then none else some c
  let eye (c : Nat) : Vec := ((b.place w c).getD {}) + ⟨0,0,1⟩
  let foes := (b.taken w).filter fun (j,_) => w.hostile j i
  b.board.threatened (foes.toList.map fun (j,c) =>
    ⟨(b.range w j (w.stat j "steps").toUInt64.toNat).cells.toList.filter fun d => d == c || !others.contains d,
      fun s t => s != t && let d := eye t - eye s; d.length ≤ reach j + 1e-6 && (w.ray (eye s) d.unit d.length fun k => !isLand w b.id k).isNone⟩)

end Cells

private def scan (w : World) : Array Cells := w.all.filterMap fun (i,t) => if 0 < t.base "cell" then Cells.look? w i else none

/-- Move things from cell to cell. The memory of the rule holds only what the land says. -/
def boards : Rule (Array Cells) := .keep "boards" (fun w => scan (if w.steps == 0 then w.ready else w)) fun w cells => Id.run do
  let news := w.events.any fun e => ["dug","built","broke","opened","closed"].contains e.kind || (e.kind == "born" || e.kind == "gone") &&
      (e.who.bind fun i => w.things[i]?).any fun t => t.mass ≤ 0 && !t.parts.isEmpty
  let cells := if news then scan w else cells
  let mut out : Array Change := #[]
  let mut aims : List (Id × Nat) := []
  -- Anything that shows or decides something closes the way back.
  let closed := w.events.any fun e => !(["stepped","arrived","cannot"].contains e.kind || e.what == "steps")
  if closed then for (t,i) in w.things.zipIdx do if (t.fact? "from").any (· != "") then out := out.push (.learn i "from" "")
  for o in w.orders do
    if o.verb == "undo" && !closed then
      let some t := w.thing? o.who | continue
      if (t.fact? "way").any (· != "") then continue
      let some [c,n] := (t.fact? "from").map ids | continue
      let some b := cells.find? fun b => (b.cell? w t.at_).isSome | continue
      let some p := b.place w c | continue
      if (b.taken w).any fun (j,e) => j != o.who && e == c then continue
      out := out ++ #[.place o.who {t.frame with at_ := p + ⟨0,0,t.at_.z - t.foot.z⟩},.fill o.who "steps" n.real,.learn o.who "from" "",.event {kind := "undone",who := some o.who,what := "move"}]
      if (w.thing? b.id).any (0 < ·.mass) && t.legs ≤ 0 then out := out.push (.fix o.who b.id)
    if o.verb != "move" || w.stat o.who "act" 1 ≤ 0 then continue
    let some t := w.thing? o.who | continue
    let some b := cells.find? fun b => (b.cell? w t.at_).isSome | continue
    if !inPlay t || (t.fact? "way").any (· != "") then continue
    let goal := if o.what != "" then o.what.toNat? else b.cell? w (t.at_ + o.aim)
    let r := b.range w o.who (Cells.budget w o.who)
    let taken := (b.taken w).any fun (j,c) => j != o.who && some c == goal
    match goal.bind fun g => if taken || aims.any (·.2 == g) then none else (r.way? g).map (g,·) with
    | some (g,way) =>
      if way.isEmpty then continue
      aims := (o.who,g) :: aims
      out := out.push (.learn o.who "way" (idText way))
      if (w.thing? b.id).any (0 < ·.base "undo") && !closed then out := out.push (.learn o.who "from" (idText [r.start,(r.steps? g).getD 0]))
      if (t.meter? "steps").isSome then out := out.push (.fill o.who "steps" (-((r.steps? g).getD 0).real))
    | none => out := out.push (.event {kind := "cannot",who := some o.who,what := "move>cell"})
  for (t,i) in w.things.zipIdx do
    if t.gone then continue
    let some way := t.fact? "way" | continue
    if way == "" then continue
    let l := ids way
    let some b := cells.find? fun b => (b.cell? w t.at_).isSome | continue
    let some c := l.head? | continue
    let some p := b.place w c | continue
    if !inPlay t then
      out := out.push (.learn i "way" "")
      continue
    let goal := p + ⟨0,0,t.at_.z - t.foot.z⟩
    let d := goal - t.at_
    let far := d.length
    let walk := w.stat i "walk"
    let most := if walk ≤ 0 then 1e9 else walk*w.tick*w.pace i
    if most ≤ 0 then continue
    let heading := if 0.05 < d.flat.length then #[Change.face i (Angle.degrees (d.y.atan2 d.x))] else #[]
    let rides := (w.thing? b.id).any (0 < ·.mass) && t.legs ≤ 0
    if most < far then out := (out.push (.place i {t.frame with at_ := t.at_ + d.scale (most/far)})) ++ heading
    else
      -- The cell after this one can have been taken on the way.
      let rest := if 0 < w.stat i "halt" && !(b.taken w).any fun (j,e) => j != i && e == c then [] else l.drop 1
      out := (out.push (.place i {t.frame with at_ := goal})) ++ heading ++ #[.learn i "way" (idText rest),.event {kind := "stepped",who := some i,at_ := goal,amount := c.real}]
      if rides then out := out.push (.fix i b.id)
      if rest.isEmpty then out := out.push (.event {kind := "arrived",who := some i,at_ := goal,amount := c.real})
  return (out,cells)

end Gamelib.World.Rules.Turns
