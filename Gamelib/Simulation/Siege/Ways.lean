import Gamelib.Core.Decimal
import Gamelib.Simulation.Siege.Run

/-! Ready rules for `Siege`: fixed ways, walls that change the way, and enemies without a road that hunt towers. -/

namespace Gamelib.Siege

/-- Enemies follow the ways of the map. Towers change nothing. -/
def lanes (f : Field) : Rules Unit :=
  let ways := f.ways.toArray
  {survey := fun _ => (), enter := fun _ k _ => ways[k]?}

/-- Square cells of `size` centimeters. The pad `row*columns+column` is the middle of a cell. Enemies come from `gates` and go to `goal`, which are cells of the grid as pads. Nobody can walk through `rocks` or build on them, on a gate or on the goal.
An enemy with a layer in `over` flies straight over all towers. -/
structure Maze where
  columns : Nat
  rows : Nat
  size : Nat := 100
  gates : List Nat
  goal : Nat
  rocks : List Nat := []
  over : List String := ["air"]
  deriving Repr, DecidableEq, Inhabited

namespace Maze
variable (m : Maze)
def middle (k : Nat) : Cell := (((k%m.columns)*m.size+m.size/2 : Nat),((k/m.columns)*m.size+m.size/2 : Nat))
def pads : Array Cell := (Array.range (m.columns*m.rows)).map m.middle
/-- The cell of a place. A place outside of the grid counts as the nearest cell. -/
def cell (p : Cell) : Nat :=
  let clamp (x : Int) (n : Nat) := min (n-1) (x/(max 1 m.size : Nat)).toNat
  clamp p.2 m.rows*m.columns+clamp p.1 m.columns
/-- The neighbors above, below, left and right. -/
def around (k : Nat) : List Nat :=
  let (x,y) := (k%m.columns,k/m.columns)
  (if 0 < y then [k-m.columns] else []) ++ (if y+1 < m.rows then [k+m.columns] else []) ++ (if 0 < x then [k-1] else []) ++ if x+1 < m.columns then [k+1] else []

/-- The number of steps from each cell to the goal, or none if walls close the cell. -/
def distances (walls : List Nat) : Array (Option Nat) := Id.run do
  let n := m.columns*m.rows
  let shut := (walls ++ m.rocks).foldl (fun a k => a.setIfInBounds k true) (Array.replicate n false)
  let mut out : Array (Option Nat) := (Array.replicate n none).setIfInBounds m.goal (some 0)
  let mut front := if m.goal < n then [m.goal] else []
  for d in [1:n+1] do
    let mut next := []
    for k in front do
      for j in m.around k do
        if out[j]? == some none && shut[j]? == some false then
          out := out.set! j (some d)
          next := j :: next
    if next.isEmpty then break
    front := next.reverse
  return out

/-- The cells from `k` to the goal. Each step goes to the first neighbor with a smaller distance. -/
def path (d : Array (Option Nat)) (k : Nat) : Option (List Nat) := do
  let n ← (d[k]?).join
  let rec go : Nat → Nat → List Nat → List Nat
    | 0,_,out => out.reverse
    | n+1,k,out => match (m.around k).find? fun j => (d[j]?).join == some n with
      | some j => go n j (j :: out)
      | none => out.reverse
  return go n k [k]

/-- Cells on which no tower that blocks can stand. -/
def closed : List Nat := m.goal :: m.gates ++ m.rocks

/-- Enemies take a shortest way around all towers that block. The way has only steps to the four neighbors. A new tower or a sale changes the way at once, and an order that closes a gate or an enemy is refused. -/
def rules : Rules (Array (Option Nat)) where
  live := true
  survey l := let walls := (l.filter (·.2.blocks)).map (·.1); if walls.any m.closed.contains then #[] else m.distances walls
  fits d := m.gates.all fun k => ((d[k]?).join).isSome
  enter d k foe := do
    let k ← m.gates[k]?
    if m.over.contains foe.layer then return .through [m.middle k,m.middle m.goal]
    return .through ((← m.path d k).map m.middle)
  again d foe p := if m.over.contains foe.layer then some (.through [p,m.middle m.goal]) else (m.path d (m.cell p)).map fun l => .through (p :: match l with | [k] => [m.middle k] | _ :: l => l.map m.middle | [] => [])

/-- A map on the grid. `offer`, gold and the rest keep their values from `f`. -/
def field (f : Field) : Field := {f with pads := m.pads, ways := []}
end Maze

/-- Enemies come from any of the `gates`, for example places all around the map. An enemy that strikes walks to the nearest tower with health and then to the core. All others walk straight to the core.
Give the pads of the map, because the rules see only the numbers of the pads. -/
def hunt (gates : Array Cell) (core : Cell) (pads : Array Cell) : Rules (List Cell) :=
  let way (l : List Cell) (foe : Foe) (p : Cell) : Way :=
    let prey := if foe.strike.isNone then none else l.foldl (fun b c => match b with | some d => if c.far p < Cell.far d p then some c else b | none => some c) none
    .through (p :: prey.toList ++ [core])
  {live := true
   survey := fun l => l.filterMap fun (k,t) => if t.stages.any (0 < ·.health) then pads[k]? else none
   enter := fun l k foe => gates[k]?.map (way l foe)
   again := fun l foe p => some (way l foe p)}

/-- `count` places on a circle, for `hunt`. The first one lies on the first axis. -/
def circle (center : Cell) (radius count : Nat) : Array Cell :=
  let cm (x : Float) : Int := x.round.toInt64.toInt
  (Array.range count).map fun k => let a := Angle.radians (360*k.real/count.real); (center.1+cm (radius.real*a.cos),center.2+cm (radius.real*a.sin))

end Gamelib.Siege
