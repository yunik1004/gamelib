import Gamelib.World.Rules.MatterGoods

/-! Materials in cubic cells: sand falls, water finds its level, oil floats on it, gas rises, walls without a hold come down. This file has no rule. It holds the materials and the moves of one step.

A cell holds one unit of one material. Its number is `x + wide*(y + deep*z)`, with `z` upward, and material 0 is the open air. All movement is an exchange of two cells.
So nothing appears or gets lost: the type `Same` of
the result says this for every step.

Limits: nothing in the cells has a speed. A falling cell goes one cell in a step, and there is no splash. A surface can keep holes that are wider than `reach`. Gas has no pressure.
The edge of the grid is a wall. -/

namespace Gamelib.World.Matter
open Blockout (Vec)

/-- `solid` stays where it is, unless it has a `span`. -/
inductive Phase where
  | solid
  | powder
  | liquid
  | gas
  deriving Repr, DecidableEq, Inhabited

/-- A material.
* `density` is in kilograms per cubic meter. Of two fluids the heavy one sinks.
* `reach` is how many cells a liquid looks around for a way down, or a gas for a way up. `press` is how many cells a connected liquid can send in one step from its highest surface to its lowest open
side.
* `slope` is how many cells lower the side must be for a powder to slide. `span` is how many cells a solid holds itself beside a carried one. Without it the solid is firm.
* `every` slows a thick liquid down: it moves only in each step with this number as a divisor.
* `conducts` is the part of a difference of heat that passes to a neighbor in a step, at most 0.16. `cools` is the part of its heat, above or below zero, that a cell loses.
`glow` is the heat that it gains below `tops`.
* `area` is the kind of area that the world gets where the material is, for example `water` or `fire`. Only fluids have one. `drag` is that of the area.
* `good` is what one cell gives to somebody who digs or scoops it, and what pours it. `firm` is the points of dig work for one cell, zero for never, and `hard` the least `tier` of a tool that leaves
the good. `leaves` is the material that stays.
* `weight` is the harm to a body on which a cell of it falls. `grip` is that of its surface. -/
structure Stuff where
  name : String
  phase : Phase
  density : Float
  reach : Nat := 4
  press : Nat := 16
  slope : Nat := 1
  span : Option Nat := none
  every : Nat := 1
  conducts : Float := 0
  cools : Float := 0
  glow : Float := 0
  tops : Float := 0
  area : String := ""
  drag : Float := 0.3
  good : String := ""
  firm : Float := 10
  hard : Float := 0
  leaves : String := ""
  weight : Float := 0
  grip : Float := 1
  deriving Repr, BEq, Inhabited

/-- One way in which a cell becomes another material. All given conditions must hold: heat from `above` and to `below`, a neighbor `beside`, `after` steps in its state, and open `air` at a side or
not.
The neighbor becomes `leaves`, and `heat` is added. `chance` is the part of the steps in which it happens, and it can happen only in each step with `every` as a divisor.
With `into` equal to `kind` the cell stays as it is, so a fire can leave smoke beside it. -/
structure Reaction where
  kind : String
  into : String
  above : Option Float := none
  below : Option Float := none
  beside : Option String := none
  leaves : Option String := none
  after : Nat := 0
  air : Option Bool := none
  heat : Float := 0
  chance : Float := 1
  every : Nat := 1
  deriving Repr, BEq, Inhabited

/-- A reaction with numbers in place of names. -/
structure Turn where
  into : Nat
  beside : Option Nat
  leaves : Option Nat
  rule : Reaction
  deriving Repr, Inhabited

/-- The size of a grid and its materials, ready for the steps. Make it with `Law.make`. -/
structure Law where
  wide : Nat
  deep : Nat
  high : Nat
  stuffs : Array Stuff
  turns : Array (List Turn) := #[]
  deriving Repr, Inhabited

def Law.id? (l : Law) (name : String) : Option Nat := l.stuffs.findIdx? (·.name == name)

/-- Replace the names by numbers. A reaction with an unknown name does not count. `Law.issues` finds it. -/
def Law.make (wide deep high : Nat) (stuffs : Array Stuff) (reactions : List Reaction := []) : Law :=
  let l : Law := {wide,deep,high,stuffs}
  {l with turns := stuffs.map fun s => (reactions.filter (·.kind == s.name)).filterMap fun r => do
    let into ← l.id? r.into
    let beside ← match r.beside with | none => some none | some n => (l.id? n).map some
    let leaves ← match r.leaves with | none => some none | some n => (l.id? n).map some
    return {into,beside,leaves,rule := r}}

/-- Mistakes in the data. -/
def Law.issues (l : Law) (reactions : List Reaction) : List String :=
  let names := (l.stuffs.map (·.name)).toList
  (if (l.stuffs[0]?).any (·.phase == .gas) then [] else ["material 0 is the open air and must be a gas"]) ++
  (names.eraseDups.filter (1 < names.count ·)).map (s!"the material {·} is there twice") ++
  (l.stuffs.toList.flatMap fun s => (if s.every = 0 then [s!"{s.name} never moves"] else []) ++ (if 0.16 < s.conducts || 1 < s.cools then [s!"{s.name} passes on more heat than it has"] else []) ++
    (if s.leaves == "" || names.contains s.leaves then [] else [s!"{s.name} leaves the unknown material {s.leaves}"])) ++
  (l.stuffs.toList.flatMap fun s => (if s.density ≤ 0 then [s!"{s.name} weighs nothing"] else []) ++ (if s.area != "" && (s.phase matches .solid | .powder)
      then [s!"{s.name} is no fluid and gets no area"] else [])) ++
  (reactions.flatMap fun r =>
    let bare := r.above.isNone && r.below.isNone && r.beside.isNone && r.after == 0 && r.air.isNone
    (if r.chance ≤ 0 || 1 < r.chance || r.every == 0 then [s!"a reaction of {r.kind} has a chance that is no part"] else []) ++
    (if r.leaves.isSome && r.beside.isNone then [s!"a reaction of {r.kind} changes a neighbor that it does not name"] else []) ++
    (if bare && r.chance == 1 && r.every ≤ 1 && r.into != r.kind then [s!"{r.kind} changes at once without a condition"] else []) ++
    (if r.above.any fun a => r.below.any (· ≤ a) then [s!"a reaction of {r.kind} can never have its heat"] else []) ++
    (if r.into == r.kind && r.leaves.isNone && r.heat == 0 then [s!"a reaction of {r.kind} does nothing"] else [])) ++
  reactions.flatMap fun r => ([r.kind,r.into] ++ r.beside.toList ++ r.leaves.toList).filterMap fun n => if names.contains n then none else some s!"a reaction names the unknown material {n}"

namespace Law
variable (l : Law)
@[inline] def size : Nat := l.wide*l.deep*l.high
@[inline] def layer : Nat := l.wide*l.deep
@[inline] def stuff (k : Nat) : Stuff := l.stuffs.getD k default
@[inline] def cell (x y z : Nat) : Nat := x + l.wide*(y + l.deep*z)
@[inline] def spot (i : Nat) : Nat × Nat × Nat := (i%l.wide,i/l.wide%l.deep,i/l.layer)
@[inline] def fluid (k : Nat) : Bool := match (l.stuff k).phase with | .liquid | .gas => true | _ => false

/-- The neighbors on the same level. -/
def sides (i : Nat) : List Nat :=
  let x := i%l.wide
  let y := i/l.wide%l.deep
  (if x+1 < l.wide then [i+1] else []) ++ (if y+1 < l.deep then [i+l.wide] else []) ++ (if 0 < x then [i-1] else []) ++ (if 0 < y then [i-l.wide] else [])
/-- All six neighbors. -/
def around (i : Nat) : List Nat := l.sides i ++ (if i+l.layer < l.size then [i+l.layer] else []) ++ if l.layer ≤ i then [i-l.layer] else []

/-- The connected cells of one material around a cell, at most `most`. -/
def pool (cells : Array Nat) (start : Nat) (most : Nat := 8192) : Array Nat := Id.run do
  let k := cells.getD start 0
  let mut seen := (Array.replicate l.size false).setIfInBounds start true
  let mut out := #[start]
  let mut q := 0
  while h : q < out.size do
    if most ≤ out.size then break
    let c := out[q]
    q := q+1
    for j in l.around c do
      if !seen.getD j true && cells.getD j 0 = k then
        seen := seen.set! j true
        out := out.push j
  return out
end Law

/-- The same cells in another order. So the amount of each material is the same. -/
abbrev Same (a : Array Nat) := {b : Array Nat // b.Perm a}

@[inline] def Same.swap {a : Array Nat} (s : Same a) (i j : Nat) : Same a :=
  if h : i < s.1.size ∧ j < s.1.size then ⟨s.1.swap i j h.1 h.2,(Array.swap_perm h.1 h.2).trans s.2⟩ else s

/-- No step changes the amount of a material. -/
theorem Same.count {a : Array Nat} (s : Same a) (k : Nat) : s.1.count k = a.count k := by simpa using s.2.toList.count_eq k

/-- The cells while they move. `shut` is one where a fixed body stands, and above one for a loose body. Nothing goes into such a cell.
`moves` lists the exchanges, and `wake` the cells to look at in the next step. -/
structure Moving (a : Array Nat) where
  cells : Same a
  shut : Array Nat
  moves : Array (Nat × Nat) := #[]
  wake : Array Nat := #[]

namespace Moving
variable (l : Law) {a : Array Nat}

@[inline] def at_ (m : Moving a) (i : Nat) : Nat := m.cells.1.getD i 0
/-- Whether a material can go into the cell: downward (`down`) or upward. -/
@[inline] def yields (m : Moving a) (s : Stuff) (down : Bool) (i : Nat) : Bool :=
  let k := m.at_ i
  l.fluid k && m.shut.getD i 1 == 0 && (if down then (l.stuff k).density < s.density else s.density < (l.stuff k).density)

/-- Exchange two cells, and wake all that can now move. -/
def go (m : Moving a) (i j : Nat) : Moving a := Id.run do
  let near (out : Array Nat) (i : Nat) : Array Nat := Id.run do
    let (x,y,z) := l.spot i
    let mut out := out
    for z in [z-1:min l.high (z+2)] do
      for y in [y-4:min l.deep (y+5)] do
        for x in [x-4:min l.wide (x+5)] do
          let c := l.cell x y z
          if m.at_ c != 0 then out := out.push c
    return out
  let wake := (near (near m.wake i) j).push j
  {m with cells := m.cells.swap i j,moves := m.moves.push (i,j),wake}

/-- The place to which a cell falls, or to which it rises: straight on, or the nearest way at a side. `turn` gives the side to look at first. -/
def way? (m : Moving a) (i turn : Nat) (down : Bool) : Option Nat := Id.run do
  let s := l.stuff (m.at_ i)
  let next (j : Nat) : Option Nat := if down then (if l.layer ≤ j then some (j-l.layer) else none) else if j+l.layer < l.size then some (j+l.layer) else none
  let some first := next i | return none
  if m.yields l s down first then return some first
  let order (x : List Nat) : List Nat := x.rotateLeft (turn%4)
  if s.phase == .powder then
    if s.slope = 0 then return none
    for j in order (l.sides i) do
      if m.yields l s down j && (List.range s.slope).all fun d => (d+1)*l.layer ≤ j && m.yields l s down (j-(d+1)*l.layer) then return some (j-l.layer)
    return none
  let mut wave := [i]
  let mut seen := [i]
  for _ in [0:s.reach] do
    let mut more := []
    for c in wave do
      for j in order (l.sides c) do
        if !seen.contains j && m.yields l s down j then
          if let some n := next j then if m.yields l s down n then return some n
          seen := j :: seen
          more := j :: more
    if more.isEmpty then return none
    wave := more.reverse
  return none

/-- A solid with a span keeps its place: something carries it, or a carried or firm one is near on the same level. -/
def held (m : Moving a) (i span : Nat) : Bool := Id.run do
  let stands (j : Nat) : Bool := j < l.layer || !l.fluid (m.at_ (j-l.layer)) || m.shut.getD (j-l.layer) 0 != 0
  if stands i then return true
  let mut wave := [i]
  let mut seen := [i]
  for _ in [0:span] do
    let mut more := []
    for c in wave do
      for j in l.sides c do
        if !seen.contains j && (l.stuff (m.at_ j)).phase == .solid then
          if (l.stuff (m.at_ j)).span.isNone || stands j then return true
          seen := j :: seen
          more := j :: more
    wave := more
  return false

/-- Everything falls from the floor upward, and then light gas rises from the top downward. The second result lists the cells that want to fall on a body. -/
def falls (m : Moving a) (awake : Array Nat) (time : Nat) : Moving a × List Nat := Id.run do
  let mut m := m
  let mut hits := []
  let air := (l.stuff 0).density
  for i in awake do
    let k := m.at_ i
    if k = 0 then continue
    let s := l.stuff k
    if s.phase == .gas && s.density ≤ air then continue
    if s.phase == .solid then
      let some span := s.span | continue
      if i < l.layer then continue
      if 1 < m.shut.getD (i-l.layer) 0 && s.weight != 0 && l.fluid (m.at_ (i-l.layer)) then hits := i :: hits
      else if !m.held l i span && m.yields l s true (i-l.layer) then m := m.go l i (i-l.layer)
      continue
    if let some j := m.way? l i (time+i) true then
      if time % max 1 s.every = 0 then m := m.go l i j else m := {m with wake := m.wake.push i}
  for i in awake.reverse do
    let k := m.at_ i
    let s := l.stuff k
    if k = 0 || s.phase != .gas || air < s.density then continue
    if let some j := m.way? l i (time+i) false then
      if time % max 1 s.every = 0 then m := m.go l i j else m := {m with wake := m.wake.push i}
  return (m,hits)

/-- Each connected liquid sends cells from its highest surface to its lowest open side, if the same open space lies over both.
So the levels in connected rooms become equal, apart from one cell, and closed air keeps a liquid out. -/
def levels (m : Moving a) (awake : Array Nat) (time : Nat) : Moving a := Id.run do
  let n := l.size
  let mut m := m
  let mut seen := Array.replicate n false
  for start in awake do
    let k := m.at_ start
    let s := l.stuff k
    if s.phase != .liquid || s.press = 0 || seen.getD start true || time % max 1 s.every != 0 then continue
    let mut pool := #[start]
    seen := seen.set! start true
    let mut tops : Array Nat := #[]
    let mut open_ : Array Nat := #[]
    let mut q := 0
    while h : q < pool.size do
      let c := pool[q]
      q := q+1
      for j in l.around c do
        if m.at_ j = k then
          if !seen.getD j true then
            seen := seen.set! j true
            pool := pool.push j
        else if m.yields l s true j then
          if j = c+l.layer then tops := tops.push c
          if j = c+l.layer || j + l.layer != c then open_ := open_.push j
    let some low := open_.foldl (fun b j => if b.all (j < ·) then some j else b) (none : Option Nat) | continue
    let some top := tops.foldl (fun b j => if b.all (· < j) then some j else b) (none : Option Nat) | continue
    if top/l.layer ≤ low/l.layer then continue
    -- The open space over the highest surface.
    let mut space := Array.replicate n false
    let mut air := #[top+l.layer]
    space := space.set! (top+l.layer) true
    q := 0
    while h : q < air.size do
      let c := air[q]
      q := q+1
      for j in l.around c do
        if !space.getD j true && m.yields l s true j then
          space := space.set! j true
          air := air.push j
    let from_ := (tops.filter fun c => space.getD (c+l.layer) false).qsort (fun a b => b < a)
    let sides := (open_.filter fun c => space.getD c false).qsort (· < ·)
    let mut t := 0
    let mut last := n
    let mut sent := 0
    for e in sides do
      if s.press ≤ sent then break
      let some c := from_[t]? | break
      if e = last then continue
      if c/l.layer ≤ e/l.layer then break
      last := e
      m := m.go l c e
      t := t+1
      sent := sent+1
  return m

end Moving

/-- All moves of one step. `awake` lists the cells to look at. -/
def flow (l : Law) (cells shut awake : Array Nat) (time : Nat) : Moving cells × List Nat :=
  let (m,hits) := Moving.falls l {cells := ⟨cells,Array.Perm.refl _⟩,shut} awake time
  (m.levels l (if m.moves.isEmpty then awake else (awake ++ m.moves.map (·.2))) time,hits)

/-- No step changes the amount of a material, whatever the cells and the bodies are. -/
theorem flow_count (l : Law) (cells shut awake : Array Nat) (time k : Nat) : (flow l cells shut awake time).1.cells.1.count k = cells.count k := Same.count _ k

/-- Join equal cells to boxes: the first cell, the number of cells along each axis, and the kind. Only kinds that `take` accepts count, inside the given part of the grid. -/
def boxes (l : Law) (cells : Array Nat) (take : Nat → Bool) (from_ to : Nat × Nat × Nat) : Array (Nat × (Nat × Nat × Nat) × Nat) := Id.run do
  let (ax,ay,az) := from_
  let (bx,by_,bz) := to
  let (w,d) := (bx-ax,by_-ay)
  let mut done := Array.replicate (w*d*(bz-az)) false
  let mut out := #[]
  let at_ (x y z : Nat) : Nat := cells.getD (l.cell x y z) 0
  let mark (x y z : Nat) : Nat := (x-ax) + w*((y-ay) + d*(z-az))
  for z in [az:bz] do
    for y in [ay:by_] do
      for x in [ax:bx] do
        let k := at_ x y z
        if !take k || done.getD (mark x y z) true then continue
        let seen := done
        let free (x y z : Nat) : Bool := at_ x y z = k && !seen.getD (mark x y z) true
        let mut nx := 1
        while x+nx < bx && free (x+nx) y z do nx := nx+1
        let mut ny := 1
        while y+ny < by_ && (List.range nx).all fun a => free (x+a) (y+ny) z do ny := ny+1
        let mut nz := 1
        while z+nz < bz && (List.range ny).all fun b => (List.range nx).all fun a => free (x+a) (y+b) (z+nz) do nz := nz+1
        for c in [0:nz] do for b in [0:ny] do for a in [0:nx] do done := done.set! (mark (x+a) (y+b) (z+c)) true
        out := out.push (l.cell x y z,(nx,ny,nz),k)
  return out

end Gamelib.World.Matter
