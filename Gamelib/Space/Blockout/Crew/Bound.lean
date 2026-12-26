import Gamelib.Space.AreaMap.Crew
import Gamelib.Space.Blockout.Crew.Timing

/-! Bound what a crew can do, so an answer "impossible" covers every play and not only the plays of a search.

`Crew.chart` turns a level into a finite `AreaMap.Crew`. The map allows at least each move that the engine allows, and often more. `Crew.bound` searches the
whole map. If the map has no way to the finish, then no play in the scope below has one.

**Proved in Lean.** `bound_impossible`: no sequence of moves on the map reaches the goal. `Bound.fall_sound`: a flight that keeps its limits of speed
and gravity stays below the parabola that the chart uses. `Bound.strip_sound`: nobody crosses a strip that is longer than the way of one pause between two hits.

**Computed with floating-point numbers.** The chart measures the solids in cells and compares the lengths with margins of two to ten centimeters. The step from the engine to
the limits is an argument about its rules and not a Lean proof. `GamelibTest.BlockoutCrewBound` compares random plays with the chart.

**Outside the scope.** The bound covers plays in which nobody is hit. A solid that is heavier than `pushLimit` for the whole crew counts as fixed. So the bound does not cover creeping or
ramming, in which players move such a solid a little many times. It does not cover errors of the contacts that put a player through a wall. A door with plates stays open while a player or a crate is in it, and the chart covers this. It gives `unknown` for solids that carry a player,
for turned solids, portals, launches, water, flight and shapes that are not boxes. -/

namespace Gamelib.Blockout.Crew

namespace Bound

/-- Millionths of a meter in a flight of `n` ticks. The first tick has the speed `w - g`. -/
def fall (w g : Int) : Nat → Int
  | 0 => 0
  | n+1 => fall w g n + (w - g*(n+1))

/-- A flight never gets above the parabola of its first speed. `z` holds the heights and `v` the speeds in each tick. -/
theorem fall_sound {w g : Int} {z v : Nat → Int} (first : v 0 ≤ w) (slow : ∀ n, v (n+1) ≤ v n - g) (rise : ∀ n, z (n+1) ≤ z n + v (n+1)) (n : Nat) :
    z n ≤ z 0 + fall w g n := by
  have speed : ∀ n : Nat, v n ≤ w - g*n := by
    intro n
    induction n with
    | zero => simpa using first
    | succ n ih =>
      have := slow n
      have e : g*((n+1 : Nat) : Int) = g*n + g := by push_cast; grind
      omega
  induction n with
  | zero => simp [fall]
  | succ n ih =>
    have a := rise n
    have b := speed (n+1)
    have e : g*((n+1 : Nat) : Int) = g*((n : Int)+1) := by push_cast; rfl
    simp only [fall]; omega

/-- Somebody begins before a strip from `a` to `b` and moves at most `most` in one tick. In each `pause + 1` ticks there is one at which nobody can be in the strip.
Then nobody gets behind the strip if it is longer than the way of `pause + 1` ticks. -/
theorem strip_sound {a b most : Int} {pause : Nat} {x : Nat → Int} (begin_ : x 0 < a) (step : ∀ n, x (n+1) ≤ x n + most)
    (hit : ∀ n, ∃ k, k ≤ pause ∧ ¬(a ≤ x (n+k) ∧ x (n+k) ≤ b)) (pos : 0 ≤ most) (long : a + most*(pause+1) ≤ b) (n : Nat) : x n ≤ b := by
  -- After `k` ticks inside, the player is at most `k` steps behind the edge.
  have far : ∀ n, x n < a ∨ ∃ k : Nat, k ≤ pause ∧ k ≤ n ∧ x n ≤ a + most*(k+1) ∧ ∀ j, j ≤ k → a ≤ x (n-k+j) ∧ x (n-k+j) ≤ b := by
    intro n
    induction n with
    | zero => exact .inl begin_
    | succ n ih =>
      by_cases out : x (n+1) < a
      · exact .inl out
      have near := step n
      have mono : ∀ k : Nat, k ≤ pause → most*((k:Int)+1) ≤ most*((pause:Int)+1) := fun k h =>
        Int.mul_le_mul_of_nonneg_left (by omega) pos
      right
      rcases ih with ih | ⟨k,small,le,way,all⟩
      · refine ⟨0,by omega,by omega,by simp; omega,?_⟩
        intro j h
        obtain rfl : j = 0 := by omega
        have := mono 0 (by omega)
        simp at this ⊢; omega
      · by_cases top : k = pause
        · subst top
          obtain ⟨j,h,no⟩ := hit (n-k)
          exact absurd (all j h) no
        · have e : most*(((k+1 : Nat):Int)+1) = most*((k:Int)+1) + most := by push_cast; grind
          have := mono (k+1) (by omega)
          refine ⟨k+1,by omega,by omega,by omega,?_⟩
          intro j h
          by_cases last : j = k+1
          · subst last
            rw [show n+1-(k+1)+(k+1) = n+1 by omega]; omega
          · have := all j (by omega)
            rwa [show n+1-(k+1)+j = n-k+j by omega]
  rcases far n with h | ⟨k,small,le,way,all⟩
  · have : 0 ≤ most*((pause:Int)+1) := Int.mul_nonneg pos (by omega)
    omega
  · have := all k (Nat.le_refl _)
    rw [show n-k+k = n by omega] at this
    exact this.2

/-- Why the chart does not cover a level. -/
inductive Unknown where
  /-- The model has no rule for this solid. -/
  | solid (name : String)
  /-- Several players can push this solid, and it can fall out of the level or meets a moving solid. -/
  | crate (name : String)
  /-- `Crew.issues` is not empty, or a player has an unusual body. -/
  | crew
  /-- This player starts in a solid or above no ground. -/
  | start (mate : String)
  /-- Two doors or presses touch each other. -/
  | crowded
  /-- The players can climb out of the box that holds all solids. -/
  | open_
  /-- The map has more places or more states than the limit. -/
  | places
  deriving Repr, BEq, Inhabited

/-- A part of the space. `room` is a connected part while all doors are shut. `door` holds the places in which a player touches an open door or another solid that can go away.
`press` is the space below a press, for a player who came from the room `from_`. With `calm` the press has stood still during the stay. -/
inductive Part where
  | room (label : Nat)
  | door (solid : Nat)
  | press (solid from_ : Nat) (calm : Bool)
  deriving Repr, BEq, Hashable, Inhabited

/-- Level ground in one part. Each of the `pieces` has two corners that bound the middle of a player who touches it, and the columns of cells there. The feet of this player are
between `hang` and `top`. With `edge` the player can touch a corner of it. `gift` is the solid of a power that must be there. -/
structure Footing where
  part : Part
  pieces : List (Vec × Vec × List Nat)
  hang : Float
  top : Float
  edge : Bool := false
  gift : Option Nat := none
  belt : Float := 0
  deriving Repr, Inhabited

/-- What the chart knows about a player: the part, the last ground and the number of friends below at the last jump. -/
structure Post where
  part : Part
  foot : Nat
  lift : Nat := 0
  deriving Repr, BEq, Hashable, Inhabited

/-- The map of a crew with the meaning of its places. The facts of the map are the numbers of the taken solids. -/
structure Chart where
  posts : Array Post
  feet : Array Footing
  map : AreaMap.Crew Nat Nat
  start : List (Nat × Nat)
  /-- Places at which a player can stand in the finish. -/
  home : List Nat
  takes : List Nat

private def natFloor (x : Float) : Nat := x.floor.toUInt64.toNat
/-- A distance or height that the chart does not trust. -/
private def slack : Float := 0.05

/-- The cells of a level. `size` is the edge of a cell. -/
private structure Grid where
  low : Vec
  size : Float
  nx : Nat
  ny : Nat
  nz : Nat
  side : Bool
  deriving Inhabited

namespace Grid
variable (g : Grid)
def count : Nat := g.nx*g.ny*g.nz
def split (i : Nat) : Nat × Nat × Nat := (i % g.nx,(i/g.nx) % g.ny,i/(g.nx*g.ny))
def middle (i : Nat) : Vec :=
  let (x,y,z) := g.split i
  let at_ (a : Float) (k : Nat) := a + (k.toFloat+0.5)*g.size
  ⟨at_ g.low.x x,if g.side then g.low.y else at_ g.low.y y,at_ g.low.z z⟩
def key? (p : Vec) : Option Nat :=
  let q := (p - g.low).scale (1/g.size)
  if q.x < 0 || (!g.side && q.y < 0) || q.z < 0 then none else
  let (x,y,z) := (natFloor q.x,if g.side then 0 else natFloor q.y,natFloor q.z)
  if x < g.nx && y < g.ny && z < g.nz then some (x + g.nx*(y + g.ny*z)) else none
/-- Half of the longest way through a cell. -/
def half : Float := g.size*(if g.side then 0.7072 else 0.8661)
def around (i : Nat) : List Nat := Id.run do
  let (x,y,z) := g.split i
  let mut out := []
  for dx in [0:3] do
    for dy in (if g.side then [1] else [0,1,2]) do
      for dz in [0:3] do
        let (a,b,c) := (x+dx,y+dy,z+dz)
        if 0 < a && 0 < b && 0 < c && a ≤ g.nx && b ≤ g.ny && c ≤ g.nz then
          let j := (a-1) + g.nx*((b-1) + g.ny*(c-1))
          if j != i then out := j :: out
  return out
end Grid

/-- The height above the ground after `n` ticks of a jump with the speed `w`. -/
private def after (w : Float) (gravity dt : Float) (n : Nat) : Float :=
  let k := n.toFloat
  w*k*dt - gravity*dt*dt*k*(k+1)/2

/-- The greatest height of a flight that must first cover the flat distance `far`. -/
private def peak (w gravity dt run far : Float) : Float :=
  after w gravity dt (max (natFloor (far/(run*dt))) (natFloor (w/(gravity*dt))))

/-- Remove repeated numbers. -/
private def once (l : List Nat) : List Nat := Id.run do
  let mut seen : Std.HashSet Nat := ∅
  let mut out := #[]
  for k in l do
    if !seen.contains k then
      seen := seen.insert k
      out := out.push k
  return out.toList

private def apart (alow ahigh blow bhigh : Vec) : Float :=
  let gap (a b c d : Float) := max 0 (max (c-b) (a-d))
  (Vec.mk (gap alow.x ahigh.x blow.x bhigh.x) (gap alow.y ahigh.y blow.y bhigh.y) 0).length

/-- The flat distance between the ground and a box. -/
private def Footing.off (f : Footing) (low high : Vec) : Float := f.pieces.foldl (fun m (a,b,_) => min m (apart a b low high)) 1e9

/-- The lengths of the shortest flat ways through open columns, in meters. A way over eight directions is at most nine percent longer than a free way. -/
private def ways (g : Grid) (open_ : Array Bool) (from_ : List Nat) : Array Float := Id.run do
  let mut out : Array Float := .replicate (g.nx*g.ny) 1e9
  let mut layer := from_
  for k in from_ do out := out.set! k 0
  let next (k : Nat) : List (Nat × Float) := Id.run do
    let (x,y) := (k % g.nx,k/g.nx)
    let mut l := []
    for dx in [0:3] do
      for dy in [0:3] do
        if 0 < x+dx && 0 < y+dy && x+dx ≤ g.nx && y+dy ≤ g.ny && !(dx = 1 && dy = 1) then
          l := ((x+dx-1) + g.nx*(y+dy-1),if dx = 1 || dy = 1 then g.size else 1.4142*g.size) :: l
    return l
  for _ in [0:g.nx*g.ny] do
    if layer.isEmpty then break
    let mut more := []
    for k in layer do
      let way := out.getD k 1e9
      for (j,d) in next k do
        if open_.getD j false && way + d < out.getD j 0 - 1e-6 then
          out := out.set! j (way+d)
          more := j :: more
    layer := more
  return out

end Bound

open Bound

/-- Build the map of all moves that the limits of the engine allow. `cell` is the edge of a cell in meters. The players in the map have the order of `mates`.

A place of the map is a `Post`. A player gets to another ground only by a flight that the limits of speed and gravity allow from the last ground. Up to all other players can
stand below as steps, but each of them must be at this ground at the moment of the jump. A door with plates lets a player in only while others stand on all its plates, or
while somebody else stands in the doorway. A power works only while its owner is near enough and does nothing else, or at any time if it lasts or lets the owner walk.
A press stops everybody who needs longer below it than its longest pause.

The chart ignores walls during a flight, friends in the way and every loss of time. So it can allow a move that the engine does not allow. -/
def chart (c : Crew) (cell : Float := 0.25) (most : Nat := 400) : Except Unknown Chart := do
  let g := c.level
  let dt := g.tick
  let mates := c.mates.toArray
  let count := mates.size
  let index := g.index?
  if c.issues.any fun i => !(i matches .lost _) then throw .crew
  if count = 0 || !(0 < cell) then throw .crew
  let bodies := mates.map (·.body)
  let tall := bodies.foldl (fun m b => max m b.height) 0
  let short := bodies.foldl (fun m b => min m b.height) 1e9
  let wide := bodies.foldl (fun m b => max m b.radius) 0
  let thin := bodies.foldl (fun m b => min m b.radius) 1e9
  let run := bodies.foldl (fun m b => max m b.speed) 0
  let jump := bodies.foldl (fun m b => max m b.jump) 0
  let ease := bodies.foldl (fun m b => min m (min b.airAccel (b.drag.getD b.airAccel))) 1e9
  if !(0 < ease && 0 < run) then throw .crew
  if !g.pools.isEmpty then throw .open_
  -- What each solid is for the bound.
  let hidden := c.hidden.filterMap index
  let owners (e : Effect) : List (Nat × Power × Nat) := c.mates.zipIdx.flatMap fun (m,j) =>
    if m.statue then [] else m.powers.filterMap fun p => if p.effect == e then (index p.solid).map (j,p,·) else none
  let shown := (owners .show_).map (·.2.2)
  let gone := (owners .hide).map (·.2.2)
  let moves (s : Solid) : Bool := (s.drive matches .spin ..) || (s.drive matches .swing ..) || (s.drive matches .path ..)
  let free (s : Solid) : Bool := s.drive matches .free ..
  for s in g.solids do
    let plain := s.turns.isEmpty && s.launch == 0 && s.breaks.isNone && s.gone.isNone && s.toss.isNone && (s.shape matches .box _)
    match s.kind with
    | .item armor flight => if 0 < armor || 0 < flight || s.drive != .still then throw (.solid s.name)
    | .block | .cloud =>
      if s.hurts then
        if 0 < s.launch || !(s.drive == .still || moves s) then throw (.solid s.name)
      else if !plain || !(s.drive == .still || free s) then throw (.solid s.name)
    | _ => throw (.solid s.name)
    for n in s.needs do if !g.solids.any fun k => k.name == n && k.kind matches .item .. then throw (.solid s.name)
  let half (s : Solid) : Vec := match s.shape with | .box v => v.scale 0.5 | shape => ⟨shape.reach,shape.reach,shape.reach⟩
  -- Crates that the whole crew can push count as steps that can be everywhere and as weights on every plate.
  let grips := g.solids.foldl (fun (a,b) s => if s.kind.stands then (min a s.grip,max b s.grip) else (a,b)) ((1 : Float),(1 : Float))
  let limit := c.pushLimit (c.mates.map (·.name)) grips.1 grips.2
  let mass (s : Solid) : Float := match s.drive with | .free m _ => m | _ => 0
  let plates := (g.solids.toList.flatMap (·.pressed)).eraseDups.filterMap index
  let solid (i : Nat) : Solid := g.solids.getD i default
  let loose := g.solids.toList.zipIdx.filter fun (s,_) => free s && !(s.kind matches .item ..)
  let light := loose.filter fun (s,_) => mass s ≤ limit*1.05 ||
    -- A belt or a moving solid can also move a heavy crate. A belt that leads away from every plate does not help.
    g.solids.any fun b => (moves b && (b.at_ - s.at_).length < b.shape.reach + s.shape.reach + 8) ||
      (b.belt != {} && !(plates.all fun k => b.belt.dot (((solid k).at_ - s.at_).flat) ≤ 0))
  let held := plates.filter fun k => !light.isEmpty || loose.any fun (s,_) =>
    let (a,b) := (half s,half (solid k))
    let d := s.at_ - (solid k).at_
    d.x.abs < a.x + b.x + 0.3 && d.y.abs < a.y + b.y + 0.3 && d.z.abs < a.z + b.z + 0.3
  let boxHigh := light.foldl (fun (m : Float) (s,_) => m + 2*s.shape.reach) 0
  let boxWide := light.foldl (fun (m : Float) (s,_) => m + 2*s.shape.reach) 0
  -- The cells. A cell is blocked if every place in it is deep in a solid that always stays.
  let away (i : Nat) : Bool := !(solid i).needs.isEmpty || !(solid i).pressed.isEmpty || gone.contains i
  let stands (i : Nat) : Bool := (solid i).kind.stands && !(solid i).hurts && (!hidden.contains i || shown.contains i)
  let all := List.range g.solids.size
  let blocks := all.filter fun i => (solid i).kind == .block && (solid i).drive == .still && !(solid i).hurts && !hidden.contains i
  let walls := blocks.filter (!away ·)
  let doors := blocks.filter away
  let floors := all.filter stands
  let top (i : Nat) : Float := (solid i).at_.z + (half (solid i)).z
  let bump := (jump + (jump*jump + run*run).sqrt)/2
  let rise := after bump g.gravity dt (natFloor (bump/(g.gravity*dt))) + slack
  let heads := (count-1).toFloat*tall + boxHigh
  -- The greatest height of the feet, without a look at the distances.
  let cap := Id.run do
    let mut h := c.mates.foldl (fun m a => max m a.start.z) (-1e9)
    for _ in floors do h := floors.foldl (fun m i => if top i - tall ≤ m + heads + rise then max m (top i) else m) h
    return h + heads + rise + cell
  let hull := g.solids.toList.filter fun s => s.kind.stands && !free s
  let low : Vec := hull.foldl (fun m s => let p := s.at_ - half s; ⟨min m.x p.x,min m.y p.y,min m.z p.z⟩) ⟨1e9,1e9,1e9⟩
  let high : Vec := hull.foldl (fun m s => let p := s.at_ + half s; ⟨max m.x p.x,max m.y p.y,max m.z p.z⟩) ⟨-1e9,-1e9,-1e9⟩
  -- A player below this height touches no top and never comes up again.
  let dead := (floors.foldl (fun m i => min m (top i)) 1e9) - tall - 0.2
  let low := {low with z := max (low.z - cell) dead}
  let side := c.side
  let low := if side then {low with y := (c.mates.head?.map (·.start.y)).getD 0} else low
  if side && c.mates.any (·.start.y != low.y) then throw .crew
  let cells (a b : Float) : Nat := natFloor ((b-a)/cell) + 1
  let grid : Grid := {low, size := cell, nx := cells low.x high.x, ny := if side then 1 else cells low.y high.y, nz := cells low.z (max low.z cap), side}
  if !((high - low).length.isFinite) || 3000000 < grid.count then throw .places
  let levels (h r : Float) : List Float := [r,h/2,h-r]
  let deep := grid.half
  -- The least distance between the surface of a solid and the axis of a body whose feet are in the middle of the cell.
  let gap (i : Nat) (p : Vec) (h r : Float) : Float :=
    let s := solid i
    let f := s.start
    (levels h r).foldl (fun m z => min m (s.shape.gap (f.toLocal (p + ⟨0,0,z⟩))).1) 1e9
  -- The cells next to a solid.
  let near (i : Nat) (more : Float) : List Nat :=
    let s := solid i
    let v := half s + ⟨more,more,more⟩
    let span (a b base : Float) (n : Nat) : List Nat :=
      let u := natFloor (max 0 ((a-base)/cell))
      let w := if b < base then 0 else min n (natFloor ((b-base)/cell) + 1)
      List.range' u (w-u)
    let (a,b) := (s.at_ - v,s.at_ + v)
    if side && (low.y < a.y || b.y < low.y) then [] else
    (span (a.z-tall) b.z low.z grid.nz).flatMap fun z => (if side then [0] else span a.y b.y low.y grid.ny).flatMap fun y =>
      (span a.x b.x low.x grid.nx).map fun x => x + grid.nx*(y + grid.ny*z)
  let mut state : Array UInt8 := .replicate grid.count 0
  for i in walls do
    for k in near i 0 do
      if gap i (grid.middle k) short thin + deep < thin - 0.15 then state := state.set! k 1
  -- Doors and presses cut the space into rooms.
  let presses := all.filter fun i => (solid i).hurts && (solid i).kind.stands && !(hidden.contains i) &&
    match (solid i).drive,(solid i).shape with
      | .path stops _ _,.box _ => (solid i).turns.isEmpty && stops.all fun v => v.flat.length == 0
      | _,_ => false
  let mut core : Std.HashMap Nat Nat := ∅
  for i in doors do
    for k in near i 0 do
      if state.getD k 1 = 0 && gap i (grid.middle k) short thin + deep < thin - 0.15 then
        core := core.insert k i
        state := state.set! k 2
  for i in presses do
    let s := solid i
    let v := half s
    for y in (if side then [0] else List.range grid.ny) do
      for x in List.range grid.nx do
        let p := grid.middle (x + grid.nx*y)
        let e := thin - 0.1
        if (p.x - s.at_.x).abs ≤ v.x + e && (side || (p.y - s.at_.y).abs ≤ v.y + e) then
          for z in List.range grid.nz do
            let k := x + grid.nx*(y + grid.ny*z)
            if state.getD k 1 = 2 then throw .crowded
            if state.getD k 1 = 0 then
              core := core.insert k i
              state := state.set! k 2
  for (k,i) in core do
    if (grid.around k).any fun j => (core.get? j).any (· != i) then throw .crowded
  let mut label : Array Nat := .replicate grid.count 0
  let mut rooms := 0
  for k in [0:grid.count] do
    if state.getD k 1 = 0 && label.getD k 0 = 0 then
      rooms := rooms+1
      label := label.set! k rooms
      let mut stack := [k]
      let mut fuel := grid.count
      while 0 < fuel do
        match stack with
        | [] => break
        | q :: rest =>
          fuel := fuel-1
          stack := rest
          for j in grid.around q do
            if state.getD j 1 = 0 && label.getD j 0 = 0 then
              label := label.set! j rooms
              stack := j :: stack
  let top? := cap - cell
  -- A way over the outer edge of the solids leads into the open.
  for k in [0:grid.count] do
    let (x,y,_) := grid.split k
    if state.getD k 1 = 0 && (x = 0 || x+1 = grid.nx || (!side && (y = 0 || y+1 = grid.ny))) && (grid.middle k).z < top? &&
        c.mates.any fun m => (grid.key? (m.start + ⟨0,0,cell/2⟩)).any fun j => label.getD j 0 = label.getD k 0 then throw .open_
  -- The cells of each part. A doorway holds all places in which a body touches the door.
  let touch (i : Nat) : List Nat := (near i (wide+deep)).filter fun k => state.getD k 1 != 1 && gap i (grid.middle k) tall wide ≤ wide + deep + 0.03
  let doorway := doors.map fun i => (i,touch i)
  let below := presses.map fun i => (i,(core.toList.filter (·.2 = i)).map (·.1))
  let labels (l : List Nat) : List Nat := (once (l.map fun k => label.getD k 0)).filter (0 < ·)
  -- The rooms next to a door or a press, each with the cells at the border.
  let border (own : List Nat) : List (Nat × List Nat) :=
    let round := once (own.flatMap fun k => (k :: grid.around k).filter fun j => 0 < label.getD j 0)
    (labels round).map fun l => (l,round.filter fun k => label.getD k 0 = l)
  -- All stays below one press share the cells.
  let body (part : Part) : Part := match part with | .press i _ _ => .press i 0 true | p => p
  -- A lower cell is easier to reach, so the lowest cell of each column stands for the others in the same parts.
  let mut mark : Array Nat := label.map (· * 2^(doors.length + presses.length))
  for ((_,l),n) in (doorway ++ below).zipIdx do for k in l do mark := mark.modify k (· + 2^n)
  let marks := mark
  let zones : List Part := doors.map .door ++ presses.map fun i => .press i 0 true
  let has (part : Part) (k : Nat) : Bool := match part with
    | .room l => label.getD k 0 = l
    | p => match zones.findIdx? (· == body p) with | some n => (marks.getD k 0).testBit n | none => false
  let lowest (l : List Nat) : List Nat := Id.run do
    let mut best : Std.HashMap (Nat × Nat) Nat := ∅
    let flat := grid.nx*grid.ny
    for k in l do
      let key := (marks.getD k 0,k % flat)
      if (best.get? key).all (k < ·) then best := best.insert key k
    return (best.toList.map (·.2)).mergeSort
  let doorSides : List (Nat × List (Nat × List Nat)) := doorway.map fun (i,l) => (i,(border l).map fun ((r,s) : Nat × List Nat) => (r,lowest s))
  let pressSides : List (Nat × List (Nat × List Nat)) := below.map fun (i,l) => (i,(border l).map fun ((r,s) : Nat × List Nat) => (r,lowest s))
  let lows := below.map fun (i,l) => (i,lowest l)
  let kinds : List Part := (List.range' 1 rooms).map .room ++ doors.map .door ++ presses.map fun i => .press i 0 true
  -- The ground of each part.
  let mut ground : Array Footing := #[]
  for part in kinds do
    for i in floors do
      let s := solid i
      let (v,t) := (half s,top i)
      let hang := if s.kind == .cloud then t - 0.3 else t - (tall - thin)
      let hit := (near i (wide+cell)).filter fun k => has part k &&
        let p := grid.middle k
        hang - cell ≤ p.z && p.z ≤ t + cell && (p.x-s.at_.x).abs ≤ v.x + wide + cell/2 && (side || (p.y-s.at_.y).abs ≤ v.y + wide + cell/2)
      if hit.isEmpty then continue
      let e := cell/2
      -- Free space beside the solid and below its top shows a corner. A cell above the solid can hold a body that is up to 15 centimeters deep.
      let edge := s.kind == .block && hit.any fun k => (grid.middle k).z < t - 0.2 - deep
      -- A wall can cut the top of a solid into several pieces.
      let flat := grid.nx*grid.ny
      let mut left : Std.HashSet Nat := .ofList (hit.map (· % flat))
      for k in once (hit.map (· % flat)) do
        if !left.contains k then continue
        left := left.erase k
        let mut piece := #[k]
        let mut n := 0
        while h : n < piece.size do
          let (x,y) := (piece[n] % grid.nx,piece[n]/grid.nx)
          for dx in [0:3] do
            for dy in [0:3] do
              if 0 < x+dx && 0 < y+dy && x+dx ≤ grid.nx then
                let j := (x+dx-1) + grid.nx*(y+dy-1)
                if left.contains j then
                  left := left.erase j
                  piece := piece.push j
          n := n+1
        let a : Vec := piece.foldl (fun m k => let p := grid.middle k; ⟨min m.x p.x,min m.y p.y,t⟩) ⟨1e9,1e9,t⟩
        let b : Vec := piece.foldl (fun m k => let p := grid.middle k; ⟨max m.x p.x,max m.y p.y,t⟩) ⟨-1e9,-1e9,t⟩
        let a : Vec := ⟨max (a.x-e) (s.at_.x-v.x-wide),if side then low.y else max (a.y-e) (s.at_.y-v.y-wide),t⟩
        let b : Vec := ⟨min (b.x+e) (s.at_.x+v.x+wide),if side then low.y else min (b.y+e) (s.at_.y+v.y+wide),t⟩
        ground := ground.push {part, pieces := [(a,b,piece.toList)], hang, top := t, edge, gift := if hidden.contains i then some i else none, belt := s.belt.flat.length}
  -- Join level ground without a gap.
  let mut feet : Array Footing := #[]
  for f in ground do
    let mut one := f
    let mut rest := #[]
    for o in feet do
      if o.part == one.part && o.gift.isNone && one.gift.isNone && (o.top - one.top).abs < 0.01 && (o.hang - one.hang).abs < 0.01 && o.pieces.any (fun (a,b,_) => one.off a b ≤ 0) then
        one := {one with pieces := one.pieces ++ o.pieces, edge := o.edge || one.edge, belt := max o.belt one.belt}
      else rest := rest.push o
    feet := rest.push one
  -- A crate that falls out of the level could carry a player away.
  if let some (s,_) := light.head? then
    if (List.range (grid.nx*grid.ny)).any fun k => state.getD k 1 = 0 && feet.any (·.part == .room (label.getD k 0)) then throw (.crate s.name)
    if g.solids.any moves then throw (.crate s.name)
  let least := feet.foldl (fun m f => min m f.top) 1e9
  -- The best height of the feet over a box of the ground after a jump from `f` with `k` friends below.
  let flies (f : Footing) (k : Nat) (far height : Float) : Bool :=
    let n := k.toFloat
    let drop := if light.isEmpty then 0 else (2*g.gravity*max 0 (f.top + boxHigh - least)).sqrt
    let add := n*run + f.belt + drop
    -- The speed of a friend or of a belt fades in the air. Each friend can stand a little aside.
    let extra := slack + 2*n*wide + add*add/(2*ease) + (if light.isEmpty then 0 else boxWide + run*drop/g.gravity)
    let go (w base : Float) : Bool := height ≤ base + slack + peak w g.gravity dt run (max 0 (far - extra))
    go jump (f.top + n*tall + boxHigh) || (if light.isEmpty then f.edge && k = 0 && go bump f.top else go bump (f.top + n*tall + boxHigh))
  let e := cell/2
  -- The places of interest.
  let touching (i : Nat) : List Nat := (near i (wide+deep)).filter fun k => state.getD k 1 != 1 && gap i (grid.middle k) tall wide ≤ wide + deep + 0.03
  let items := (all.filter fun i => (solid i).kind matches .item ..).map fun i => (i,lowest (touching i))
  let pads := plates.map fun i => (i,lowest <| (near i (wide+cell)).filter fun k => state.getD k 1 != 1 && let p := grid.middle k; let s := solid i; let v := half s
    (p.z - top i).abs ≤ cell && (p.x-s.at_.x).abs ≤ v.x + wide + e && (side || (p.y-s.at_.y).abs ≤ v.y + wide + e))
  let ends := lowest <| (List.range grid.count).filter fun k => state.getD k 1 != 1 && let p := grid.middle k; let z := c.finish
    (p.x-z.at_.x).abs ≤ z.size.x/2 + e && (p.y-z.at_.y).abs ≤ z.size.y/2 + (if side then 0 else e) && (p.z-z.at_.z).abs ≤ z.size.z/2 + e
  -- The cells from which an owner reaches a solid at some moment of its movement.
  let sights := (owners .show_ ++ owners .hide ++ owners .pin).map fun (j,p,i) =>
    let s := solid i
    let far := match s.drive with | .path stops .. => stops.toList | _ => []
    let spots := (({} : Vec) :: far).map (s.start.at_ + ·)
    let a : Vec := spots.foldl (fun (m v : Vec) => ⟨min m.x v.x,min m.y v.y,min m.z v.z⟩) s.start.at_
    let b : Vec := spots.foldl (fun (m v : Vec) => ⟨max m.x v.x,max m.y v.y,max m.z v.z⟩) s.start.at_
    let v := half s
    (j,p,i,lowest <| (List.range grid.count).filter fun k => state.getD k 1 != 1 &&
      let q := grid.middle k + Vec.mk 0 0 ((bodies.getD j default).height/2)
      let d := fun (x low high : Float) => max 0 (max (low-x) (x-high))
      let off := Vec.mk (d q.x (a.x-v.x) (b.x+v.x)) (d q.y (a.y-v.y) (b.y+v.y)) (d q.z (a.z-v.z) (b.z+v.z))
      (moves s && !(s.drive matches .path ..)) || off.length ≤ p.reach + deep + 0.03)
  -- The longest pause of a press in ticks, if nobody can pass above it.
  let pause (i : Nat) : Option Nat :=
    let s := solid i
    let v := half s
    let under := floors.filter fun k => !hidden.contains k && (solid k).drive == .still &&
      let d := (solid k).at_ - s.at_
      let u := half (solid k)
      d.x.abs ≤ u.x + v.x + wide && (side || d.y.abs ≤ u.y + v.y + wide) && top k ≤ cap
    let base := under.foldl (fun m k => min m (top k)) 1e9
    match s.drive with
    | .path stops time _ =>
      let ticks := parts (time/dt)
      let poses := (List.range ticks).map fun n => (s.pose (s.wait + n.toFloat*dt)).at_.z
      let lowTop := poses.foldl (fun m z => min m (z + v.z)) 1e9
      let highest := poses.foldl (fun m z => max m (z - v.z)) (-1e9)
      -- With holes in the ground, or with room for two players above each other, the rule does not hold.
      if under.isEmpty || stops.isEmpty || lowTop ≤ cap || !(highest - base < tall + short - 0.3) ||
          (((below.find? (·.1 = i)).map (·.2)).getD []).any (fun k => (grid.middle k).z + cell < base - 0.3) then none else
      let clear := poses.map fun z => decide (short - 0.1 ≤ z - v.z - base)
      let (m,_) := (clear ++ clear).foldl (fun (m,n) (free : Bool) => if free then (max m (n+1),n+1) else (m,0)) (0,0)
      if ticks ≤ m then none else some m
    | _ => none
  -- Whether a press stops a clean run from one room to another.
  let stops (i a b : Nat) : Bool := (pause i).any fun n =>
    let sides := ((pressSides.find? (·.1 = i)).map (·.2)).getD []
    let bounds (l : Nat) : Vec × Vec := (((sides.find? (·.1 = l)).map (·.2)).getD []).foldl (fun (m,w) k =>
      let p := grid.middle k; ((⟨min m.x p.x,min m.y p.y,0⟩ : Vec),(⟨max w.x p.x,max w.y p.y,0⟩ : Vec))) (⟨1e9,1e9,0⟩,⟨-1e9,-1e9,0⟩)
    let ((a,b),(u,w)) := (bounds a,bounds b)
    let belts := g.solids.foldl (fun m s => max m s.belt.flat.length) 0
    let add := (count-1).toFloat*run + boxWide
    (n+1).toFloat*(run+belts)*dt + add*add/(2*ease) + slack < apart a b u w - 2*cell
  let feetOf (part : Part) : List Nat := (List.range feet.size).filter fun f => (feet.getD f default).part == body part
  -- The parts next to a part, with the cells in which a player can change and the condition.
  let doorItems (i : Nat) : List Nat := (solid i).needs.filterMap index
  let next (part : Part) : List (Part × List Nat) := match part with
    | .room l =>
      (doorSides.filterMap fun (i,s) => (s.find? (·.1 = l)).map fun (_,k) => (Part.door i,k)) ++
      (pressSides.filterMap fun (i,s) => (s.find? (·.1 = l)).map fun (_,k) => (Part.press i l false,k))
    | .door i => (((doorSides.find? (·.1 = i)).map (·.2)).getD []).map fun (l,k) => (.room l,k)
    | .press i l calm =>
      let sides := ((pressSides.find? (·.1 = i)).map (·.2)).getD []
      (sides.filter fun (m,_) => calm || m = l || !stops i l m).map (fun (m,k) => (.room m,k)) ++
        if calm then [] else [(.press i l true,((lows.find? (·.1 = i)).map (·.2)).getD [])]
  let foot (f : Nat) : Footing := feet.getD f default
  let friends := count-1
  -- A flight also needs the way around the walls. In one room the doors and the presses block it too.
  let flat := grid.nx*grid.ny
  let clear (f : Nat → Bool) : Array Bool := (List.range grid.count).foldl (fun (a : Array Bool) k => if f k then a.set! (k % flat) true else a) (.replicate flat false)
  let free_ := clear fun k => state.getD k 1 != 1
  let wide_ : Array (List (Array Float)) := feet.map fun f => f.pieces.map fun (_,_,l) => if side then #[] else ways grid free_ l
  let rounds : Array (List (Array Float)) := feet.map fun f => match f.part with
    | .room l => let open_ := clear fun k => label.getD k 0 = l
                 f.pieces.map fun (_,_,l) => if side then #[] else ways grid open_ l
    | _ => []
  -- The least flat distance from a ground to a box with these columns.
  let round (inRoom : Bool) (f : Nat) (low high : Vec) (columns : List Nat) : Float :=
    ((foot f).pieces.zip ((if inRoom then rounds else wide_).getD f [])).foldl (init := 1e9) fun best ((a,b,_),l) =>
      let straight := apart a b low high
      min best (if side then straight else max straight (0.92*(columns.foldl (fun m k => min m (l.getD k 0)) 1e9) - 1.5*cell))
  let table2 (inRoom : Bool) : Array (Array Float) := (List.range feet.size).toArray.map fun a => (List.range feet.size).toArray.map fun b =>
    let (f,o) := (foot a,foot b)
    o.pieces.foldl (fun m (u,v,l) => min m (round (inRoom && f.part == o.part && (f.part matches .room _)) a u v l)) 1e9
  let between := table2 true
  let straight := table2 false
  -- A player who has come through a door or a press can have flown past the walls.
  let inside (p : Post) : Bool := body p.part == (foot p.foot).part && (p.part matches .room _)
  let reaches (p : Post) (q : Nat) : Bool :=
    let c := grid.middle q
    let v : Vec := ⟨e,if side then 0 else e,0⟩
    let f := foot p.foot
    let height := c.z - e
    flies f p.lift 0 height && flies f p.lift (round (inside p) p.foot (c - v) (c + v) [q % flat]) height
  let lands (p : Post) (b : Nat) (more : Float) : Bool :=
    let o := foot b
    let far := ((if inside p then between else straight).getD p.foot #[]).getD b 0
    -- The head of a friend is higher than the ground of this friend.
    flies (foot p.foot) p.lift (far - more) (o.hang - 0.02 + if 0 < more then short - 0.3 else 0)
  -- Friends on a ground can also carry a player who only comes near it.
  let wider := 2*wide*friends.toFloat
  -- Whether more friends below give a new ground or a new cell of interest.
  let interest : List Nat := ((items ++ pads).flatMap (·.2) ++ sights.flatMap (·.2.2.2) ++ ends ++ (doorSides ++ pressSides).flatMap fun s => s.2.flatMap (·.2)) |> once
  let gains (f k : Nat) : Array Bool :=
    let p : Post := {part := .room 0, foot := f, lift := k}
    ((List.range feet.size).map fun b => lands p b 0 || (k = 0 && b = f)).toArray ++ ((List.range feet.size).map fun b => lands p b wider || (k = 0 && b = f)).toArray ++
      (interest.map (reaches p)).toArray
  let table := ((List.range feet.size).map fun f => (List.range (friends+1)).map (gains f)).toArray
  let helps (f k : Nat) : Bool := let l := table.getD f []; l[k]? != l[k-1]?
  let mut posts : Array Post := #[]
  let mut known : Std.HashMap Post Nat := ∅
  let mut start : List (Nat × Nat) := []
  for (m,j) in c.mates.zipIdx do
    let some k := grid.key? (m.start + ⟨0,0,min 0.02 (cell/4)⟩) | throw (.start m.name)
    let part : Part := if 0 < label.getD k 0 then .room (label.getD k 0) else
      match (below.find? fun (_,l) => l.contains k) with | some (i,_) => .press i 0 true | none => .room 0
    if part == .room 0 then throw (.start m.name)
    -- A player can also start on the heads of friends.
    let column := c.mates.filter fun o => o.start.z < m.start.z && (o.start - m.start).flat.length < 2*wide
    let stacked := column.any fun o => (o.start.z + o.body.height - m.start.z).abs ≤ 0.1
    let depth := column.foldl (fun h o => min h o.start.z) m.start.z
    let some f := (feetOf part).find? (fun f => let o := foot f
      o.gift.isNone && ((if stacked then depth else m.start.z) - o.top).abs ≤ 0.1 && o.off m.start m.start ≤ 0) | throw (.start m.name)
    let p : Post := {part, foot := f}
    if !known.contains p then
      known := known.insert p posts.size
      posts := posts.push p
    start := start ++ [(j,known.getD p 0)]
  -- Links between the places. The conditions follow when all places are known.
  let mut links : Array (Nat × Nat × Nat) := #[]
  let mut n := 0
  while n < posts.size && n < most do
    let p := posts.getD n default
    -- The number tells the kind: 0 is a landing, 1 a landing on friends, 2 a change of the part and 3 a jump from friends.
    let mut out : List (Post × Nat) := []
    for (q,l) in next p.part do
      if l.any (reaches p) then out := ({p with part := q},2) :: out
    for b in feetOf p.part do
      if b != p.foot || 0 < p.lift then
        if lands p b 0 then out := ({part := p.part,foot := b},0) :: out
    -- A flight through a door or past a press can end in the next room.
    if !(p.part matches .room _) then
      for (q,_) in next p.part do
        if q matches .room _ then for b in feetOf q do if lands p b 0 then out := ({part := q,foot := b},0) :: out
    for (b,o) in (List.range feet.size).map (fun b => (b,foot b)) do
      if (b != p.foot || 0 < p.lift) && (o.part == body p.part || (next p.part).any (body ·.1 == o.part)) && 0 < friends && !(o.part == body p.part && lands p b 0) && lands p b (max 0.001 wider) then
        out := ({part := p.part,foot := b},1) :: out
    if p.lift = 0 then
      for k in List.range' 1 friends do if helps p.foot k then out := ({p with lift := k},3) :: out
    for (q,kind) in out do
      if !known.contains q then
        known := known.insert q posts.size
        posts := posts.push q
      links := links.push (n,known.getD q 0,kind)
    n := n+1
  if most ≤ posts.size then throw .places
  let every := (List.range posts.size).map fun i => (i,posts.getD i default)
  -- Somebody who carries others stands, so the place of this player names the present ground and no friends. The lowest one stands in the part of the ground.
  let atFoot (f : Nat) : List Nat := (every.filter fun (_,p) => p.foot = f && p.lift = 0).map (·.1)
  let below_ (f : Nat) : List Nat := (every.filter fun (_,p) => p.foot = f && p.lift = 0 && body p.part == (foot f).part).map (·.1)
  let atPart (part : Part) : List Nat := (every.filter fun (_,p) => p.part == part).map (·.1)
  -- The places from which a player can touch one of some cells.
  let from_ (l : List Nat) : List Nat := (every.filter fun (_,p) => l.any fun k => has p.part k && reaches p k).map (·.1)
  let guards (l : List Nat) (who : List Nat := []) : List (List (AreaMap.Crew.Guard Nat)) := l.map fun place => [{place, who}]
  -- `k` friends in some places, in all shares.
  let rec shares : Nat → List Nat → List (List (AreaMap.Crew.Guard Nat))
    | 0, _ => [[]]
    | _+1, [] => []
    | k+1, a :: l => (List.range (k+2)).flatMap fun m => (shares (k+1-m) l).map fun r => if m = 0 then r else {place := a, count := m} :: r
  termination_by k l => (l.length,k)
  -- The ways to let an owner use a power on a solid. Without `walks` the owner stands still, so somebody else must move. Friends can push the owner if the crew is not `firm`.
  -- An owner who touches a hidden solid keeps it away, so nobody needs help with it.
  let using_ (e : Effect) (i : Nat) : List (List (AreaMap.Crew.Guard Nat)) := (sights.filter fun (_,p,k,_) => k = i && p.effect == e).flatMap fun (j,p,_,l) =>
    if 0 < p.lasts || p.walks || e == .hide || (!c.firm && 1 < count) then [[]] else guards (from_ l) [j]
  -- Somebody who presses a plate stands on the ground that holds it.
  let spots := pads.map fun (i,l) => (i,(from_ l).filter fun a => let p := posts.getD a default; let o := foot p.foot; let s := solid i; let v := half s
    p.lift = 0 && body p.part == o.part && (o.top - top i).abs < 0.01 && o.off (s.at_ - v) (s.at_ + v) ≤ 0)
  -- One player can press two plates that are close together.
  let close (a b : Nat) : Bool :=
    let (u,v) := (half (solid a),half (solid b))
    apart ((solid a).at_ - u) ((solid a).at_ + u) ((solid b).at_ - v) ((solid b).at_ + v) < 2*wide + 0.1
  -- A player can also step from a plate into the doorway next to it. The door reacts in the next step, so this player needs no friend on that plate.
  let near (a b : Nat) : Bool :=
    let (u,v) := (half (solid a),half (solid b))
    let flat (p : Vec) : Vec := {p with z := 0}
    apart (flat ((solid a).at_ - u)) (flat ((solid a).at_ + u)) (flat ((solid b).at_ - v)) (flat ((solid b).at_ + v)) < 2*wide + 3*run*dt + 0.1
  let pressing (i : Nat) : List (List (AreaMap.Crew.Guard Nat)) :=
    -- A crate in the doorway keeps the door open for good after the first time.
    let stuck := all.any fun k => ((solid k).drive matches .free ..) &&
      let (u,v) := (half (solid k),half (solid i))
      apart ((solid k).at_ - u) ((solid k).at_ + u) ((solid i).at_ - v) ((solid i).at_ + v) < 0.3
    let need := if stuck then [] else ((solid i).pressed.filterMap index).filter fun k => !held.contains k && !near k i
    let need := need.foldl (fun l k => if l.any (close k) then l else k :: l) []
    need.foldl (init := [[]]) fun out k => out.flatMap fun r => (((spots.find? (·.1 = k)).map (·.2)).getD []).map fun place =>
      -- Two guards at one place must be two players.
      if r.any (·.place = place) then r.map fun (q : AreaMap.Crew.Guard Nat) => if q.place = place then {q with count := q.count+1} else q else {place} :: r
  let each (f : Nat → List (List (AreaMap.Crew.Guard Nat))) : Array (List (List (AreaMap.Crew.Guard Nat))) := all.toArray.map fun i => (f i).eraseDups
  let (shows,hides,pins,plates_) := (each (using_ .show_),each (using_ .hide),each (using_ .pin),each fun i => if (solid i).pressed.isEmpty then [] else pressing i)
  let mut ways : Array (AreaMap.Crew.Way Nat Nat) := #[]
  for (a,b,kind) in links do
    if 100000 < ways.size then throw .places
    let (p,q) := (posts.getD a default,posts.getD b default)
    let way : AreaMap.Crew.Way Nat Nat := {src := a, dst := b}
    let gift := (foot q.foot).gift
    match kind with
    | 0 => match gift with
      | none => ways := ways.push way
      | some i => for helps in shows.getD i [] do ways := ways.push {way with helps}
    | 1 => for place in below_ q.foot do ways := ways.push {way with helps := [{place}]}
    | 3 => for helps in (shares q.lift (atFoot p.foot)).filter fun l => l.any fun h => (below_ p.foot).contains h.place do ways := ways.push {way with helps}
    | _ => match q.part with
      | .door i =>
        for place in atPart q.part do ways := ways.push {way with helps := [{place}]}
        if !(solid i).needs.isEmpty then ways := ways.push {way with needs := doorItems i}
        for helps in plates_.getD i [] do ways := ways.push {way with helps}
        for helps in hides.getD i [] do ways := ways.push {way with helps}
      | .press i _ true =>
        for helps in pins.getD i [] do ways := ways.push {way with helps}
        if !(solid i).needs.isEmpty then ways := ways.push {way with needs := doorItems i}
      | _ => ways := ways.push way
  for (i,l) in items do
    for place in from_ l do ways := ways.push {src := place, dst := place, sets := [i], without := [i]}
  -- A way without a condition replaces all ways between the same places.
  let open_ : Std.HashSet (Nat × Nat) := .ofList ((ways.toList.filter fun w => w.helps.isEmpty && w.needs.isEmpty && w.sets.isEmpty).map fun w => (w.src,w.dst))
  let kept := (ways.toList.filter fun w => !w.sets.isEmpty || (w.helps.isEmpty && w.needs.isEmpty) || !open_.contains (w.src,w.dst))
  -- Drop equal ways. The key holds each number of a way.
  let key (w : AreaMap.Crew.Way Nat Nat) : List Nat := [w.src,w.dst,w.needs.length] ++ w.needs ++ w.sets.length :: w.sets ++ w.helps.flatMap fun h => h.place :: h.count :: h.who.length :: h.who
  let (kept,_) := kept.foldl (init := ((#[] : Array (AreaMap.Crew.Way Nat Nat)),({} : Std.HashSet (List Nat)))) fun (out,seen) w =>
    let k := key w
    if seen.contains k then (out,seen) else (out.push w,seen.insert k)
  let kept := kept.toList
  let map : AreaMap.Crew Nat Nat := {places := List.range posts.size, ways := kept, still := (c.mates.zipIdx.filter (·.1.statue)).map (·.2)}
  return {posts,feet,map,start,home := from_ ends,takes := c.takes.filterMap index}

namespace Bound.Chart

/-- All players stand in the finish and have all items. -/
def won (m : Chart) (p : AreaMap.Crew.Party Nat Nat) : Bool := p.at_.all (fun a => m.home.contains a.2) && m.takes.all p.held.contains

/-- The numbers of the ways that begin at each place. -/
def table (m : Chart) : Array (List Nat) := Array.ofFn (n := m.posts.size) fun p => (m.map.ways.zipIdx.filter (·.1.src = p.val)).map (·.2)

/-- The moves of one player that begin at the present places. -/
def choices (table : Array (List Nat)) (p : AreaMap.Crew.Party Nat Nat) : List AreaMap.Crew.Move :=
  p.at_.flatMap fun (i,a) => (table.getD a []).map fun w => ⟨w,[i]⟩

/-- Search the whole map. `unreachable` holds for every number of moves. Each way must move one player, which holds for each chart. -/
def route (m : Chart) (limit : Nat := 1000) : RouteResult AreaMap.Crew.Move :=
  if m.map.ways.all fun w => w.together = 1 && w.src < m.posts.size then
    let table := m.table
    (m.map.system m.start).findRouteBy (choices table) limit m.won
  else .cutoff

private theorem picks_one {l who : List Nat} (h : who ∈ AreaMap.Crew.picks 1 l) : ∃ i, who = [i] := by
  induction l with
  | nil => simp [AreaMap.Crew.picks] at h
  | cons a l ih =>
    simp only [AreaMap.Crew.picks,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton] at h
    rcases h with h | h
    · exact ⟨a,h⟩
    · exact ih h

theorem route_unreachable {m : Chart} {limit : Nat} (h : m.route limit = .unreachable) {p : AreaMap.Crew.Party Nat Nat}
    (reached : (m.map.system m.start).Reachable p) : m.won p = false := by
  unfold route at h
  split at h
  · rename_i single
    refine System.findRouteBy_unreachable _ h ?_ reached
    intro s _ a c ok
    simp only [AreaMap.Crew.system,Option.map_eq_some_iff] at ok
    obtain ⟨t,ok,_⟩ := ok
    simp only [AreaMap.Crew.step,Option.bind_eq_some_iff] at ok
    obtain ⟨w,hit,ok⟩ := ok
    split at ok
    · rename_i good
      have one := List.all_eq_true.mp single w (List.mem_of_getElem? hit)
      simp only [Bool.and_eq_true,decide_eq_true_eq] at one
      have who := good.1
      rw [one.1] at who
      obtain ⟨i,who⟩ := picks_one who
      have at_ := (good.2.1 i (by simp [who])).1
      simp only [choices,List.mem_flatMap,List.mem_map]
      refine ⟨(i,w.src),at_,a.way,?_,?_⟩
      · simp only [table,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,one.2,dite_true,Option.getD_some,List.mem_map,List.mem_filter]
        exact ⟨(w,a.way),⟨List.mem_zipIdx_iff_getElem?.mpr hit,by simp⟩,rfl⟩
      · cases a; simp_all
    · cases ok
  · cases h

/-- Look through the map without a certificate. `some true` means that a state at the finish exists, and `some false` that none of the states is there. `none` means that the
map has more than `most` states before one of these answers. `route` can need much more time, so `Crew.bound` asks here first. -/
def scan (m : Chart) (most : Nat) : Option Bool := Id.run do
  let table := m.table
  let sys := m.map.system m.start
  if m.won sys.initial then return some true
  let mut seen : Std.HashSet (AreaMap.Crew.Party Nat Nat) := .ofList [sys.initial]
  let mut queue := #[sys.initial]
  let mut i := 0
  while h : i < queue.size do
    let p := queue[i]
    if most < queue.size then return none
    for a in choices table p do
      if let some c := sys.step p a then
        if !seen.contains c.state then
          if m.won c.state then return some true
          seen := seen.insert c.state
          queue := queue.push c.state
    i := i+1
  return some false

/-- The numbers of the grounds on which a player can stand with the feet at a point. -/
def under (m : Chart) (p : Vec) : List Nat := (List.range m.feet.size).filter fun i =>
  let f := m.feet.getD i default
  (f.top - p.z).abs ≤ 0.04 && f.off p p ≤ 0.001

/-- All states of the map in short form, for each choice of the players that count. A state holds the ground of these players and the taken items. -/
structure Reach where
  views : Array (Std.HashSet (List Nat × List Nat))
  states : Nat
  complete : Bool

/-- List all states of the map. -/
def reach (m : Chart) (most : Nat := 200000) : Reach := Id.run do
  let table := m.table
  let sys := m.map.system m.start
  let masks := 2^m.start.length
  let view (p : AreaMap.Crew.Party Nat Nat) (mask : Nat) : List Nat × List Nat :=
    (p.at_.zipIdx.map fun ((_,a),i) => if mask.testBit i then (m.posts.getD a default).foot+1 else 0,p.held.mergeSort)
  let mut views : Array (Std.HashSet (List Nat × List Nat)) := .replicate masks ∅
  let mut seen : Std.HashSet (AreaMap.Crew.Party Nat Nat) := .ofList [sys.initial]
  let mut queue := #[sys.initial]
  let mut i := 0
  while h : i < queue.size do
    let p := queue[i]
    if most < queue.size then return ⟨views,queue.size,false⟩
    for k in [0:masks] do views := views.modify k (·.insert (view p k))
    for a in choices table p do
      if let some c := sys.step p a then
        if !seen.contains c.state then
          seen := seen.insert c.state
          queue := queue.push c.state
    i := i+1
  return ⟨views,queue.size,true⟩

/-- A state of a real run is on the map. Only players who stand on the ground count, and only taken items. `false` for a clean run shows a mistake in the chart. -/
def allows (m : Chart) (r : Reach) (s : Stage) (x : State) : Bool :=
  let all := x.players.toList.zipIdx
  let spots := all.map fun (p,i) =>
    let own := s.body i
    let friend := all.any fun (q,j) => i != j && (q.at_.z + (s.body j).height - p.at_.z).abs < 0.35 && (q.at_-p.at_).flat.length < own.radius + (s.body j).radius
    if p.ground.isNone || friend then [] else m.under p.at_
  let held := (x.world.removed.filter fun k => (s.crew.level.solids.getD k default).kind matches .item ..).mergeSort
  let mask := spots.zipIdx.foldl (fun n (l,i) => if l.isEmpty then n else n + 2^i) 0
  let picks := spots.foldr (fun l out => (if l.isEmpty then [0] else l.map (·+1)).flatMap fun a => out.map (a :: ·)) [[]]
  !r.complete || picks.any fun l => (r.views.getD mask ∅).contains (l,held)

end Bound.Chart

/-- What the chart says about the finish. -/
inductive Bound where
  /-- No play in the scope of the chart ends well. -/
  | impossible
  /-- The chart allows a way. It ignores much, so this is no play. -/
  | open_
  | unknown (why : Unknown)
  deriving Repr, BEq, Inhabited

/-- Search all moves that the limits of the level allow. A map with more than `states` states gives `unknown`. -/
def bound (c : Crew) (cell : Float := 0.25) (states : Nat := 50000) : Crew.Bound := match c.chart cell with
  | .error e => .unknown e
  | .ok m => match m.scan states with
    | none => .unknown .places
    | some true => .open_
    | some false => if m.route = .unreachable then .impossible else .unknown .places

/-- `impossible` rests on a map in which no sequence of moves brings the crew to the finish. -/
theorem bound_impossible {c : Crew} {cell : Float} {states : Nat} (h : c.bound cell states = .impossible) :
    ∃ m, c.chart cell = .ok m ∧ ∀ p, (m.map.system m.start).Reachable p → m.won p = false := by
  unfold bound at h
  split at h
  · cases h
  · rename_i m ok
    refine ⟨m,ok,fun p reached => ?_⟩
    split at h
    · cases h
    · cases h
    · split at h
      · rename_i none
        exact m.route_unreachable none reached
      · cases h

/-- The answer to the question whether a crew can finish. -/
inductive Verdict where
  /-- `Crew.bound` covers every play in its scope, and none ends well. -/
  | impossible
  /-- These legs end well and without a hit. A replay of the engine confirms them. -/
  | possible (legs : List Leg)
  /-- The bound allows a way, but the search finds none. So the question stays open. -/
  | undecided (why : Option Unknown)
  deriving Repr, Inhabited

/-- Ask the bound first and then the search. The search runs only if the bound gives no answer. -/
def verdict (c : Crew) (q : Quest) (cell : Float := 0.25) : Verdict :=
  match c.bound cell with
  | .impossible => .impossible
  | b =>
    let s := c.stage q.seconds
    let a := s.explore (q.over c) true
    match a.wins.head?.bind (a.nodes[·]?) with
    | some n => if s.wins n.legs.reverse then .possible n.legs.reverse else .undecided none
    | none => .undecided (match b with | .unknown e => some e | _ => none)

/-- The verdict `impossible` comes only from the bound. -/
theorem verdict_impossible {c : Crew} {q : Quest} {cell : Float} (h : c.verdict q cell = .impossible) : c.bound cell = .impossible := by
  unfold verdict at h
  split at h
  · assumption
  · dsimp only at h
    split at h
    · split at h <;> cases h
    · cases h

/-- The verdict `possible` holds a play that the engine confirms. -/
theorem verdict_possible {c : Crew} {q : Quest} {cell : Float} {legs : List Leg} (h : c.verdict q cell = .possible legs) :
    (c.stage q.seconds).wins legs = true := by
  unfold verdict at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · split at h
      · rename_i ok
        cases h
        exact ok
      · cases h
    · cases h

end Gamelib.Blockout.Crew
