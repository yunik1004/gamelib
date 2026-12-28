import Gamelib.Core.Decimal
import Gamelib.Space.AreaMap.Crew
import Gamelib.Space.Blockout.Crew.Timing

/-! The words of `Crew.bound` and the cells of a level: parts of the space, ground, posts and the chart, two theorems about flights and strips, and searches through the cells.
`Crew.Bound` tells what a chart proves. -/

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

def natFloor (x : Float) : Nat := x.floor.toUInt64.toNat
/-- A distance or height that the chart does not trust. -/
def slack : Float := 0.05

/-- The cells of a level. `size` is the edge of a cell. -/
structure Grid where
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
  let at_ (a : Float) (k : Nat) := a + (k.real+0.5)*g.size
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

/-- Number the connected parts of the cells with `free`, from one on. The other cells get zero. The second answer is the number of parts. -/
def rooms (free : Nat → Bool) : Array Nat × Nat := Id.run do
  let mut label : Array Nat := .replicate g.count 0
  let mut rooms := 0
  for k in [0:g.count] do
    if free k && label.getD k 0 = 0 then
      rooms := rooms+1
      label := label.set! k rooms
      let mut stack := [k]
      let mut fuel := g.count
      while 0 < fuel do
        match stack with
        | [] => break
        | q :: rest =>
          fuel := fuel-1
          stack := rest
          for j in g.around q do
            if free j && label.getD j 0 = 0 then
              label := label.set! j rooms
              stack := j :: stack
  return (label,rooms)

/-- Cut a list of flat columns into the pieces that hang together. -/
def pieces (columns : List Nat) : List (Array Nat) := Id.run do
  let mut left : Std.HashSet Nat := .ofList columns
  let mut out := #[]
  for k in columns do
    if !left.contains k then continue
    left := left.erase k
    let mut piece := #[k]
    let mut n := 0
    while h : n < piece.size do
      let (x,y) := (piece[n] % g.nx,piece[n]/g.nx)
      for dx in [0:3] do
        for dy in [0:3] do
          if 0 < x+dx && 0 < y+dy && x+dx ≤ g.nx then
            let j := (x+dx-1) + g.nx*(y+dy-1)
            if left.contains j then
              left := left.erase j
              piece := piece.push j
      n := n+1
    out := out.push piece
  return out.toList
end Grid

/-- The height above the ground after `n` ticks of a jump with the speed `w`. -/
def after (w : Float) (gravity dt : Float) (n : Nat) : Float :=
  let k := n.real
  w*k*dt - gravity*dt*dt*k*(k+1)/2

/-- The greatest height of a flight that must first cover the flat distance `far`. -/
def peak (w gravity dt run far : Float) : Float :=
  after w gravity dt (max (natFloor (far/(run*dt))) (natFloor (w/(gravity*dt))))

/-- Remove repeated numbers. -/
def once (l : List Nat) : List Nat := Id.run do
  let mut seen : Std.HashSet Nat := ∅
  let mut out := #[]
  for k in l do
    if !seen.contains k then
      seen := seen.insert k
      out := out.push k
  return out.toList

def apart (alow ahigh blow bhigh : Vec) : Float :=
  let gap (a b c d : Float) := max 0 (max (c-b) (a-d))
  (Vec.mk (gap alow.x ahigh.x blow.x bhigh.x) (gap alow.y ahigh.y blow.y bhigh.y) 0).length

/-- The flat distance between the ground and a box. -/
def Footing.off (f : Footing) (low high : Vec) : Float := f.pieces.foldl (fun m (a,b,_) => min m (apart a b low high)) 1e9

/-- The lengths of the shortest flat ways through open columns, in meters. A way over eight directions is at most nine percent longer than a free way. -/
def ways (g : Grid) (open_ : Array Bool) (from_ : List Nat) : Array Float := Id.run do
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

/-- Drop the ways that say nothing new. -/
def compact (ways : List (AreaMap.Crew.Way Nat Nat)) : List (AreaMap.Crew.Way Nat Nat) :=
  -- A way without a condition replaces all ways between the same places.
  let open_ : Std.HashSet (Nat × Nat) := .ofList ((ways.filter fun w => w.helps.isEmpty && w.needs.isEmpty && w.sets.isEmpty).map fun w => (w.src,w.dst))
  let kept := (ways.filter fun w => !w.sets.isEmpty || (w.helps.isEmpty && w.needs.isEmpty) || !open_.contains (w.src,w.dst))
  -- Drop equal ways. The key holds each number of a way.
  let key (w : AreaMap.Crew.Way Nat Nat) : List Nat := [w.src,w.dst,w.needs.length] ++ w.needs ++ w.sets.length :: w.sets ++ w.helps.flatMap fun h => h.place :: h.count :: h.who.length :: h.who
  let (kept,_) := kept.foldl (init := ((#[] : Array (AreaMap.Crew.Way Nat Nat)),({} : Std.HashSet (List Nat)))) fun (out,seen) w =>
    let k := key w
    if seen.contains k then (out,seen) else (out.push w,seen.insert k)
  kept.toList

end Bound
end Gamelib.Blockout.Crew
