/-! A board of cells for turn-based games: tactics, chess-like games, board games and roguelikes. It answers where a unit can walk with its steps, which way it takes, what stands between two cells,
from which side a wall gives cover, which cells enemies can hit in their next turn, and which cells are weak points of a map.

A cell is a number: row times width plus column. The rules of the game stay outside. The caller gives the steps for each cell as a function, so each kind of unit can have own steps, and gives the
distance, the reach of an attack and the values of cover. Use `Gamelib.Space.Board.Solids` to read a board from solids in meters. -/

namespace Gamelib

/-- `four` joins cells by their sides, `eight` also by their corners. In `hex`, each odd row lies half a cell to the right. -/
inductive Board.Shape where | four | eight | hex deriving Repr, DecidableEq, Inhabited

structure Board where
  width : Nat
  height : Nat
  shape : Board.Shape := .four
  deriving Repr, DecidableEq, Inhabited

namespace Board
variable (b : Board)

def size : Nat := b.width*b.height
@[noinline] private def again (n : Nat) : Nat := n
/-- The same board in new memory, for one more task. -/
def copy : Board := {b with width := again b.width}
theorem copy_eq : b.copy = b := rfl
/-- The number of a cell from its column and its row. -/
def at_ (x y : Nat) : Nat := y*b.width+x
def x (c : Nat) : Nat := c%b.width
def y (c : Nat) : Nat := c/b.width
def cells : List Nat := List.range b.size
/-- A rectangle of cells. Both corners belong to it. Cells outside of the board fall away. -/
def area (x0 x1 y0 y1 : Nat) : List Nat := b.cells.filter fun c => x0 ≤ b.x c && b.x c ≤ x1 && y0 ≤ b.y c && b.y c ≤ y1

private def gap (m n : Nat) : Nat := max m n - min m n
/-- The place of a cell as whole numbers. On a hex board one cell is two units wide. -/
def point (c : Nat) : Int × Int := match b.shape with | .hex => (2*b.x c+b.y c%2,b.y c) | _ => (b.x c,b.y c)
/-- The fewest steps between two cells on an empty board. -/
def far (c d : Nat) : Nat :=
  let dy := gap (b.y c) (b.y d)
  match b.shape with
  | .four => gap (b.x c) (b.x d)+dy
  | .eight => max (gap (b.x c) (b.x d)) dy
  | .hex => dy+(gap (2*b.x c+b.y c%2) (2*b.x d+b.y d%2)-dy)/2
/-- The neighbors of a cell. -/
def near (c : Nat) : List Nat := Id.run do
  let mut l := []
  for y in [b.y c-1:b.y c+2] do
    for x in [b.x c-1:b.x c+2] do
      let d := b.at_ x y
      if x < b.width && y < b.height && b.far c d = 1 then l := d :: l
  return l.reverse
/-- The steps that lead from each cell to other cells, in one flat table. Many tasks can read it at once. The neighbors of cell `c` stand in `to_` from `first[c]` to `first[c+1]`. -/
structure Links where
  first : Array Nat
  to_ : Array Nat
  deriving Repr, Inhabited, BEq
namespace Links
def size (l : Links) : Nat := l.first.size-1
/-- The cells after one step from `c`. -/
def next (l : Links) (c : Nat) : List Nat := (l.to_.extract (l.first.getD c 0) (l.first.getD (c+1) 0)).toList
/-- Links from a list of neighbors for each cell. Use it for a map that is no grid, such as provinces or rooms. -/
def ofLists (rows : List (List Nat)) : Links := rows.foldl (fun l r => ⟨l.first.push (l.to_.size+r.length),l.to_ ++ r.toArray⟩) ⟨#[0],#[]⟩
/-- Add one-way steps, such as ladders, jumps or tunnels. Add both directions for a two-way step. -/
def with_ (l : Links) (more : List (Nat × Nat)) : Links := ofLists ((List.range l.size).map fun c => l.next c ++ (more.filter (·.1 = c)).map (·.2))
/-- The steps to enter each cell once. No shortest way costs more, so this budget reaches every cell that a unit can reach. -/
def whole (l : Links) (cost : Nat → Nat) : Nat := (List.range l.size).foldl (fun n c => n+cost c) 0
/-- The same table in new memory, for one more task. -/
def copy (l : Links) : Links := ⟨#[] ++ l.first,#[] ++ l.to_⟩
theorem copy_eq (l : Links) : l.copy = l := by simp [copy]
end Links
/-- The neighbors of all cells. Compute them once and hand them to `range`. -/
def links : Links := .ofLists ((List.range b.size).map b.near)

/-! ## Movement range. `links` can also hold ladders, doors or one-way steps. -/

/-- The cells that a unit reaches with its steps. `best` holds zero for a cell out of reach and otherwise the fewest steps plus one. `before` holds the cell before on such a way. -/
structure Range where
  start : Nat
  best : Array Nat
  before : Array Nat
  /-- The reached cells, the nearest first. The start is the first one. -/
  cells : Array Nat
  deriving Repr, Inhabited

namespace Range
/-- The fewest steps to a cell, or `none` if the unit cannot reach it. -/
def steps? (r : Range) (c : Nat) : Option Nat := match r.best.getD c 0 with | 0 => none | n+1 => some n
def reaches (r : Range) (c : Nat) : Bool := (r.steps? c).isSome
/-- A shortest way to a cell without the start, for example for an animation or for traps on the way. -/
def way? (r : Range) (goal : Nat) : Option (List Nat) := if r.reaches goal then some (go r.best.size goal []) else none
where go : Nat → Nat → List Nat → List Nat
  | 0,_,l => l
  | n+1,c,l => if c = r.start then l else go n (r.before.getD c r.start) (c :: l)
end Range

/-- All cells that a unit reaches from `start` with at most `budget` steps. `cost` gives the steps to enter a cell. Zero means that this unit cannot enter it, for example a wall or a cell with an
enemy. The unit may pass a friend and not stop there, so remove such cells from the answer. -/
@[specialize] def range (links : Links) (cost : Nat → Nat) (start budget : Nat) : Range := Id.run do
  let mut best := Array.replicate links.size 0
  let mut before := Array.replicate links.size start
  let mut cells := #[]
  if links.size ≤ start then return {start,best,before,cells}
  let mut rows : Array (Array Nat) := (Array.replicate (budget+1) #[]).setIfInBounds 0 #[start]
  best := best.setIfInBounds start 1
  for n in [0:budget+1] do
    for c in rows.getD n #[] do
      if best.getD c 0 ≠ n+1 then continue
      cells := cells.push c
      for k in [links.first.getD c 0:links.first.getD (c+1) 0] do
        let d := links.to_.getD k 0
        let s := cost d
        if s ≠ 0 && n+s ≤ budget && d < links.size then
          let old := best.getD d 0
          if old = 0 || n+s+1 < old then
            best := best.setIfInBounds d (n+s+1)
            before := before.setIfInBounds d c
            rows := rows.modify (n+s) (·.push d)
  return {start,best,before,cells}

/-- A way over the board that costs `n` steps. -/
inductive Way (links : Links) (cost : Nat → Nat) (start : Nat) : Nat → Nat → Prop where
  | here : Way links cost start start 0
  | step {c d n : Nat} : Way links cost start c n → d ∈ links.next c → 0 < cost d → Way links cost start d (n+cost d)

/-- Test an answer of `range`. A pass proves that the answer is exact, see `exact_real` and `exact_least`. -/
def Range.exact (r : Range) (links : Links) (cost : Nat → Nat) (budget : Nat) : Bool :=
  r.steps? r.start == some 0 && (List.range r.best.size).all fun c => match r.steps? c with
    | none => true
    | some v => v ≤ budget &&
      (c == r.start || let p := r.before.getD c r.start; (r.steps? p).any fun u => (links.next p).contains c && 0 < cost c && v == u+cost c) &&
      (links.next c).all fun d => cost d == 0 || budget < v+cost d || (r.steps? d).any (· ≤ v+cost d)

private theorem Range.exact_row {r : Range} {links : Links} {cost : Nat → Nat} {budget c v : Nat} (h : r.exact links cost budget = true) (at_ : r.steps? c = some v) :
    v ≤ budget ∧ (c = r.start ∨ ∃ p u, r.steps? p = some u ∧ c ∈ links.next p ∧ 0 < cost c ∧ v = u+cost c) ∧
      ∀ d ∈ links.next c, cost d = 0 ∨ budget < v+cost d ∨ ∃ w, r.steps? d = some w ∧ w ≤ v+cost d := by
  simp only [Range.exact,Bool.and_eq_true] at h
  have inside : c < r.best.size := by
    by_cases lt : c < r.best.size
    · exact lt
    · simp [Range.steps?,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (Nat.le_of_not_lt lt)] at at_
  have row := List.all_eq_true.mp h.2 c (List.mem_range.mpr inside)
  rw [at_] at row
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq,Option.any_eq_true,List.all_eq_true,List.contains_iff_mem] at row
  obtain ⟨⟨le,back⟩,next⟩ := row
  refine ⟨le,back.imp id ?_,fun d mem => ?_⟩
  · rintro ⟨u,hu,⟨mem,pos⟩,eq⟩
    exact ⟨_,u,hu,mem,pos,eq⟩
  · rcases next d mem with (z | b) | ⟨w,hw,lew⟩
    · exact .inl z
    · exact .inr (.inl b)
    · exact .inr (.inr ⟨w,hw,lew⟩)

/-- Each cell of a tested answer has a real way with exactly these steps. -/
theorem Range.exact_real {r : Range} {links : Links} {cost : Nat → Nat} {budget : Nat} (h : r.exact links cost budget = true) {c v : Nat} (at_ : r.steps? c = some v) :
    Way links cost r.start c v ∧ v ≤ budget := by
  induction v using Nat.strongRecOn generalizing c with
  | ind v ih =>
    obtain ⟨le,back,-⟩ := Range.exact_row h at_
    refine ⟨?_,le⟩
    rcases back with rfl | ⟨p,u,hu,mem,pos,rfl⟩
    · have zero : r.steps? r.start = some 0 := by
        simp only [Range.exact,Bool.and_eq_true,beq_iff_eq] at h
        exact h.1
      rw [zero] at at_
      cases at_
      exact .here
    · exact .step (ih u (by omega) hu).1 mem pos

/-- No way within the budget is missing or shorter than the answer. -/
theorem Range.exact_least {r : Range} {links : Links} {cost : Nat → Nat} {budget : Nat} (h : r.exact links cost budget = true) {c n : Nat} (w : Way links cost r.start c n) (le : n ≤ budget) :
    ∃ v, r.steps? c = some v ∧ v ≤ n := by
  induction w with
  | here =>
    simp only [Range.exact,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨0,h.1,Nat.le_refl _⟩
  | step w mem pos ih =>
    obtain ⟨v,hv,lev⟩ := ih (by omega)
    rcases (Range.exact_row h hv).2.2 _ mem with z | b | ⟨u,hu,leu⟩
    · omega
    · omega
    · exact ⟨u,hu,by omega⟩

/-- The fewest steps between all pairs of cells for one kind of unit, in one flat table. It holds zero without a way and otherwise the steps plus one. -/
structure Ways where
  size : Nat
  table : Array Nat
  deriving Repr, Inhabited
def Ways.copy (w : Ways) : Ways := {w with table := #[] ++ w.table}
theorem Ways.copy_eq (w : Ways) : w.copy = w := by simp [Ways.copy]
/-- Ways up to `budget` steps. -/
def ways (links : Links) (cost : Nat → Nat) (budget : Nat) : Ways :=
  ⟨links.size,(List.range links.size).foldl (fun t c => t ++ (range links cost c budget).best) (Array.mkEmpty (links.size*links.size))⟩
def Ways.steps? (w : Ways) (c d : Nat) : Option Nat := if w.size ≤ d then none else match w.table.getD (c*w.size+d) 0 with | 0 => none | n+1 => some n
/-- The steps from `c` to `d`, or `none_` without a way. -/
@[inline] def Ways.stepsOr (w : Ways) (none_ c d : Nat) : Nat := if w.size ≤ d then none_ else match w.table.getD (c*w.size+d) 0 with | 0 => none_ | n+1 => n
/-- The steps from `c` to the nearest of these cells, or `none_`. -/
def Ways.nearest (w : Ways) (none_ : Nat) (l : List Nat) (c : Nat) : Nat := l.foldl (fun n d => min n (w.stepsOr none_ c d)) none_

/-! ## Lines -/

private def between (c d : Nat) : List Nat :=
  let n := match b.shape with | .hex => b.far c d | _ => max (gap (b.x c) (b.x d)) (gap (b.y c) (b.y d))
  (List.range (n-1)).map fun k =>
    let k := k+1
    let mix (p q : Nat) := (2*(p*(n-k)+q*k)+n)/(2*n)
    let y := mix (b.y c) (b.y d)
    match b.shape with
    | .hex => b.at_ ((2*((2*b.x c+b.y c%2)*(n-k)+(2*b.x d+b.y d%2)*k)+2*n-2*n*(y%2))/(4*n)) y
    | _ => b.at_ (mix (b.x c) (b.x d)) y
/-- The cells on the straight line between two cells, without both ends. The order of the ends does not change the cells. A line through a corner takes one of the two cells. -/
def line (c d : Nat) : List Nat := if c ≤ d then b.between c d else b.between d c
/-- No cell between them is `opaque_`. -/
def clear (opaque_ : Nat → Bool) (c d : Nat) : Bool := (b.line c d).all fun q => !opaque_ q

theorem line_comm (c d : Nat) : b.line c d = b.line d c := by
  unfold line
  split <;> split
  · have : c = d := by omega
    rw [this]
  · rfl
  · rfl
  · omega
/-- Whoever sees can be seen. -/
theorem clear_comm (opaque_ : Nat → Bool) (c d : Nat) : b.clear opaque_ c d = b.clear opaque_ d c := by simp [clear,line_comm b c d]

/-- What each cell sees of each other cell. The table holds zero without a line of sight, and otherwise the cover of the target plus one. -/
structure Sight where
  size : Nat
  table : Array Nat
  deriving Repr, Inhabited
/-- The cover that a target on `d` has against somebody on `c`, or `none` without a line of sight. -/
@[inline] def Sight.cover? (s : Sight) (c d : Nat) : Option Nat := if s.size ≤ d then none else match s.table.getD (c*s.size+d) 0 with | 0 => none | n+1 => some n
def Sight.copy (s : Sight) : Sight := {s with table := #[] ++ s.table}
theorem Sight.copy_eq (s : Sight) : s.copy = s := by simp [Sight.copy]
def Sight.sees (s : Sight) (c d : Nat) : Bool := (s.cover? c d).isSome

/-- The cover of `target` against somebody at `from_`: the best cover among the neighbors of the target that stand between them. `cover` gives the cover that a cell gives to its neighbors. A neighbor
counts if its direction is at most as far from the direction of the attacker as the limit says: the square of the cosine is at least `limit`. One half is 45 degrees, so an attack along the diagonal
of a square board meets both sides. Whoever goes around it meets no cover. -/
def shelter (links : Links) (cover : Nat → Nat) (from_ target : Nat) (limit : Nat × Nat := (1,2)) : Nat :=
  let (tx,ty) := b.point target
  let tall : Int := match b.shape with | .hex => 3 | _ => 1
  let toward (c : Nat) : Int × Int := let (x,y) := b.point c; (x-tx,y-ty)
  let dot (p q : Int × Int) : Int := p.1*q.1+tall*p.2*q.2
  let a := toward from_
  (links.next target).foldl (init := 0) fun m c =>
    let k := cover c
    if k ≤ m then m else
    let q := toward c
    let d := dot a q
    if 0 < d && limit.1*(dot a a*dot q q) ≤ limit.2*(d*d) then k else m

/-- Build the table of sight. `sees` tests one pair of cells, and the table uses it in both directions. Cells with `false` in `open_` hold nobody. `most` is the greatest distance. -/
def sight (links : Links) (open_ : Nat → Bool) (sees : Nat → Nat → Bool) (cover : Nat → Nat) (most : Nat) : Sight := Id.run do
  let n := b.size
  let mut table := Array.replicate (n*n) 0
  for c in [0:n] do
    if !open_ c then continue
    for d in [c:n] do
      if open_ d && b.far c d ≤ most && sees c d then
        table := (table.setIfInBounds (c*n+d) (b.shelter links cover c d+1)).setIfInBounds (d*n+c) (b.shelter links cover d c+1)
  return ⟨n,table⟩

/-! ## Threat: where can enemies hit next turn? -/

/-- One enemy for a threat map: the cells on which it can stop next turn, and the cells that it hits from there. -/
structure Danger where
  stops : List Nat
  hits : Nat → Nat → Bool
/-- The enemy with this number hits the cell. -/
def Danger.strikes (e : Danger) (c : Nat) : Bool := e.stops.any fun s => e.hits s c
/-- The cells that at least one enemy can hit in its next turn, exactly for the given stops. Enemies that block each other can hit fewer cells. -/
def threatened (enemies : List Danger) : List Nat := b.cells.filter fun c => enemies.any (·.strikes c)
/-- The enemies that can hit a cell, by their position in the list. -/
def threats (enemies : List Danger) (c : Nat) : List Nat := (enemies.zipIdx.filter fun (e,_) => e.strikes c).map (·.2)

theorem mem_threatened (enemies : List Danger) (c : Nat) : c ∈ b.threatened enemies ↔ c < b.size ∧ ∃ e ∈ enemies, ∃ s ∈ e.stops, e.hits s c = true := by
  simp [threatened,cells,Danger.strikes,List.any_eq_true]

/-! ## Review of a map -/

/-- Cells whose loss cuts the start off from a goal, so one unit can block the whole map there. The start and the goals do not count. Without an entry, each goal has two ways that share no single
cell. A goal that is out of reach from the beginning gives all cells. -/
def chokepoints (links : Links) (cost : Nat → Nat) (start : Nat) (goals : List Nat) : List Nat :=
  let most := links.whole cost
  (List.range links.size).filter fun c => cost c ≠ 0 && c ≠ start && !goals.contains c &&
    let r := range links (fun d => if d = c then 0 else cost d) start most
    goals.any fun g => !r.reaches g
/-- Goals that a unit cannot reach at all. -/
def cutOff (links : Links) (cost : Nat → Nat) (start : Nat) (goals : List Nat) : List Nat :=
  let r := range links cost start (links.whole cost)
  goals.filter fun g => !r.reaches g
/-- Cells of `asked` from which the next cell of `safe` is more than `most` steps away. Use it for ground without cover, for healing places or for exits. -/
def exposed (ways : Ways) (asked safe : List Nat) (most : Nat) : List Nat := asked.filter fun c => most < ways.nearest (most+1) safe c
/-- Cells next to a cell with cover. -/
def covered (links : Links) (cover : Nat → Nat) : List Nat := (List.range links.size).filter fun c => (links.next c).any fun q => 0 < cover q
/-- Cells of `asked` that more than `most` different groups watch. `watchers` gives the group and the test of each guard. A step on such a cell can wake several groups at once. -/
def crowdedView (watchers : List (Nat × (Nat → Bool))) (asked : List Nat) (most : Nat := 1) : List Nat :=
  asked.filter fun c => most < ((watchers.filter fun (_,sees) => sees c).map (·.1)).eraseDups.length

end Board
end Gamelib
