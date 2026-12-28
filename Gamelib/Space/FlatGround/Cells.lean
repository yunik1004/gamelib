import Gamelib.Space.FlatGround

/-! Ways for many bodies on a large ground, on a map of cells that are open or closed. A body counts as a point, a way can go along a diagonal, and one map of distances serves all bodies with the same goal.
`Warfront` uses it. For bodies with a radius in tight rooms, use `FlatGround.Maze`.

`jostle` moves the bodies of a crowd apart: some stand firm, and some pass through others. -/

namespace Gamelib.FlatGround

/-- A ground of `wide` by `deep` units from the place zero. `cell` is the size of a cell. `rocky` tells that some cell is closed. -/
structure Cells where
  wide : Nat
  deep : Nat
  cell : Nat := 100
  blocked : Array Bool := #[]
  rocky : Bool := false
  /-- The steps from each cell, made by `build`. They save time only. -/
  links : Array (List (Nat × Nat)) := #[]
  deriving Repr, DecidableEq, Inhabited

namespace Cells
variable (g : Cells)
def across : Nat := max 1 ((g.wide+g.cell-1)/(max 1 g.cell))
def down : Nat := max 1 ((g.deep+g.cell-1)/(max 1 g.cell))
/-- The steps from a cell: the next cells with their costs, five for a straight step and seven for a diagonal one. A diagonal step needs both cells beside it. -/
def around (i : Nat) : List (Nat × Nat) :=
  let (n,m) := (g.across,g.down)
  let (x,y) := (i%n,i/n)
  let ok (x y : Nat) := !g.blocked.getD (y*n+x) true
  let l := 0 < x && ok (x-1) y
  let r := x+1 < n && ok (x+1) y
  let u := 0 < y && ok x (y-1)
  let d := y+1 < m && ok x (y+1)
  (if l then [(i-1,5)] else []) ++ (if r then [(i+1,5)] else []) ++ (if u then [(i-n,5)] else []) ++ (if d then [(i+n,5)] else []) ++
  (if l && u && ok (x-1) (y-1) then [(i-n-1,7)] else []) ++ (if r && u && ok (x+1) (y-1) then [(i-n+1,7)] else []) ++
  (if l && d && ok (x-1) (y+1) then [(i+n-1,7)] else []) ++ if r && d && ok (x+1) (y+1) then [(i+n+1,7)] else []

/-- The cells of a ground with rocks. A rock has a corner, a width and a depth, and it closes each cell that it touches. -/
def build (wide deep : Nat) (rocks : List (Int × Int × Nat × Nat)) (cell : Nat := 100) : Cells :=
  let g : Cells := {wide,deep,cell}
  let c : Int := max 1 cell
  let blocked := (Array.range (g.across*g.down)).map fun i =>
    let (x,y) : Int × Int := ((i%g.across : Nat)*c,(i/g.across : Nat)*c)
    rocks.any fun (a,b,w,d) => a < x+c && x < a+w && b < y+c && y < b+d
  let g := {g with blocked,rocky := blocked.any id}
  if g.rocky then {g with links := (Array.range blocked.size).map g.around} else g
/-- `around`, from the table if there is one. -/
@[inline] private def steps (i : Nat) : List (Nat × Nat) := match g.links[i]? with | some l => l | none => g.around i
def inside (p : Point) : Bool := 0 ≤ p.1 && 0 ≤ p.2 && p.1 ≤ g.wide && p.2 ≤ g.deep
def cellOf (p : Point) : Nat :=
  let c := max 1 g.cell
  min (p.2.toNat/c) (g.down-1)*g.across+min (p.1.toNat/c) (g.across-1)
def middle (i : Nat) : Point := let c := max 1 g.cell; ((i%g.across)*c+c/2,(i/g.across)*c+c/2)
/-- A walker can stand here. -/
def open_ (p : Point) : Bool := g.inside p && !(g.rocky && g.blocked.getD (g.cellOf p) true)
/-- No map of distances yet. Keep it in the state, because `steer` fills it. -/
def maps : Array (Option (Array Nat)) := if g.rocky then .replicate (g.across*g.down) none else #[]

/-- The points of a line from the number `i` on are open. This loop runs for each walker, so it makes no object. -/
private def opens (blocked : @& Array Bool) (c across down : @& Nat) (wide deep x y dx dy n : @& Int) : Nat → Int → Bool
  | 0,_ => true
  | k+1,i =>
    let px := x+(dx*i).tdiv n
    let py := y+(dy*i).tdiv n
    if px < 0 || py < 0 || wide < px || deep < py then false else
    if blocked.getD (min (py.toNat/c) (down-1)*across+min (px.toNat/c) (across-1)) true then false else
    opens blocked c across down wide deep x y dx dy n k (i+1)
/-- No closed cell lies on the line. The test looks twice for each cell of the line. -/
def clear (a b : Point) : Bool :=
  if !g.rocky then true else
  let n := 2*a.far b/(max 1 g.cell)+1
  opens g.blocked (max 1 g.cell) g.across g.down g.wide g.deep a.1 a.2 (b.1-a.1) (b.2-a.2) n n 1

/-- A cost above all real ones: the cell has no way to the goal. -/
def nowhere : Nat := 10^9

/-- The costs of the shortest ways from all cells to one cell. -/
def distances (goal : Nat) : Array Nat := Id.run do
  let mut cost := Array.replicate (g.across*g.down) nowhere
  if goal ≥ cost.size then return cost
  cost := cost.set! goal 0
  -- The cells of each cost wait in one of eight lists, because no step costs more than seven. So each cell is final when its turn comes.
  let mut wait : Array (List Nat) := .replicate 8 []
  wait := wait.set! 0 [goal]
  let mut left := 1
  for c in [0:7*cost.size+1] do
    if left = 0 then break
    let now := wait.getD (c%8) []
    if now.isEmpty then continue
    wait := wait.set! (c%8) []
    for i in now do
      left := left-1
      if cost.getD i nowhere != c then continue
      for (j,s) in g.steps i do
        if c+s < cost.getD j nowhere then
          cost := cost.set! j (c+s)
          wait := wait.modify ((c+s)%8) (j :: ·)
          left := left+1
  return cost

/-- The next place on the way from `a` to `b`, or `none` if there is no way. The distances to each goal are kept for later. A walker goes straight to the farthest place of its way that it can reach on a line. -/
def steer (maps : Array (Option (Array Nat))) (a b : Point) : Option Point × Array (Option (Array Nat)) := Id.run do
  if g.clear a b then return (some b,maps)
  let goal := g.cellOf b
  let mut maps := maps
  if (maps.getD goal none).isNone then maps := maps.setIfInBounds goal (some (g.distances goal))
  let some cost := maps.getD goal none | return (none,maps)
  let mut here := g.cellOf a
  let mut best : Option Point := none
  if nowhere ≤ cost.getD here nowhere then
    -- A body that a push has moved into a closed cell leaves it to the best cell beside it.
    return (none,maps)
  for _ in [0:12] do
    let c := cost.getD here nowhere
    let step := (g.steps here).foldl (fun (best : Option (Nat × Nat)) (j,s) => let v := cost.getD j nowhere+s; if best.all (v < ·.2) then some (j,v) else best) none
    match step with
    | some (j,v) =>
      if c < v then break
      let p := g.middle j
      if best.isSome && !g.clear a p then break
      best := some p
      here := j
    | none => break
  return (best,maps)
end Cells

/-! ## Crowds -/

/-- The first body from `b` on that overlaps a disk at `x` and `y`. This loop runs for all pairs, so it makes no object. -/
private def touching (xs ys : @& Array Int) (rs : @& Array Nat) (x y : @& Int) (radius : @& Nat) : Nat → Nat → Nat
  | 0,b => b
  | n+1,b =>
    let r := radius+rs[b]!
    let dx := (xs[b]!-x).natAbs
    if r ≤ dx then touching xs ys rs x y radius n (b+1) else
    let dy := (ys[b]!-y).natAbs
    if r ≤ dy || r*r ≤ dx*dx+dy*dy then touching xs ys rs x y radius n (b+1) else b

/-- The moves that take `n` bodies apart, each pair by half of its overlap, and a little to the side, so a walker passes a body in its way. A body that stands `firm` leaves the whole way to the other one. `meets i j` tells that two bodies cannot stand in one place.
`side i j` chooses the side. Let it change between the pairs, or one half of the field has an advantage. A body that is `alone` meets nobody, and a list of such bodies saves time. The answer is empty if nobody overlaps. -/
@[specialize] def jostle (n : Nat) (at_ : Nat → Point) (radius : Nat → Nat) (firm : Nat → Bool) (meets side : Nat → Nat → Bool) (alone : Nat → Bool := fun _ => false) : Array Point := Id.run do
  let l := (Array.range n).filter (!alone ·)
  let xs := l.map fun i => (at_ i).1
  let ys := l.map fun i => (at_ i).2
  let rs := l.map radius
  let mut shift : Array Point := .replicate n (0,0)
  let mut any := false
  for a in [0:l.size] do
    let i := l[a]!
    let (x,y,ra) := (xs[a]!,ys[a]!,rs[a]!)
    let mut b := a+1
    for _ in [a+1:l.size] do
      b := touching xs ys rs x y ra (l.size-b) b
      if l.size ≤ b then break
      let (j,dx,dy,r) := (l[b]!,xs[b]!-x,ys[b]!-y,ra+rs[b]!)
      b := b+1
      if !meets i j then continue
      let (fa,fb) := (firm i,firm j)
      if fa && fb then continue
      let d := length dx dy
      let over := (r-d+1)/2*(if fa || fb then 2 else 1)
      let (px,py) : Point := if d = 0 then ((if i%2 = 0 then (over : Int) else 0),(if i%2 = 0 then 0 else (over : Int))) else ((dx*over).tdiv d,(dy*over).tdiv d)
      let (px,py) : Point := if side i j then (px-py.tdiv 2,py+px.tdiv 2) else (px+py.tdiv 2,py-px.tdiv 2)
      any := true
      if !fa then shift := shift.modify i fun (x,y) => (x-px,y-py)
      if !fb then shift := shift.modify j fun (x,y) => (x+px,y+py)
  return if any then shift else #[]

end Gamelib.FlatGround
