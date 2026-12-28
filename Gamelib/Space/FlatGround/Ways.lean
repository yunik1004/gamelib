import Gamelib.Space.FlatGround

/-! Ways around the walls of a `FlatGround`. `Maze` is a map of squares for one radius of a body. A flood from the goals counts the steps to each square, and a body without a clear line follows the falling numbers.
`Way` keeps such a flood for moving goals: a new one runs only after a goal has entered another square, and only when a body asks for it. `toward` is the short form for one body and one goal.

A body finds each passage that is wider than the body by one square. It can miss a passage that is narrower, so choose small squares for tight rooms. -/

namespace Gamelib.FlatGround

/-- The squares on which the middle of a body with this radius can stand. `links` lists the neighbors of each square that a straight step reaches. A square in a wall has no links. -/
structure Maze where
  radius : Nat
  size : Nat
  wide : Nat
  high : Nat
  x0 : Int
  y0 : Int
  open_ : Array Bool
  links : Array (List Nat)
  deriving Inhabited

/-- A disk with the radius `r` can walk straight from `p` until it is within `touch` of `q`. -/
def meets (s : FlatGround) (p q : Point) (r touch : Nat) : Bool :=
  let (dx,dy) := (p.1-q.1,p.2-q.2)
  if square dx dy ≤ touch*touch then true else let v := scaled dx dy touch; s.sees p (q.1+v.1,q.2+v.2) r

namespace Maze
def place (m : Maze) (c : Nat) : Point := (m.x0+(c%m.wide*m.size : Nat),m.y0+(c/m.wide*m.size : Nat))
/-- The column and the row of the nearest square. -/
def spot (m : Maze) (p : Point) : Nat × Nat :=
  let near := fun (d : Int) (n : Nat) => min (n-1) ((d+(m.size/2 : Nat))/(m.size : Int)).toNat
  (near (p.1-m.x0) m.wide,near (p.2-m.y0) m.high)
def cell (m : Maze) (p : Point) : Nat := let (i,j) := m.spot p; j*m.wide+i

/-- The map of a ground, or nothing without an arena or without room for the body. -/
def build (s : @& FlatGround) (size radius : Nat) : Option Maze := do
  let b ← s.arena
  let w := b.high.1-b.low.1-2*radius
  let h := b.high.2-b.low.2-2*radius
  if size = 0 || w < 0 || h < 0 then none else
  let m : Maze := {radius, size, wide := w.toNat/size+1, high := h.toNat/size+1, x0 := b.low.1+radius, y0 := b.low.2+radius, open_ := #[], links := #[]}
  let open_ := (Array.range (m.wide*m.high)).map fun c => let p := m.place c; s.free p.1 p.2 radius
  let links := (Array.range (m.wide*m.high)).map fun c =>
    if !open_[c]! then [] else
    let i := c%m.wide
    let l := (if 0 < i then [c-1] else []) ++ (if i+1 < m.wide then [c+1] else []) ++ (if m.wide ≤ c then [c-m.wide] else []) ++ (if c+m.wide < m.wide*m.high then [c+m.wide] else [])
    l.filter fun d => open_[d]! && s.sees (m.place c) (m.place d) radius
  some {m with open_, links}

/-- The free squares near a place from which a straight walk ends within `touch` of the place. -/
def around (m : @& Maze) (s : @& FlatGround) (p : Point) (touch : Nat) : Array Nat := Id.run do
  let far := touch+2*m.size
  let (i,j) := m.spot p
  let k := far/m.size+1
  let mut out := #[]
  for y in [j-k:min m.high (j+k+1)] do
    for x in [i-k:min m.wide (i+k+1)] do
      let c := y*m.wide+x
      let q := m.place c
      if m.open_[c]! && square (q.1-p.1) (q.2-p.2) ≤ far*far && s.meets q p m.radius touch then out := out.push c
  return out

/-- Give the count `n` to each new square of the list and put it into the queue. -/
private def spread (n : @& Nat) : @& List Nat → Array Nat → Array Nat → Array Nat × Array Nat
  | [],steps,queue => (steps,queue)
  | d :: l,steps,queue => if steps[d]! = 0 then spread n l (steps.set! d n) (queue.push d) else spread n l steps queue

/-- One more than the steps from each square to the nearest source. Zero marks a square without a way. -/
def flood (m : @& Maze) (sources : Array Nat) : Array Nat := Id.run do
  let mut steps := sources.foldl (fun l c => l.set! c 1) (Array.replicate (m.wide*m.high) 0)
  let mut queue := sources
  for k in [0:m.wide*m.high] do
    let some c := queue[k]? | break
    let n := steps[c]!+1
    (steps,queue) := spread n m.links[c]! steps queue
  return steps

/-- The room that a body wants beside a long straight walk. A body that only just fits past a corner would turn around after the first small error of its step. -/
def margin (m : Maze) : Nat := m.radius+m.size/4
/-- The next place on the way of a body at `p`: the farthest one of some squares ahead that a straight walk reaches. Nothing without a way, or if the body stands on a source. -/
def steer (m : @& Maze) (s : @& FlatGround) (steps : @& Array Nat) (p : Point) : Option Point := Id.run do
  let (i,j) := m.spot p
  let mut best : Option Nat := none
  for y in [j-1:min m.high (j+2)] do
    for x in [i-1:min m.wide (i+2)] do
      let c := y*m.wide+x
      let n := steps[c]!
      if n != 0 && (best.all fun b => n < steps[b]!) && s.sees p (m.place c) m.radius then best := some c
  let some c := best | return none
  if steps[c]! = 1 && m.place c == p then return none
  let mut at_ := c
  let mut goal := c
  for _ in [0:10] do
    let some d := m.links[at_]!.find? fun d => steps[d]!+1 = steps[at_]! | break
    if !s.sees p (m.place d) m.margin then break
    at_ := d
    goal := d
  return some (m.place goal)
end Maze

/-- The map for one radius with the flood from the goals. `goals` holds the squares from which the flood started. A map with `chases = false` serves only computer players. -/
structure Way where
  maze : Maze
  chases : Bool := true
  goals : List Nat := []
  /-- The flood. It runs when the first body asks for it. -/
  steps : Thunk (Array Nat) := Thunk.pure #[]
  deriving Inhabited

/-- Start the flood again if a goal has another square. `goals` holds the place and the radius of each one. -/
def Way.follow (f : Way) (s : @& FlatGround) (goals : @& List (Point × Nat)) : Way :=
  if !f.chases then f else
  let now := goals.map fun h => f.maze.cell h.1
  if now == f.goals then f else
  let m := f.maze
  {f with goals := now, steps := Thunk.mk fun _ => m.flood (goals.foldl (init := #[]) fun l (p,r) => l ++ (m.around s p (m.radius+r)).filter (!l.contains ·))}

/-- The place to which a body with this radius walks to get from `p` to `q`: `q` itself in a clear line, the next place of a way, or `q` without a map or a way. -/
def toward (maps : @& Array Way) (s : @& FlatGround) (radius : Nat) (p q : Point) : Point :=
  if maps.isEmpty then q else
  -- The map of the smallest body that is not smaller, or else the one of the greatest body.
  let fit := maps.foldl (init := (none : Option Maze)) fun best f => match best with
    | none => some f.maze
    | some m => if radius ≤ f.maze.radius then (if m.radius < radius || f.maze.radius < m.radius then some f.maze else best) else if m.radius < f.maze.radius && m.radius < radius then some f.maze else best
  match fit with
  | none => q
  | some m => if s.meets p q (max radius m.radius+m.size/4) radius then q else (m.steer s (m.flood (m.around s q radius)) p).getD q

end Gamelib.FlatGround
