import Gamelib.Simulation.BlockWorld.Tick

/-! The cheapest way of the player through a world of blocks, with walking, steps, jumps, falls, digging and stairs of own blocks. Costs are ticks.

The search reads only what the player knows: a cell that nobody has seen counts as the block of its layer, or as `guess` ticks of work if something else is there.
So a way can fail, and the player must ask again.
The search looks first at cells near its aim. With a large `greed`, it is faster and the way can be longer than the best one. -/

namespace Gamelib.BlockWorld

/-! ## A queue with the smallest key first -/

private def pushHeap (h : Array Nat) (x : Nat) : Array Nat := Id.run do
  let mut h := h.push x
  let mut i := h.size-1
  while 0 < i do
    let p := (i-1)/2
    if get h i < get h p then
      h := h.swapIfInBounds i p
      i := p
    else break
  return h
private def popHeap (h : Array Nat) : Nat × Array Nat := Id.run do
  let top := get h 0
  let last := get h (h.size-1)
  let mut h := h.pop
  if h.isEmpty then return (top,h)
  h := h.setIfInBounds 0 last
  let mut i := 0
  let n := h.size
  while 2*i+1 < n do
    let a := 2*i+1
    let c := if a+1 < n && get h (a+1) < get h a then a+1 else a
    if get h c < get h i then
      h := h.swapIfInBounds i c
      i := c
    else break
  return (top,h)

/-- Memory for searches. The arrays have one number for each cell, and `mark` tells which numbers belong to the present search. -/
structure Scratch where
  cost : Array Nat := #[]
  came : Array Nat := #[]
  mark : Nat := 1
  deriving Inhabited

/-- What a search needs to know about the player: the ticks to dig each kind of block, and whether the player has blocks to stand on. -/
structure Walker where
  work : Array Nat
  stairs : Bool
  guess : Nat := 10
  greed : Nat := 1
  /-- The most cells that a search opens. -/
  most : Nat := 6000
  /-- The most cells that the walker falls on purpose. -/
  drop : Nat := 3
  /-- The extra price for a dig beside a known fluid that hurts, and for a dig straight down into the unknown. -/
  care : Nat := 0
  /-- Cells in which the walker puts no block for stairs, and through which the walker digs only if no other way is near. -/
  keep : List Nat := []
  /-- Cells that the walker does not enter, because a step to them was not possible. -/
  bad : Array Nat := #[]
  deriving Inhabited

@[inline] private def solidKind (g : Game) (k : Nat) : Bool := g.isSolid k
/-- The cost of a block that nobody can dig. -/
def never : Nat := 100000
def World.walker (g : Game) (w : World) (stairs : Bool) : Walker :=
  {stairs, drop := g.rules.safe, work := (Array.range g.blocks.size).map fun k => if g.isSolid k then (World.digTicks g w.bag k).getD never else 0}

/-- The cheapest known way from the player to a cell with `goal`, without the first cell. `aim` pulls the search. `none` means that the search found no way within its limit. -/
def World.route (g : Game) (w : World) (me : Walker) (s : Scratch) (aim : Option Nat) (goal : Nat → Bool) : Option (List Nat) × Scratch := Id.run do
  let grid := w.grid
  let u := grid.up
  let size := grid.cells.size
  let mark := s.mark
  let mut cost := if s.cost.size = size then s.cost else .replicate size 0
  let mut came := if s.came.size = size then s.came else .replicate size 0
  let mark := if cost.size = s.cost.size then mark else 1
  let left (c : Nat) : Nat := match aim with | some a => me.greed*grid.far c a | none => 0
  -- The price of a free cell. A solid cell needs work, and a seen cell with a bad block is avoided.
  let hot (i : Nat) : Bool := let k := grid.kind i; k ≠ air && !g.isSolid k && w.seen.getD i false && 0 < (g.block k).harm
  let first := me.keep.foldl min size
  let last := me.keep.foldl max 0
  let kept (i : Nat) : Bool := first ≤ i && i ≤ last && me.keep.contains i
  let price (i : Nat) : Nat :=
    let k := grid.kind i
    if solidKind g k && kept i then 200+get me.work k else
    if 0 < me.care && solidKind g k && (hot (i+1) || hot (i-1) || hot (i+grid.wide) || hot (i-grid.wide) || hot (i+u)) then me.care+get me.work k else
    if w.seen.getD i false then (if k = air then 0 else let b := g.block k; get me.work k+(if b.fluid.isSome then 2 else 0)+b.harm*20)
    else if g.common.getD k false && k ≠ air then get me.work k else if k = rim then never else me.guess
  let solid (i : Nat) : Bool := if w.seen.getD i false then w.solid g i else true
  let mut heap := #[left w.at_*size+w.at_]
  cost := cost.setIfInBounds w.at_ mark
  came := came.setIfInBounds w.at_ w.at_
  let mut opened := 0
  let mut top := 0
  let mut found : Option Nat := none
  while !heap.isEmpty && opened < me.most do
    let (x,h) := popHeap heap
    heap := h
    let c := x%size
    let paid := get cost c-mark
    if paid+left c < x/size then continue
    opened := opened+1
    top := max top paid
    if goal c then
      found := some c
      break
    -- A move is its price times the size of the grid, plus its cell.
    let mut moves : Array Nat := .emptyWithCapacity 16
    let head := price (c+2*u)
    for d in [0:4] do
      let t := grid.next c d
      let chest := price (t+u)
      let body := price t+chest
      if body < never then
        if solid (t-u) || (g.block (grid.kind t)).fluid.isSome then
          moves := moves.push (t+size*(1+body))
          -- A stair down shows its floor before the step.
          let below := price (t-u)
          if solid (t-u) && below < never then moves := moves.push (t-u+size*(2+body+below))
        else
          let mut f := t-u
          let mut n := 1
          while n ≤ me.drop+2 && !solid (f-u) && !(g.block (grid.kind f)).fluid.isSome do
            f := f-u
            n := n+1
          let wet := (g.block (grid.kind f)).fluid.isSome
          if n ≤ me.drop+2 || wet then moves := moves.push (f+size*(1+n+body+(if wet then 0 else (n-me.drop)*40)+(g.block (grid.kind f)).harm*20+(g.block (grid.kind (f-u))).harm*20))
          let t2 := grid.next t d
          if g.rules.leap && body = 0 && head = 0 && grid.kind t ≠ rim && !solid t2 && !solid (t2+u) && solid (t2-u) then moves := moves.push (t2+size*3)
      if solid t && grid.kind t ≠ rim then
        let step := head+chest+price (t+2*u)
        if step < never then moves := moves.push (t+u+size*(2+step))
    if solid (c-u) then
      let p := price (c-u)
      if p < never then moves := moves.push (c-u+size*(1+p+if solid (c-2*u) && w.seen.getD (c-2*u) false then 0 else me.care/2))
    else moves := moves.push (c-u+size)
    let here := g.block (grid.kind c)
    if head < never then
      if here.fluid.isSome && (g.block (grid.kind (c+u))).fluid.isSome then moves := moves.push (c+u+size*(1+head))
      else if me.stairs && (here.fluid.isNone || solid (c-u)) && !me.keep.contains c then moves := moves.push (c+u+size*(4+head))
    for move in moves do
      let n := move%size
      let p := move/size
      let total := mark+paid+p
      if (get cost n < mark || total < get cost n) && !me.bad.contains n then
        cost := cost.setIfInBounds n total
        came := came.setIfInBounds n c
        heap := pushHeap heap ((paid+p+left n)*size+n)
  -- Old numbers must be smaller than the next mark.
  let s : Scratch := {cost, came, mark := mark+top+4*never}
  let some goal := found | return (none,s)
  let mut path := []
  let mut c := goal
  while c ≠ w.at_ do
    path := c :: path
    c := get s.came c
  return (some path,s)

/-- The next order on the way to the neighbor cell `n`: dig what is in the way, then go. `none` means that the way is wrong, so ask for a new one. `filler` is the block for stairs. -/
def World.toward (g : Game) (w : World) (n : Nat) (filler : Option Nat) : Option Order := Id.run do
  let grid := w.grid
  let u := grid.up
  let c := w.at_
  let clear (l : List Nat) (then_ : Order) : Option Order := match l.find? (w.solid g) with
    | some i => if (g.block (grid.kind i)).hard.isNone then none else some (.dig i)
    | none => some then_
  let here := g.block (grid.kind c)
  if n = c+u then
    if here.fluid.isSome && (g.block (grid.kind n)).fluid.isSome then return clear [c+2*u] .climb
    if !w.solid g (c-u) then return none
    if !w.isOpen g c then return some (.dig c)
    return filler.bind fun x => clear [c+2*u] (.pillar x)
  if n = c-u then return if w.solid g n then clear [n] .wait else some .sink
  for d in [0:4] do
    let t := grid.next c d
    if n = grid.next t d then return some (.leap d)
    if n = t+u then return if w.solid g t then clear [c+2*u,n,n+u] (.go d) else none
    if n % u = t % u && n ≤ t then
      match clear ((t+u) :: (List.range (min 3 (t/u-n/u)+1)).map (t-·*u)) (.go d) with
      | some (.go d) =>
        -- Look down before the step.
        let mut f := t
        let mut k := 0
        while k ≤ g.rules.safe+3 && !w.holds g f do
          f := f-u
          k := k+1
        let floor := w.grid.kind (f-u)
        return if g.rules.safe+2 < k || (0 < k && 0 < (g.block (w.grid.kind f)).harm+(g.block floor).harm) then none else some (.go d)
      | o => return o
  return none

end Gamelib.BlockWorld
