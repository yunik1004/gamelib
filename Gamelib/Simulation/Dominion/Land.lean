import Gamelib.Simulation.Dominion.Basic

/-! Random maps for `Dominion`: land and water from two smooth fields of chance, rivers from the hills to the sea, starts far from each other, and finds. A map with unequal starts is never returned.

Two starts are equal if the cells around them are worth about the same and if the same finds lie near them. The map does not compare the room for later towns. Measure the wins of each seat for
this. -/

namespace Gamelib.Dominion
open Lab (Dice)

/-- A field of chance over the cells, made smooth and spread evenly over the numbers from 0 to 999. -/
def field (g : Grid) (base : Nat → Int) (rough : Nat) (dice : Dice) : Array Nat × Dice := Id.run do
  let n := g.size
  let mut d := dice
  let mut a : Array Int := #[]
  for _ in [0:n] do
    let (x,d') := d.roll (rough+1)
    d := d'
    a := a.push (x : Int)
  for _ in [0:2] do
    let old := a
    a := (Array.range n).map fun c =>
      let (sum,count) := (g.near.getD c #[]).foldl (init := ((2*old.getD c 0,2) : Int × Int)) fun (s,k) e => if e < n then (s+old.getD e 0,k+1) else (s,k)
      sum/count
  let rows := ((Array.range n).map fun c => (3*a.getD c 0+base c,c)).qsort fun x y => x.1 < y.1 || (x.1 = y.1 && x.2 < y.2)
  let mut out := Array.replicate n 0
  for h : i in [0:rows.size] do out := out.setIfInBounds rows[i].2 (1000*i/n)
  return (out,d)

/-- The steps from each cell to the nearest cell of `from_`, over cells that are `open_`. The number of all cells means that there is no way. -/
def steps (g : Grid) (from_ : Array Nat) (open_ : Nat → Bool) : Array Nat := Id.run do
  let n := g.size
  let mut out := Array.replicate n n
  let mut line := from_
  for c in from_ do out := out.setIfInBounds c 0
  let mut i := 0
  for _ in [0:n] do
    if i ≥ line.size then break
    let c := line.getD i 0
    i := i+1
    for e in g.near.getD c #[] do
      if e < n && out.getD e 0 = n && open_ e then
        out := out.setIfInBounds e (out.getD c 0+1)
        line := line.push e
  return out

/-- Up to `count` cells. The first one is chosen by chance, and each other one is the farthest from those before it, at least `apart` steps away. -/
def scatter (far : Nat → Nat → Nat) (cells : Array Nat) (count apart : Nat) (dice : Dice) : Array Nat × Dice := Id.run do
  if cells.isEmpty then return (#[],dice)
  let (k,d) := dice.roll cells.size
  let mut out := #[cells.getD k 0]
  for _ in [1:count] do
    let (c,x) := cells.foldl (init := (0,0)) fun (best,x) c => let y := out.foldl (init := 10000) fun m o => min m (far o c); if x < y then (c,y) else (best,x)
    if x < apart then break
    out := out.push c
  return (out,d)

namespace Book
variable (b : Book)
/-- What a power without technologies gets from the cells around a start. -/
def worth (l : Land) (taste : Gain) (c : Nat) : Int :=
  let w : World := {land := l,powers := #[],bonds := #[],owner := #[],at_ := #[],site := #[],wonders := #[]}
  (b.disc 2 c).foldl (init := 0) fun s e => s+(b.yield w {} e).dot taste
end Book

/-- One map from a seed, or nothing if a rule does not hold: all starts lie on the same land or water without a wall between them, each start and each river has its place, and the starts are
worth about the same. -/
def Shape.make? (s : Shape) (b : Book) (seed : Nat) : Option Land := Id.run do
  let g := b.grid
  let n := g.size
  let (high,d) := field g (fun c => s.base (c%g.width) (c/g.width)) s.rough (.ofSeed seed)
  let (wet,d) := field g (fun _ => 0) 1000 d
  let mut d := d
  let names := (b.terrains.map (·.name))
  let terrain := (Array.range n).map fun c => (names.findIdx? (· == s.ground (high.getD c 0) (wet.getD c 0))).getD 0
  let ground (c : Nat) : Terrain := b.terrains.getD (terrain.getD c 0) default
  let land (c : Nat) : Bool := c < n && !(ground c).water
  let sea := (Array.range n).filter fun c => (ground c).water
  let inland := steps g sea fun c => !(ground c).water
  let coast := (Array.range n).filter fun c => land c && inland.getD c 0 = 1 && (ground c).home && !(ground c).shut
  -- The mouths are spread over the coast. The starts are mouths too, if there are enough.
  let (mouths,d') := scatter b.far coast s.rivers 3 d
  d := d'
  if mouths.size < s.rivers then return none
  let mut river := Array.replicate n 0
  let mut wetted : Array Nat := #[]
  for m in mouths do
    -- The river runs up the land. It lies on the left bank of each of its cells.
    let mut c := m
    let mut last := ((g.near.getD m #[]).findIdx? fun e => e < n && !land e).getD 0
    for _ in [0:s.length] do
      wetted := wetted.push c
      let ups := (List.range 6).filter fun k => let e := (g.near.getD c #[]).getD k n; land e && !wetted.contains e && inland.getD c 0 ≤ inland.getD e 0
      let some k := ups.foldl (init := (none : Option Nat)) fun best k => let v (k : Nat) := high.getD ((g.near.getD c #[]).getD k n) 0; if best.all fun j => v j < v k then some k else best | break
      for j in [1:(k+6-last)%6] do
        let side := (last+j)%6
        let e := (g.near.getD c #[]).getD side n
        if land e then
          river := river.modify c (· ||| (1 <<< side))
          river := river.modify e (· ||| (1 <<< ((side+3)%6)))
      -- A mouth without a bank gets one, so each town at a mouth has its river.
      if c = m && river.getD c 0 = 0 then river := river.modify c (· ||| (1 <<< k)) |>.modify ((g.near.getD c #[]).getD k n) (· ||| (1 <<< ((k+3)%6)))
      c := (g.near.getD c #[]).getD k n
      last := (k+3)%6
  let (starts,d') := scatter b.far (if mouths.size < b.seats then coast else mouths) b.seats s.apart d
  d := d'
  if starts.size < b.seats then return none
  -- Everybody can reach everybody, at least with ships.
  let ways := steps g #[starts.getD 0 0] fun c => !(ground c).shut
  if starts.any fun c => ways.getD c n = n then return none
  let mut find_ := Array.replicate n 0
  for h : r in [0:b.resources.size] do
    let x := b.resources[r]
    let fits (f : Array Nat) (c : Nat) : Bool := f.getD c 0 = 0 && !starts.contains c && x.on.contains (ground c).name
    for c in starts do
      let places := (b.disc 3 c).filter fun e => fits find_ e
      let mut places := places
      for _ in [0:x.near] do
        -- The first rings are worth more, so all finds near a start lie within two steps if they can.
        let close := places.filter fun e => b.far c e ≤ 2
        let l := if close.isEmpty then places else close
        if l.isEmpty then return none
        let (k,d') := d.roll l.size
        d := d'
        let e := l.getD k 0
        find_ := find_.setIfInBounds e (r+1)
        places := places.filter (· != e)
    let mut rest := (Array.range n).filter fun e => fits find_ e && starts.all fun c => 3 < b.far c e
    for _ in [0:x.far] do
      if rest.isEmpty then break
      let (k,d') := d.roll rest.size
      d := d'
      let e := rest.getD k 0
      find_ := find_.setIfInBounds e (r+1)
      rest := rest.filter (· != e)
  -- Each seat gets a start by chance.
  let mut order := starts
  for i in [0:order.size] do
    let (k,d') := d.roll (order.size-i)
    d := d'
    order := order.swapIfInBounds i (i+k)
  let l : Land := {terrain,find_,river,mouths,starts := order,seed}
  let values := starts.map (b.worth l s.taste)
  let (low,top) := values.foldl (init := (values.getD 0 0,values.getD 0 0)) fun (a,z) v => (min a v,max z v)
  return if (top-low)*100 ≤ s.spread*top then some l else none

/-- Try up to `tries` seeds, and take the first map. The seeds of two games differ by more than the tries, so no two games share a map. -/
def Shape.first? (s : Shape) (b : Book) (seed : Nat) (tries : Nat := 200) : Option Land := (List.range tries).findSome? fun k => s.make? b (1000*seed+k)

end Gamelib.Dominion
