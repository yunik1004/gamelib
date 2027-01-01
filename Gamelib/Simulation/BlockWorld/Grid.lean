import Gamelib.Simulation.Supply

/-! The ground of a world of blocks: a box of cells with one kind of block in each one, the strength of fluids, and light from the sky and from lamps.

A cell is a number: `x + wide*(y + deep*z)`, with `z` upward. The outer cells of the box are its rim. Nobody can dig, enter or see through the rim, so a neighbor of an inner cell always exists.
Kind 0 is open air, and kind 1 is the rim.
All data lie in flat arrays. A change of one block writes one number, and the light changes only around it.

`put_count` and `shift_count` hold for every grid and every kind: a change of one cell takes one block away and brings one, and a block that falls is neither lost nor doubled. -/

namespace Gamelib.BlockWorld
open Supply (get)

/-- The size of a world and what is in its cells. `level` holds the strength of a fluid, and zero in all other cells. `sky` and `lamp` hold light from 0 to 15.
The light of the sky is that of the day. -/
structure Grid where
  wide : Nat
  deep : Nat
  high : Nat
  cells : Array Nat
  level : Array Nat := .replicate cells.size 0
  sky : Array Nat := .replicate cells.size 0
  lamp : Array Nat := .replicate cells.size 0
  deriving Repr, Inhabited

/-- What light needs to know about each kind of block. `dims` is the light that a block takes away. Fifteen or more is opaque. -/
structure Optics where
  dims : Array Nat
  glow : Array Nat
  deriving Repr, Inhabited

def air : Nat := 0
def rim : Nat := 1
/-- The highest light. -/
def bright : Nat := 15

namespace Grid
variable (g : Grid)

/-- The step from a cell to the one above it. -/
@[inline] def up : Nat := g.wide*g.deep
@[inline] def cell (x y z : Nat) : Nat := x+g.wide*(y+g.deep*z)
def spot (i : Nat) : Nat × Nat × Nat := (i%g.wide,i/g.wide%g.deep,i/g.up)
@[inline] def kind (i : Nat) : Nat := g.cells.getD i rim
/-- The four sides 0 to 3, up 4 and down 5. -/
@[inline] def next (i dir : Nat) : Nat := match dir with
  | 0 => i+1 | 1 => i-1 | 2 => i+g.wide | 3 => i-g.wide | 4 => i+g.up | _ => i-g.up
def onRim (i : Nat) : Bool := let (x,y,z) := g.spot i; x = 0 || y = 0 || z = 0 || g.wide ≤ x+1 || g.deep ≤ y+1 || g.high ≤ z+1
/-- Steps along the three axes. -/
def far (a b : Nat) : Nat := let (x,y,z) := g.spot a; let (u,v,w) := g.spot b; ((x : Int)-u).natAbs+((y : Int)-v).natAbs+((z : Int)-w).natAbs
/-- The cell with an offset, if it is no part of the rim. -/
def offset? (i : Nat) (d : Int × Int × Int) : Option Nat :=
  let (x,y,z) := g.spot i
  let (a,b,c) := ((x : Int)+d.1,(y : Int)+d.2.1,(z : Int)+d.2.2)
  if 0 < a && 0 < b && 0 < c && a+1 < g.wide && b+1 < g.deep && c+1 < g.high then some (g.cell a.toNat b.toNat c.toNat) else none

/-- A box of air in a rim. -/
def empty (wide deep high : Nat) : Grid := Id.run do
  let mut cells := Array.replicate (wide*deep*high) air
  for z in [0:high] do
    for y in [0:deep] do
      for x in [0:wide] do
        if x = 0 || y = 0 || z = 0 || x+1 = wide || y+1 = deep || z+1 = high then cells := cells.setIfInBounds (x+wide*(y+deep*z)) rim
  return {wide,deep,high,cells}

/-- Change one cell. `strength` counts for fluids only. The light needs `relight` after it. -/
def put (i k : Nat) (strength : Nat := 0) : Grid := {g with cells := g.cells.setIfInBounds i k, level := g.level.setIfInBounds i strength}
/-- Move the block of cell `i` to cell `j`, and leave air behind. What was in `j` is gone, so ask before that `j` is open. -/
def shift (i j : Nat) : Grid := (g.put j (g.kind i)).put i air
def count (k : Nat) : Nat := g.cells.count k

theorem put_size (i k strength : Nat) : (g.put i k strength).cells.size = g.cells.size := by simp [put]

/-- A change of one cell takes the old block away and brings the new one. Nothing else changes. -/
theorem put_count {i : Nat} (h : i < g.cells.size) (k strength b : Nat) :
    (g.put i k strength).count b + (if g.kind i = b then 1 else 0) = g.count b + if k = b then 1 else 0 := by
  have pos : g.cells[i] = b → 0 < g.cells.count b := fun e => Array.count_pos_iff.mpr (e ▸ Array.getElem_mem h)
  simp only [put,count,kind,Array.setIfInBounds,h,↓reduceDIte,Array.count_set,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem h,Option.getD_some,beq_iff_eq]
  by_cases e : g.cells[i] = b
  · have := pos e
    by_cases f : k = b <;> simp [e,f] <;> omega
  · by_cases f : k = b <;> simp [e,f]

/-- A block that moves is neither lost nor doubled: for each kind but air and the block that it replaces, the count stays. -/
theorem shift_count {i j : Nat} (hi : i < g.cells.size) (hj : j < g.cells.size) (ne : i ≠ j) {b : Nat} (solid : b ≠ air) (other : g.kind j ≠ b) :
    (g.shift i j).count b = g.count b := by
  have first := g.put_count hj (g.kind i) 0 b
  have size : i < (g.put j (g.kind i)).cells.size := by rw [put_size]; exact hi
  have second := (g.put j (g.kind i)).put_count size air 0 b
  have same : (g.put j (g.kind i)).kind i = g.kind i := by
    simp only [put,kind,Array.setIfInBounds,hj,↓reduceDIte,Array.getD_eq_getD_getElem?,Array.getElem?_set_ne hj (Ne.symm ne)]
  rw [same] at second
  simp only [other,ite_false,Ne.symm solid] at first second
  simp only [shift]
  omega

/-! ## Light -/

/-- The light that a cell has by itself: the glow of its block, or the sky over the highest cells. -/
@[inline] private def source (o : Optics) (sun : Bool) (i : Nat) : Nat :=
  if sun then (if i/g.up+2 = g.high then bright-get o.dims (g.kind i) else 0) else get o.glow (g.kind i)
/-- What is lost on the way into cell `j`. The light of the open sky falls straight down without a loss. -/
@[inline] private def loss (o : Optics) (sun : Bool) (value dir j : Nat) : Nat :=
  let d := get o.dims (g.kind j)
  if sun && dir = 5 && value = bright then d else max 1 d

/-- Carry light on from the cells of a queue until nothing becomes brighter. -/
private def spread (o : Optics) (sun : Bool) (light queue : Array Nat) : Array Nat := Id.run do
  let mut light := light
  let mut q := queue
  let mut k := 0
  while k < q.size do
    let i := get q k
    k := k+1
    let v := get light i
    if v = 0 then continue
    for dir in [0:6] do
      let j := g.next i dir
      let n := v-g.loss o sun v dir j
      if get light j < n then
        light := light.setIfInBounds j n
        q := q.push j
  return light

/-- Take the light of one cell away with all light that came through it, then let the rest flow back. -/
private def renew (o : Optics) (sun : Bool) (light : Array Nat) (i : Nat) : Array Nat := Id.run do
  let mut q := #[(i,get light i)]
  let mut light := light.setIfInBounds i 0
  let mut edge : Array Nat := #[]
  let mut k := 0
  while k < q.size do
    let (c,old) := q.getD k (0,0)
    k := k+1
    for dir in [0:6] do
      let j := g.next c dir
      let v := get light j
      if v ≠ 0 then
        if v = old-g.loss o sun old dir j then
          light := light.setIfInBounds j 0
          q := q.push (j,v)
        else edge := edge.push j
  for (c,_) in q do
    let s := g.source o sun c
    if get light c < s then
      light := light.setIfInBounds c s
      edge := edge.push c
  return g.spread o sun light edge

/-- Renew the light after a change in cell `i`. Only cells that the change can reach are visited. -/
def relight (o : Optics) (i : Nat) : Grid :=
  let sky := g.sky
  let lamp := g.lamp
  let bare := {g with sky := #[], lamp := #[]}
  let sky := bare.renew o true sky i
  let lamp := bare.renew o false lamp i
  {bare with sky, lamp}

/-- The light of the whole grid from nothing. `relight` must give the same light after each change, and `World.faults` compares both. -/
def lit (o : Optics) : Grid := Id.run do
  let zero := Array.replicate g.cells.size 0
  let all (sun : Bool) : Array Nat := Id.run do
    let mut light := zero
    let mut q := #[]
    for i in [0:g.cells.size] do
      if g.kind i ≠ rim then
        let s := g.source o sun i
        if 0 < s then
          light := light.setIfInBounds i s
          q := q.push i
    return g.spread o sun light q
  return {g with sky := all true, lamp := all false}

/-- The light in a cell if the sky gives `day` of 15. -/
@[inline] def lightAt (day i : Nat) : Nat := max (get g.lamp i) (get g.sky i*day/bright)

end Grid
end Gamelib.BlockWorld
