import Gamelib.Core.Dice
import Gamelib.World.Rules.MatterFlow

/-! Make the cells of a land from a seed: hills, layers, tunnels, hollows with a fluid, lumps of ore, plants on the ground and in caves, and a flat home in the middle. The same seed always gives the
same land. This file has no rule. Give the result to the rule `cells` as the `start` of its `Land`.

The hills are smooth heights between random points on a coarse grid. Tunnels and lumps are walks by chance. A lump replaces only its hosts, so a tunnel can make it smaller: count what a seed
really holds with `Ground.count`. All depths count cells from the surface of the column down, and all amounts count for 1000 columns. -/

namespace Gamelib.World.Matter

/-- Lumps of at most `size` cells of a material in the materials `hosts`. -/
structure Vein where
  stuff : String
  hosts : List String
  low : Nat
  high : Nat
  count : Nat
  size : Nat := 5
  deriving Repr, Inhabited

/-- Tunnels that turn by chance. They reach `radius` cells to each side of their middle. -/
structure Cave where
  low : Nat
  high : Nat
  count : Nat
  length : Nat := 30
  radius : Nat := 1
  deriving Repr, Inhabited

/-- Hollows with a material, for example water, in the lower half. -/
structure Hollow where
  stuff : String
  low : Nat
  high : Nat
  count : Nat
  radius : Nat := 3
  deriving Repr, Inhabited

/-- Columns of `tall` cells on one of the materials `on`, with a `crown` around the top. With `under` they stand in caves between these depths. -/
structure Shrub where
  stuff : String
  on : List String
  count : Nat
  tall : Nat := 1
  crown : Option String := none
  under : Option (Nat × Nat) := none
  deriving Repr, Inhabited

/-- What a land looks like. The surface lies `ground` cells high, plus or minus `hills`, and `scale` is the width of a hill in cells. `layers` lists materials from the surface downward, each one with
the depth at which the next one begins. The last one goes down to the floor.
`home` puts cells around the middle of the land: the way from the first open cell there, and the material. Within `clear` cells of it the ground is flat and nothing grows. -/
structure Terrain where
  ground : Nat := 12
  hills : Nat := 3
  scale : Nat := 12
  layers : List (String × Nat)
  veins : List Vein := []
  caves : List Cave := []
  hollows : List Hollow := []
  shrubs : List Shrub := []
  home : List ((Int × Int × Int) × String) := []
  clear : Nat := 3
  deriving Repr, Inhabited

/-- The cells that a seed gives, and the first open cell in the middle. Make it once, outside of any function. -/
structure Ground where
  law : Law
  cells : Array Nat
  home : Nat × Nat × Nat
  deriving Inhabited

/-- The `start` of a `Land`. -/
def Ground.start (g : Ground) (x y z : Nat) : String := (g.law.stuff (g.cells.getD (g.law.cell x y z) 0)).name

/-- The number of cells of a material. -/
def Ground.count (g : Ground) (stuff : String) : Nat := match g.law.id? stuff with | some k => g.cells.count k | none => 0

/-- The depths at which a material lies, from the surface of its column: the least and the greatest one. Cells above the surface count as zero. -/
def Ground.depths (g : Ground) (stuff : String) : Option (Nat × Nat) := Id.run do
  let some k := g.law.id? stuff | return none
  let mut out := none
  for x in [0:g.law.wide*g.law.deep] do
    let column := (List.range g.law.high).map fun z => g.cells.getD (x + z*g.law.layer) 0
    let top := (column.zipIdx.filter (·.1 != 0)).foldl (fun m (_,z) => max m z) 0
    for (c,z) in column.zipIdx do
      if c == k then out := some (match out with | none => (top-z,top-z) | some (a,b) => (min a (top-z),max b (top-z)))
  return out

private abbrev Roll := StateM Lab.Dice
private def below (n : Nat) : Roll Nat := modifyGet (·.roll n)
/-- An amount for 1000 columns, for the size of this land. The rest is a chance. -/
private def amount (l : Law) (count : Nat) : Roll Nat := do
  let n := count*l.wide*l.deep
  return n/1000 + if (← below 1000) < n%1000 then 1 else 0

private def heights (t : Terrain) (l : Law) : Roll (Array Nat) := do
  let s := max 1 t.scale
  let across := l.wide/s+2
  let mut knots : Array Nat := #[]
  for _ in [0:across*(l.deep/s+2)] do knots := knots.push (← below (32*t.hills+1))
  let mut tops : Array Nat := #[]
  for y in [0:l.deep] do
    for x in [0:l.wide] do
      let (a,b,u,v) := (x/s,y/s,x%s,y%s)
      let k (i j : Nat) : Nat := knots.getD (i+across*j) 0
      let sum := (k a b*(s-u)+k (a+1) b*u)*(s-v)+(k a (b+1)*(s-u)+k (a+1) (b+1)*u)*v
      tops := tops.push (min (l.high-2) (t.ground-t.hills+sum/(16*s*s)))
  return tops

private def layer (t : Terrain) (l : Law) (depth : Nat) : Nat :=
  ((((t.layers.find? (depth < ·.2)).or t.layers.getLast?).map (·.1)).bind l.id?).getD 0

/-- Change all cells of a ball. `what` gives the material for each height. -/
private def dent (l : Law) (cells : Array Nat) (x y z radius : Nat) (what : Nat → Nat) : Array Nat := Id.run do
  let mut out := cells
  for c in [z-radius:min l.high (z+radius+1)] do
    for b in [y-radius:min l.deep (y+radius+1)] do
      for a in [x-radius:min l.wide (x+radius+1)] do
        let d (p q : Nat) : Nat := ((p : Int)-q).natAbs^2
        if d a x+d b y+d c z ≤ radius*radius+1 && 0 < c then out := out.setIfInBounds (l.cell a b c) (what c)
  return out

/-- The land of a seed, for the size and the materials of a law. Names that the law does not know become open air. -/
def Terrain.make (t : Terrain) (l : Law) (seed : Nat) : Ground := Id.run do
  let id (n : String) : Nat := (l.id? n).getD 0
  let work : Roll Ground := do
    let tops ← heights t l
    let top (x y : Nat) : Nat := tops.getD (x+l.wide*y) 0
    let mut cells := (Array.range l.size).map fun i => let (x,y,z) := l.spot i; if z ≤ top x y then layer t l (top x y-z) else 0
    for cave in t.caves do
      for _ in [0:← amount l cave.count] do
        let mut x ← below l.wide
        let mut y ← below l.deep
        let mut z := top x y-(cave.low+(← below (cave.high-cave.low+1)))
        let mut heading ← below 8
        for _ in [0:cave.length] do
          if (← below 4) = 0 then heading := (heading+7+(← below 3))%8
          let dx : Int := #[1,1,0,-1,-1,-1,0,1].getD heading 0
          let dy : Int := #[0,1,1,1,0,-1,-1,-1].getD heading 0
          x := min (l.wide-1) (x+dx).toNat
          y := min (l.deep-1) (y+dy).toNat
          let turn ← below 6
          z := min (top x y-cave.low) (max (max (cave.radius+1) (top x y-cave.high)) (if turn = 0 then z+1 else if turn = 1 then z-1 else z))
          cells := dent l cells x y z cave.radius fun _ => 0
    for h in t.hollows do
      for _ in [0:← amount l h.count] do
        let (x,y) := (← below l.wide,← below l.deep)
        let z := top x y-(h.low+(← below (h.high-h.low+1)))
        cells := dent l cells x y z h.radius fun c => if c < z then id h.stuff else 0
    for v in t.veins do
      let hosts := v.hosts.map id
      for _ in [0:← amount l v.count] do
        let (x,y) := (← below l.wide,← below l.deep)
        let mut i := l.cell x y (max 1 (top x y-(v.low+(← below (v.high-v.low+1)))))
        for _ in [0:v.size] do
          if hosts.contains (cells.getD i 0) then cells := cells.setIfInBounds i (id v.stuff)
          let ways := l.around i
          i := ways.getD (← below ways.length) i
    let (mx,my) := (l.wide/2,l.deep/2)
    let floor := top mx my
    for s in t.shrubs do
      let on := s.on.map id
      for _ in [0:← amount l s.count] do
        let (x,y) := (← below l.wide,← below l.deep)
        let near := max ((x : Int)-mx).natAbs ((y : Int)-my).natAbs ≤ t.clear
        -- The cell that carries the plant. In a cave look down from a depth by chance.
        let mut z := top x y
        if let some (low,high) := s.under then
          z := top x y-(low+(← below (high-low+1)))
          for _ in [low:high] do
            if cells.getD (l.cell x y (z+1)) 1 = 0 && on.contains (cells.getD (l.cell x y z) 0) then break
            z := z-1
        let now := cells
        if on.contains (now.getD (l.cell x y z) 0) && z+s.tall+1 < l.high && !(near && s.under.isNone) && (List.range s.tall).all fun n => now.getD (l.cell x y (z+n+1)) 1 = 0 then
          for n in [0:s.tall] do cells := cells.setIfInBounds (l.cell x y (z+n+1)) (id s.stuff)
          if let some crown := s.crown then
            for a in [x-1:min l.wide (x+2)] do
              for b in [y-1:min l.deep (y+2)] do
                if cells.getD (l.cell a b (z+s.tall)) 1 = 0 then cells := cells.setIfInBounds (l.cell a b (z+s.tall)) (id crown)
            cells := cells.setIfInBounds (l.cell x y (z+s.tall+1)) (id crown)
    for a in [mx-t.clear:min l.wide (mx+t.clear+1)] do
      for b in [my-t.clear:min l.deep (my+t.clear+1)] do
        for c in [floor-5:l.high] do
          let i := l.cell a b c
          if floor < c then cells := cells.setIfInBounds i 0
          else if cells.getD i 0 = 0 || floor ≤ c+2 then cells := cells.setIfInBounds i (layer t l (floor-c))
    for ((dx,dy,dz),n) in t.home do
      let (x,y,z) := ((mx : Int)+dx,(my : Int)+dy,(floor : Int)+1+dz)
      if 0 ≤ x && 0 ≤ y && 0 ≤ z && x < l.wide && y < l.deep && z < l.high then cells := cells.setIfInBounds (l.cell x.toNat y.toNat z.toNat) (id n)
    return {law := l,cells,home := (mx,my,floor+1)}
  return (work.run (.ofSeed seed)).1

end Gamelib.World.Matter
