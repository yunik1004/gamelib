import Gamelib.Simulation.BlockWorld.Basic

/-! Make a world of blocks from a seed: hills, layers, tunnels, hollows with fluid, lumps of ore, and plants on the ground and in caves. The same seed always gives the same world.

The hills are smooth heights between random points on a coarse grid. Tunnels and lumps are walks by chance. A lump replaces only its hosts, so a tunnel or a thin layer can make it smaller.
`Game.shorts` counts what a seed really holds. -/

namespace Gamelib.BlockWorld

private abbrev Roll := StateM Lab.Dice
private def below (n : Nat) : Roll Nat := modifyGet (·.roll n)
/-- An amount for 1000 columns, for the size of this world. The rest is a chance. -/
private def amount (land : Land Nat) (count : Nat) : Roll Nat := do
  let n := count*(land.wide-2)*(land.deep-2)
  return n/1000+if (← below 1000) < n%1000 then 1 else 0

/-- The height of the highest block of each column. -/
private def heights (land : Land Nat) : Roll (Array Nat) := do
  let s := max 1 land.scale
  let across := land.wide/s+2
  let mut knots : Array Nat := #[]
  for _ in [0:across*(land.deep/s+2)] do knots := knots.push (← below (2*land.hills*16+1))
  let mut tops : Array Nat := #[]
  for y in [0:land.deep] do
    for x in [0:land.wide] do
      let (a,b,u,v) := (x/s,y/s,x%s,y%s)
      let k (i j : Nat) := get knots (i+across*j)
      let sum := (k a b*(s-u)+k (a+1) b*u)*(s-v)+(k a (b+1)*(s-u)+k (a+1) (b+1)*u)*v
      tops := tops.push (min (land.high-10) (max 3 (land.ground-land.hills+sum/(16*s*s))))
  return tops

private def fill (land : Land Nat) (tops : Array Nat) : Grid := Id.run do
  let mut g := Grid.empty land.wide land.deep land.high
  for y in [1:land.deep-1] do
    for x in [1:land.wide-1] do
      let top := get tops (x+land.wide*y)
      for z in [1:top+1] do
        let depth := top-z
        let k := ((land.layers.find? (depth < ·.until_)).map (·.block)).getD rim
        g := g.put (g.cell x y z) k
  return g

/-- Change all cells of a ball for which `ok` holds. `what` gives the block and the strength for each height. -/
private def ball (g : Grid) (x y z radius : Nat) (ok : Nat → Bool) (what : Nat → Nat × Nat) : Grid := Id.run do
  let mut g := g
  for a in [x-radius:x+radius+1] do
    for b in [y-radius:y+radius+1] do
      for c in [z-radius:z+radius+1] do
        let d (p q : Nat) : Nat := ((p : Int)-q).natAbs^2
        if 0 < a && 0 < b && 0 < c && a+1 < g.wide && b+1 < g.deep && c+1 < g.high && d a x+d b y+d c z ≤ radius*radius+1 then
          let i := g.cell a b c
          if ok (g.kind i) then
            let (k,level) := what c
            g := g.put i k level
  return g

private def caves (land : Land Nat) (tops : Array Nat) (g : Grid) : Roll Grid := do
  let mut g := g
  for cave in land.caves do
    for _ in [0:← amount land cave.count] do
      let mut x := 2+(← below (land.wide-4))
      let mut y := 2+(← below (land.deep-4))
      let top := get tops (x+land.wide*y)
      let mut z := top-(cave.low+(← below (cave.high-cave.low+1)))
      let mut heading := ← below 8
      for _ in [0:cave.length] do
        if (← below 4) = 0 then heading := (heading+7+(← below 3))%8
        let dx : Int := #[1,1,0,-1,-1,-1,0,1].getD heading 0
        let dy : Int := #[0,1,1,1,0,-1,-1,-1].getD heading 0
        x := min (land.wide-3) (max 2 (x+dx).toNat)
        y := min (land.deep-3) (max 2 (y+dy).toNat)
        let turn ← below 6
        let top := get tops (x+land.wide*y)
        z := min (top-cave.low) (max (max 2 (top-cave.high)) (if turn = 0 then z+1 else if turn = 1 then z-1 else z))
        g := ball g x y z cave.radius (· ≠ rim) fun _ => (air,0)
  return g

private def pools (game : Game) (tops : Array Nat) (g : Grid) : Roll Grid := do
  let land := game.land
  let mut g := g
  for pool in land.pools do
    let strength := ((game.block pool.block).fluid.map (·.reach+1)).getD 0
    for _ in [0:← amount land pool.count] do
      let x := 2+(← below (land.wide-4))
      let y := 2+(← below (land.deep-4))
      let z := get tops (x+land.wide*y)-(pool.low+(← below (pool.high-pool.low+1)))
      g := ball g x y z pool.radius (· ≠ rim) fun c => if c < z then (pool.block,strength) else (air,0)
  return g

private def veins (land : Land Nat) (tops : Array Nat) (g : Grid) : Roll Grid := do
  let mut g := g
  for vein in land.veins do
    for _ in [0:← amount land vein.count] do
      let x := 1+(← below (land.wide-2))
      let y := 1+(← below (land.deep-2))
      let z := get tops (x+land.wide*y)-(vein.low+(← below (vein.high-vein.low+1)))
      let mut i := g.cell x y (max 1 z)
      for _ in [0:vein.size] do
        if vein.hosts.contains (g.kind i) then g := g.put i vein.block
        let j := g.next i (← below 6)
        if g.kind j ≠ rim then i := j
  return g

private def plants (game : Game) (tops : Array Nat) (home : Nat) (g : Grid) : Roll Grid := do
  let land := game.land
  let mut g := g
  for plant in land.plants do
    for _ in [0:← amount land plant.count] do
      let x := 2+(← below (land.wide-4))
      let y := 2+(← below (land.deep-4))
      let top := get tops (x+land.wide*y)
      let (hx,hy,_) := g.spot home
      let near := max ((x : Int)-hx).natAbs ((y : Int)-hy).natAbs ≤ land.clear
      -- The floor cell. In a cave, look down from a random depth.
      let mut floor := g.cell x y top
      if let some (low,high) := plant.under then
        floor := g.cell x y (max 1 (top-(low+(← below (high-low+1)))))
        for _ in [low:high] do
          if g.kind (floor+g.up) = air && plant.on.contains (g.kind floor) then break
          if g.kind (floor-g.up) ≠ rim then floor := floor-g.up
      let free := (List.range (plant.tall+1)).all fun n => g.kind (floor+(n+1)*g.up) = air
      if plant.on.contains (g.kind floor) && free && !(near && plant.under.isNone) then
        for n in [0:plant.tall] do g := g.put (floor+(n+1)*g.up) plant.block
        if let some crown := plant.crown then
          let tip := floor+plant.tall*g.up
          for i in [tip+1,tip-1,tip+g.wide,tip-g.wide,tip+g.wide+1,tip+g.wide-1,tip-g.wide+1,tip-g.wide-1,tip+g.up] do
            if g.kind i = air then g := g.put i crown
  return g

/-- Make the ground around the start flat and put the blocks of the home on it. -/
private def settle (game : Game) (home : Nat) (g : Grid) : Grid := Id.run do
  let land := game.land
  let mut g := g
  let (x,y,z) := g.spot home
  let r := land.clear
  let kinds := land.layers.map fun l => (l.until_,l.block)
  for a in [x-r:x+r+1] do
    for b in [y-r:y+r+1] do
      if 0 < a && 0 < b && a+1 < g.wide && b+1 < g.deep then
        for c in [z-6:g.high-1] do
          let i := g.cell a b c
          if z ≤ c then g := g.put i air
          else if g.kind i = air || z ≤ c+2 then g := g.put i (((kinds.find? (z-1-c < ·.1)).map (·.2)).getD rim)
  for (d,k) in land.home do
    if let some i := g.offset? home d then g := g.put i k ((((game.block k).fluid.map (·.reach+1))).getD 0)
  return g

/-- The world of a seed at the first tick. The player stands at home with the goods of the design. -/
def Game.begin_ (game : Game) (seed : Nat) : World :=
  let land := game.land
  let ((grid,home),dice) := (do
    let tops ← heights land
    let g := fill land tops
    let g ← caves land tops g
    let g ← pools game tops g
    let g ← veins land tops g
    let (x,y) := (land.wide/2,land.deep/2)
    let home := g.cell x y (get tops (x+land.wide*y)+1)
    let g ← plants game tops home g
    return (settle game home g,home) : Roll (Grid × Nat)).run (.ofSeed seed)
  let grid := grid.lit game.optics
  let size := grid.cells.size
  let flows (i : Nat) : Bool := (game.block (grid.kind i)).fluid.isSome && [0,1,2,3,5].any fun d => grid.kind (grid.next i d) = air
  let none_ (n : Nat) : Array Nat := .replicate n 0
  let goods := game.items.size
  let kinds := game.blocks.size
  let bag := game.bag.foldl (fun b (i,n) => add b i n) (none_ goods)
  let book : Book := {dug := none_ goods, made := none_ goods, spent := none_ goods, eaten := none_ goods, placed := none_ goods, worn := none_ goods, lost := none_ goods
                      came := none_ kinds, went := none_ kinds, broke := none_ kinds, toil := none_ kinds, crafts := none_ game.crafts.size
                      first := bag.map fun n => if n = 0 then none else some 0
                      harm := none_ (game.creatures.size+kinds+3), slain := none_ game.creatures.size}
  {grid, home, at_ := home, health := game.rules.health, food := game.rules.food, bag, wear := none_ goods, seen := .replicate size false, finds := .replicate kinds #[], trail := none_ size, dice,book
   wet := if game.blocks.any (·.fluid.isSome) then (Array.range size).filter flows else #[]}

end Gamelib.BlockWorld
