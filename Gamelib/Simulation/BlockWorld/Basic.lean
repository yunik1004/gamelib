import Gamelib.Simulation.BlockWorld.Grid
import Gamelib.Verification.Balance.Sample

/-! The data of a game in which the player digs, places and survives: blocks, items, recipes, creatures, the land and the rules.

A designer writes lists with names. `BlockWorld.game` turns the names into numbers. A name that does not exist gets a number that no list has, so it never works, and `BlockWorld.issues` names it.
The names `air` and `rim` exist in every world.

Time runs in ticks, and `Rules.second` tells how many ticks a second has. All numbers are whole numbers. -/

namespace Gamelib.BlockWorld
export Supply (Bill get add)

/-- A block that flows. A source keeps its strength. The strength falls by one for each step sideways, down to nothing after `reach` steps, and a fall gives the full strength again.
`meets` names another fluid and the block that comes from both. The cell of this fluid becomes the block. -/
structure Fluid (N : Type := String) where
  reach : Nat := 6
  /-- Ticks for each step. -/
  pace : Nat := 4
  meets : Option (N × N) := none
  deriving Repr, Inhabited

/-- A kind of block. `N` is `String` for the designer.
* `solid` blocks carry and stop bodies. `dims` is the light that the block takes away, from 0 to 15, and `glow` the light that it gives.
* `hard` is the number of ticks to dig it with bare hands. `none` means never. A tool of the class `tool` is faster. Without a tool of at least `tier`, the block leaves nothing.
* `drops` goes into the bag. `turns` is the block that stays, such as an empty bush. `grows` is a block that comes back in the place of this one after some ticks.
* A block that `falls` needs a solid block below. A block with a `span` holds itself up to so many steps away from a carried or firm block at the same height. A block without a span is firm.
  A block that falls on a body costs `weight` health and breaks.
* `harm` is the health that the player loses each second in the cell or on the block. A creature loses it only in the cell. -/
structure Block (N : Type := String) where
  name : String
  solid : Bool := true
  dims : Nat := bright
  glow : Nat := 0
  hard : Option Nat := some 4
  tool : Option N := none
  tier : Nat := 0
  drops : Bill N := []
  turns : Option N := none
  grows : Option (N × Nat) := none
  falls : Bool := false
  span : Option Nat := none
  weight : Nat := 15
  fluid : Option (Fluid N) := none
  harm : Nat := 0
  deriving Repr, Inhabited

/-- A kind of thing in the bag.
* `puts` is the block that the player can place with it. `stack` is the amount in one slot of the bag.
* `tool` is a class such as "pick". `tier` and `speed` count for blocks of this class, and 100 percent is the speed of bare hands. `uses` is the number of blocks or blows until it breaks.
* `harm` is the damage of a blow. `shield` is the percent of each blow that a piece of clothing in the bag takes away. The best piece counts.
* `food` is what the player gets from eating it. -/
structure Item (N : Type := String) where
  name : String
  stack : Nat := 40
  puts : Option N := none
  food : Nat := 0
  tool : Option N := none
  tier : Nat := 0
  speed : Nat := 100
  uses : Option Nat := none
  harm : Nat := 0
  shield : Nat := 0
  deriving Repr, Inhabited

/-- A recipe. The player needs the station `at_` in reach. -/
structure Craft (N : Type := String) where
  name : String
  takes : Bill N := []
  gives : Bill N := []
  at_ : Option N := none
  ticks : Nat := 4
  deriving Repr, Inhabited

/-- A creature with a body like that of the player.
* It appears on a floor with a light from `dark` to `light`, between the heights `low` and `high`, from day `from_` on. `weight` compares the kinds.
* `pace` is the number of ticks for a step, and `rest` the ticks between two blows. It notices the player within `sight` steps of way.
* `digs` is the hardest block, in ticks of bare hands, through which it digs if no way is open. A `tame` one wanders and never strikes.
* `burns` is the health that it loses each second under the open sky by day. -/
structure Creature (N : Type := String) where
  name : String
  health : Nat := 20
  harm : Nat := 5
  pace : Nat := 2
  rest : Nat := 4
  sight : Nat := 14
  dark : Nat := 0
  light : Nat := 4
  low : Nat := 0
  high : Nat := 10000
  from_ : Nat := 0
  weight : Nat := 1
  digs : Nat := 0
  tame : Bool := false
  burns : Nat := 0
  drops : Bill N := []
  deriving Repr, Inhabited

/-! ## The land. All depths count from the surface of the column down, and all amounts count for 1000 columns -/

/-- The block from the end of the layer above down to `until_`. The last layer goes down to the rim. -/
structure Layer (N : Type := String) where
  block : N
  until_ : Nat := 10000
  deriving Repr, Inhabited
/-- Lumps of at most `size` cells in the `hosts`. -/
structure Vein (N : Type := String) where
  block : N
  hosts : List N
  low : Nat
  high : Nat
  count : Nat
  size : Nat := 5
  deriving Repr, Inhabited
/-- Tunnels that turn by chance. They are `radius` cells wide on each side of their middle. -/
structure Cave where
  low : Nat
  high : Nat
  count : Nat
  length : Nat := 30
  radius : Nat := 1
  deriving Repr, Inhabited
/-- Hollows with a fluid in the lower half. -/
structure Pool (N : Type := String) where
  block : N
  low : Nat
  high : Nat
  count : Nat
  radius : Nat := 3
  deriving Repr, Inhabited
/-- Things that stand on a floor: `tall` blocks and a `crown` around the highest ones. With `under`, they stand in caves between the depths. -/
structure Plant (N : Type := String) where
  block : N
  on : List N
  count : Nat
  tall : Nat := 1
  crown : Option N := none
  under : Option (Nat × Nat) := none
  deriving Repr, Inhabited
/-- A world from a seed. The surface lies at `ground` plus or minus `hills`, and `scale` is the width of a hill.
`home` is a list of blocks around the start in the middle, and no plant of the surface grows within `clear` steps of it. -/
structure Land (N : Type := String) where
  wide : Nat := 64
  deep : Nat := 64
  high : Nat := 48
  ground : Nat := 32
  hills : Nat := 3
  scale : Nat := 12
  layers : List (Layer N)
  veins : List (Vein N) := []
  caves : List Cave := []
  pools : List (Pool N) := []
  plants : List (Plant N) := []
  home : List ((Int × Int × Int) × N) := []
  clear : Nat := 3
  deriving Repr, Inhabited

/-! ## Rules -/

/-- The rules of the body, the day and the danger.
* A day has `day` ticks, and its last `night` ticks are dark. The sky gives `moon` light at night.
* The player loses one point of food each `hunger` ticks, and `toil` points for 100 ticks of digging. At zero, one point of health goes each `starve` ticks.
  With at least `fed` points of food, one point of health comes back each `mend` ticks.
* A fall of more than `safe` cells costs `fall` health for each further cell.
* `bare` is the damage of a blow with empty hands, and `swing` the ticks of a blow. A step takes `step` ticks, and `leap` allows a jump over one open cell.
* The bag has `slots`. Each `every` ticks, up to `tries` places between `near` and `far` get a creature, if fewer than `crowd` hostile ones live. Tame ones have the limit `herd`.
* A player who falls wakes up at home after `lost` percent of each good is gone, and without the creatures. `lives` limits this.
* The player sees blocks up to `view` cells away along a free line, if a light of `gleam` falls on them or if they are nearer than five cells.
* In a light below `gleam` at the feet, hands and tools work with `dim` percent of their speed.
* `dawn` gives the first tick of the clock, so that a game can start in the evening. -/
structure Rules where
  second : Nat := 4
  day : Nat := 1920
  night : Nat := 720
  moon : Nat := 3
  dawn : Nat := 0
  health : Nat := 100
  food : Nat := 100
  hunger : Nat := 24
  toil : Nat := 2
  starve : Nat := 8
  fed : Nat := 50
  mend : Nat := 12
  safe : Nat := 3
  fall : Nat := 10
  bare : Nat := 3
  swing : Nat := 2
  step : Nat := 1
  leap : Bool := true
  slots : Nat := 24
  every : Nat := 40
  tries : Nat := 4
  near : Nat := 6
  far : Nat := 16
  crowd : Nat := 5
  herd : Nat := 3
  lost : Nat := 30
  lives : Option Nat := none
  view : Nat := 12
  gleam : Nat := 2
  dim : Nat := 100
  deriving Repr, Inhabited

end BlockWorld

open BlockWorld in
/-- A whole game as data. The game is won when all blocks of `builds` stand at their offsets from the home cell, and the bag holds `owns`. It ends after `limit` ticks. -/
structure BlockWorld where
  blocks : List Block
  items : List Item
  crafts : List Craft := []
  creatures : List Creature := []
  land : Land
  rules : Rules := {}
  bag : Bill := []
  builds : List ((Int × Int × Int) × String) := []
  owns : Bill := []
  limit : Nat := 20000
  deriving Repr, Inhabited

namespace BlockWorld

/-- The names of the blocks in the order of their numbers. -/
def blockNames (b : BlockWorld) : Array String := #["air","rim"] ++ (b.blocks.map (·.name)).toArray
def itemNames (b : BlockWorld) : Array String := (b.items.map (·.name)).toArray
def toolNames (b : BlockWorld) : Array String := (b.items.filterMap (·.tool)).eraseDups.toArray
/-- The position of a name, or the size of the list for an unknown name. -/
def at? (l : Array String) (s : String) : Nat := (l.findIdx? (· == s)).getD l.size

/-! ## The game with numbers -/

/-- The design with numbers in the place of names, and tables that the ticks read. `rays` holds for each direction of sight the steps from the eye, and `common` marks the blocks of the layers. -/
structure Game where
  design : BlockWorld
  names : Array String
  goods : Array String
  tools : Array String
  blocks : Array (Block Nat)
  items : Array (Item Nat)
  crafts : Array (Craft Nat)
  creatures : Array (Creature Nat)
  land : Land Nat
  rules : Rules
  bag : Bill Nat
  builds : List ((Int × Int × Int) × Nat)
  owns : Bill Nat
  solid : Array Bool
  optics : Optics
  common : Array Bool
  /-- The largest span of a block. -/
  wide : Nat
  rays : Array (Array Int)
  deriving Inhabited

/-- Lines of sight in all directions, as steps between cells. -/
private def rays (wide deep view : Nat) : Array (Array Int) := Id.run do
  let v : Int := max 1 view
  let mut l := #[]
  let side := (List.range (2*v.toNat+1)).filterMap fun k => if k % 3 = 0 || k = 2*v.toNat then some ((k : Int)-v) else none
  for face in [0:6] do
    for a in side do
      for b in side do
        let (x,y,z) := match face with | 0 => (v,a,b) | 1 => (-v,a,b) | 2 => (a,v,b) | 3 => (a,-v,b) | 4 => (a,b,v) | _ => (a,b,-v)
        let near (n : Int) (k : Nat) : Int := (2*n*k+v).fdiv (2*v)
        let mut ray := #[]
        for k in [1:v.toNat+1] do ray := ray.push (near x k+(wide : Int)*(near y k+(deep : Int)*near z k))
        l := l.push ray
  return l

/-- Turn the names into numbers. -/
def game (b : BlockWorld) : Game :=
  let names := b.blockNames
  let goods := b.itemNames
  let tools := b.toolNames
  let k := at? names
  let i := at? goods
  let t := at? tools
  let bill (l : Bill) : Bill Nat := l.map fun (x,n) => (i x,n)
  let block (x : Block) : Block Nat := {x with
    tool := x.tool.map t
    drops := bill x.drops
    turns := x.turns.map k
    grows := x.grows.map fun (y,n) => (k y,n)
    fluid := x.fluid.map fun f => {f with meets := f.meets.map fun (a,b) => (k a,k b)}}
  let blocks : Array (Block Nat) := #[{name := "air",solid := false,dims := 0,hard := none},{name := "rim",hard := none}] ++ (b.blocks.map block).toArray
  let land : Land Nat := {b.land with
    layers := b.land.layers.map fun l => {l with block := k l.block}
    veins := b.land.veins.map fun v => {v with block := k v.block, hosts := v.hosts.map k}
    pools := b.land.pools.map fun p => {p with block := k p.block}
    plants := b.land.plants.map fun p => {p with block := k p.block, on := p.on.map k, crown := p.crown.map k}
    home := b.land.home.map fun (d,x) => (d,k x)}
  {design := b, names, goods, tools, blocks, land, rules := b.rules
   items := (b.items.map fun x => {x with puts := x.puts.map k, tool := x.tool.map t}).toArray
   crafts := (b.crafts.map fun c => {c with takes := bill c.takes, gives := bill c.gives, at_ := c.at_.map k}).toArray
   creatures := (b.creatures.map fun c => {c with drops := bill c.drops}).toArray
   bag := bill b.bag, builds := b.builds.map fun (d,x) => (d,k x), owns := bill b.owns
   solid := blocks.map (·.solid)
   optics := ⟨blocks.map (·.dims),blocks.map (·.glow)⟩
   common := (Array.range blocks.size).map fun j => j ≤ rim || land.layers.any (·.block = j)
   wide := blocks.foldl (fun m x => max m (x.span.getD 0)) 0
   rays := rays b.land.wide b.land.deep b.rules.view}

namespace Game
variable (g : Game)
@[inline] def block (k : Nat) : Block Nat := g.blocks.getD k default
@[inline] def item (i : Nat) : Item Nat := g.items.getD i default
@[inline] def isSolid (k : Nat) : Bool := g.solid.getD k true
def kindOf (name : String) : Nat := at? g.names name
def itemOf (name : String) : Nat := at? g.goods name
end Game

/-! ## The state of a game -/

/-- A living creature. `wait` is the time until its next step or blow. -/
structure Beast where
  kind : Nat
  at_ : Nat
  health : Nat
  wait : Nat := 0
  deriving Repr, Inhabited

/-- Where the goods came from and where they went, one number for each kind of good. `came` and `went` count blocks that appeared in the grid and left it, one number for each kind of block. -/
structure Book where
  dug : Array Nat := #[]
  made : Array Nat := #[]
  spent : Array Nat := #[]
  eaten : Array Nat := #[]
  placed : Array Nat := #[]
  worn : Array Nat := #[]
  lost : Array Nat := #[]
  came : Array Nat := #[]
  went : Array Nat := #[]
  /-- Blocks that the player dug, by kind, and the ticks of this work. -/
  broke : Array Nat := #[]
  toil : Array Nat := #[]
  /-- How often each recipe ran, and the tick at which the player had each good for the first time. -/
  crafts : Array Nat := #[]
  first : Array (Option Nat) := #[]
  /-- Lost health by its cause: first the creatures, then the blocks, then `fall`, `crush` and `hunger`. -/
  harm : Array Nat := #[]
  slain : Array Nat := #[]
  /-- The tick, the cause and the height of each defeat. -/
  deaths : Array (Nat × Nat × Nat) := #[]
  /-- Orders that the rules did not allow. -/
  refused : Nat := 0
  deriving Repr, Inhabited

/-- The whole state. A player reads it, but not the `dice`, and not the cells that `seen` does not mark. `finds` lists the seen cells for each kind of block that is not a layer. -/
structure World where
  grid : Grid
  home : Nat
  time : Nat := 0
  at_ : Nat
  health : Nat
  food : Nat
  /-- Parts of points: hunger in hundredths of a tick, and the ticks of healing and starving. -/
  empty_ : Nat := 0
  heal : Nat := 0
  dropped : Nat := 0
  busy : Nat := 0
  bag : Array Nat
  /-- Uses of the present tool of each kind. -/
  wear : Array Nat
  /-- The cell in work, and the work done in hundredths of a tick of bare hands. -/
  digging : Nat × Nat := (0,0)
  beasts : Array Beast := #[]
  /-- Cells whose support or fluid needs a look. -/
  loose : Array Nat := #[]
  wet : Array Nat := #[]
  growing : Array (Nat × Nat × Nat) := #[]
  seen : Array Bool
  finds : Array (Array Nat)
  looked : Nat := 0
  /-- The way of each cell to the player, plus `mark`. Smaller numbers are old. -/
  trail : Array Nat
  mark : Nat := 1
  /-- The cell of the player at the last search for ways, or zero after a change of the grid. -/
  chased : Nat := 0
  dice : Lab.Dice
  book : Book := {}
  over : Option Bool := none
  deriving Inhabited

namespace World
variable (g : Game) (w : World)
/-- The amount of a good in the bag. An unknown name gives zero. -/
def have_ (name : String) : Nat := get w.bag (g.itemOf name)
def second : Nat := w.time/g.rules.second
/-- The number of the day, from zero. -/
def day : Nat := (w.time+g.rules.dawn)/g.rules.day
/-- The light of the sky, from `moon` to 15. It changes over the first and the last twelfth of the night. -/
def sun : Nat :=
  let r := g.rules
  let t := (w.time+r.dawn)%r.day
  let start := r.day-r.night
  if t < start || r.night = 0 then bright else
  let edge := max 1 (r.night/12)
  let dusk := min (t-start) (r.day-1-t)
  if edge ≤ dusk then r.moon else bright-(bright-r.moon)*dusk/edge
def isNight : Bool := w.sun g < bright/2+1
@[inline] def light (i : Nat) : Nat := w.grid.lightAt (w.sun g) i
@[inline] def solid (i : Nat) : Bool := g.isSolid (w.grid.kind i)
/-- Two free cells one above the other. -/
@[inline] def room (i : Nat) : Bool := !w.solid g i && !w.solid g (i+w.grid.up)
/-- A body stays in this cell: it has a floor or a fluid. -/
@[inline] def holds (i : Nat) : Bool :=
  g.isSolid (w.grid.kind (i-w.grid.up)) || let k := w.grid.kind i; k ≠ air && (g.block k).fluid.isSome
/-- All blocks of the goal stand, and the bag holds the goods of the goal. -/
def wins : Bool := (g.builds.all fun (d,k) => (w.grid.offset? w.home d).any fun i => w.grid.kind i = k) && g.owns.all fun (i,n) => n ≤ get w.bag i
end World
end Gamelib.BlockWorld
