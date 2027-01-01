import Gamelib.Simulation.BlockWorld.Run

/-! Checks of a world of blocks without a game: names that do not exist, things without a use or a source, ores behind a layer that no tool passes, tools that never pay, goods for nothing, and
seeds that cannot be won.

`BlockWorld.issues` reads the data. `Game.shorts` counts what a seed really holds against all that the goal needs, and `Game.fair?` gives the next seed with enough.
The checks do not walk. A seed without a shortage can still have its ore in a bad place, so play it with `Game.games` too. -/

namespace Gamelib.BlockWorld

inductive Issue where
  /-- A name that no list has. `inside` tells where it stands. -/
  | unknown (inside name : String)
  | repeated (list name : String)
  /-- A block that no world, no item and no growing plant brings. -/
  | absent (block : String)
  /-- An item that nothing takes, places, eats or uses. -/
  | unused (item : String)
  /-- An item, a recipe or a station that the player can never get. -/
  | blocked (what name : String)
  /-- No tool of the class has the tier of the block. -/
  | sealed (block : String)
  /-- An item that another one replaces: it is as good in everything, and it costs no more work. -/
  | outdone (item other : String)
  /-- A tool that opens no block and breaks before it has saved the work that it costs. -/
  | vain (tool : String)
  /-- An ore whose layers do not lie at its depth. -/
  | barren (ore : String)
  /-- With the best tools that the player can have without this ore, one block of its layer takes so many ticks. -/
  | walled (ore layer : String) (ticks : Nat)
  /-- Some steps turn a good into more of the same good. -/
  | free (good : String) (steps : List String)
  /-- No lamp of the game keeps this creature away. -/
  | undaunted (creature : String)
  | range (what : String)
  deriving Repr, DecidableEq, Inhabited

namespace Game
variable (g : Game)

/-- The goods that the player can ever have, if the land holds the blocks with `there`. Amounts, time and danger do not count. `without` leaves out one good. -/
def gets (there : Nat → Bool) (without : Option Nat := none) : Array Bool := Id.run do
  let mut have_ := (Array.replicate g.items.size 0)
  for (i,n) in g.bag do if 0 < n then have_ := have_.setIfInBounds i 1
  let ok (i : Nat) := without ≠ some i
  for _ in [0:g.items.size+1] do
    let old := have_
    for k in [0:g.blocks.size] do
      let b := g.block k
      if there k && b.hard.isSome && (World.toolFor g have_ k).2.1 then
        for (i,_) in b.drops do if ok i then have_ := have_.setIfInBounds i 1
    for c in g.creatures do for (i,_) in c.drops do if ok i then have_ := have_.setIfInBounds i 1
    for c in g.crafts do
      let station := c.at_.all fun s => there s || (List.range g.items.size).any fun i => 0 < get have_ i && (g.item i).puts == some s
      if station && c.takes.all (fun (i,_) => 0 < get have_ i) then for (i,_) in c.gives do if ok i then have_ := have_.setIfInBounds i 1
    if have_ == old then break
  return have_.map (0 < ·)

/-- All goods that a list of goods costs, with the tools and the stations on the way, each of these one time. A recipe runs whole times.
The second list holds the blocks to dig for them and the third one the runs of the recipes. -/
def bill (goal : Bill Nat) : Array Nat × Array Nat × Array Nat := Id.run do
  let natural := g.natural
  let size := g.items.size
  let mut need := goal.foldl (fun a (i,n) => add a i n) (Array.replicate size 0)
  let mut have_ := Array.replicate size 0
  let mut digs := Array.replicate g.blocks.size 0
  let mut runs := Array.replicate g.crafts.size 0
  let mut tools : List Nat := []
  for _ in [0:40*size] do
    let some i := (List.range size).find? fun i => get have_ i < get need i | break
    let lack := get need i-get have_ i
    -- A tool or a station is needed one time.
    let once (l : List Nat) (need : Array Nat) (tools : List Nat) : Array Nat × List Nat := match l with
      | [] => (need,tools)
      | t :: _ => if l.any tools.contains then (need,tools) else (add need t 1,t :: tools)
    match (List.range g.blocks.size).find? fun k => natural.getD k false && (g.block k).hard.isSome && (g.block k).drops.any fun (j,n) => j = i && 0 < n with
    | some k =>
      let b := g.block k
      let each := max 1 ((b.drops.lookup i).getD 1)
      let n := (lack+each-1)/each
      digs := add digs k n
      have_ := add have_ i (n*each)
      if 0 < b.tier then
        let fits := ((List.range size).filter fun t => (g.item t).tool == b.tool && b.tier ≤ (g.item t).tier).mergeSort fun a b => (g.item a).tier ≤ (g.item b).tier
        (need,tools) := once fits need tools
    | none =>
      match g.crafts.findIdx? fun c => c.gives.any (·.1 = i) with
      | some c =>
        let r := g.crafts.getD c default
        let each := max 1 ((r.gives.lookup i).getD 1)
        let n := (lack+each-1)/each
        runs := add runs c n
        have_ := Supply.gain have_ r.gives n
        need := Supply.gain need r.takes n
        if let some s := r.at_ then (need,tools) := once ((List.range size).filter fun t => (g.item t).puts == some s) need tools
      | none => have_ := add have_ i lack
  return (need,digs,runs)

/-- The goods of the goal: the blocks to place and the goods to own. -/
def goal : Bill Nat := (g.builds.filterMap fun (_,k) => ((List.range g.items.size).find? fun i => (g.item i).puts == some k).map (·,1)) ++ g.owns

/-- What a tool saves: for each block of its class that needs no better tier than the next weaker tool or bare hands have, the number of blocks after which the tool has paid its price.
`none` means that it saves nothing. -/
def payback (item : Nat) : List (String × Option Nat) :=
  let x := g.item item
  let price := g.price item
  (List.range g.blocks.size).filterMap fun k =>
    let b := g.block k
    if x.tool.isNone || b.tool != x.tool || x.tier < b.tier then none else
    let ticks (speed : Nat) : Nat := let h := b.hard.getD 0; max 1 ((h*100+speed-1)/max 1 speed)
    let weaker := (List.range g.items.size).filter fun t => (g.item t).tool == x.tool && (g.item t).tier < x.tier && b.tier ≤ (g.item t).tier
    let before := (weaker.map fun t => ticks (g.item t).speed).foldl min (if b.tier = 0 then ticks 100 else never)
    if b.hard.isNone || before = never then none else
    let saved := before-ticks x.speed
    some (b.name,if saved = 0 then none else some ((price+saved-1)/saved))

/-- Cycles of steps that turn a good into more of itself. A step is a recipe with one kind of input, or to place a block and dig it again.
Recipes with several inputs are not followed, so the list can miss a trick. -/
def loops : List (String × List String) := Id.run do
  let steps : List (String × Nat × Nat × Nat × Nat) :=
    (g.crafts.toList.flatMap fun c => match c.takes with | [(i,n)] => c.gives.map fun (j,m) => (c.name,i,n,j,m) | _ => []) ++
    (List.range g.items.size).flatMap fun i => match (g.item i).puts with | some k => (g.block k).drops.map fun (j,m) => (s!"place and dig {(g.block k).name}",i,1,j,m) | none => []
  let rec go : Nat → Nat → Nat → Nat × Nat → List String → List (List String)
    | 0,_,_,_,_ => []
    | fuel+1,start,i,(a,b),path => steps.flatMap fun (name,from_,n,to,m) =>
      if from_ ≠ i || path.contains name then [] else
      let ratio := (a*m,b*n)
      if to = start then (if ratio.2 < ratio.1 then [(name :: path).reverse] else []) else go fuel start to ratio (name :: path)
  return (List.range g.items.size).filterMap fun i => ((go 5 i i (1,1) []).head?).map fun l => ((g.item i).name,l)

/-- The goods of which a seed holds less than `margin` times the need of the goal: the good, the amount in the land and the need.
Creatures do not count, and a plant that grows again counts one time, so give their goods in `fed`. -/
def shorts (seed : Nat) (margin : Nat := 1) (fed : List String := []) : List (String × Nat × Nat) :=
  let w := g.begin_ seed
  let count := w.grid.tally g.blocks.size
  let natural := g.natural
  let (need,_,runs) := g.bill g.goal
  let made (i : Nat) : Bool := (g.crafts.toList.zipIdx).any fun (c,n) => 0 < get runs n && c.gives.any (·.1 = i)
  (List.range g.items.size).filterMap fun i =>
    let n := get need i
    if n = 0 || made i || fed.contains (g.item i).name then none else
    let land := get w.bag i+((List.range g.blocks.size).map fun k => if natural.getD k false then get count k*((g.block k).drops.lookup i).getD 0 else 0).sum
    if land < margin*n then some ((g.item i).name,land,n) else none

/-- The first seed from `seed` on that has enough of everything. Use it in the game, so that no player gets a world without a goal. -/
def fair? (seed : Nat) (margin : Nat := 1) (fed : List String := []) (tries : Nat := 20) : Option Nat :=
  (List.range tries).findSome? fun n => if (g.shorts (seed+n) margin fed).isEmpty then some (seed+n) else none
theorem fair?_sound {seed margin tries out : Nat} {fed : List String} (h : g.fair? seed margin fed tries = some out) : g.shorts out margin fed = [] := by
  obtain ⟨n,_,h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · cases h; exact List.isEmpty_iff.mp ‹_›
  · cases h
/-- Seeds with a shortage, with what they lack. -/
def poor (seeds : List Nat) (margin : Nat := 1) (fed : List String := []) : List (Nat × List (String × Nat × Nat)) :=
  let l := seeds.toArray
  (Lab.sweepWith l.size (fun _ => anew g) fun g k => (get l k,g.shorts (get l k) margin fed)).filter (!·.2.isEmpty)
end Game

private def unknowns (b : BlockWorld) : List Issue :=
  let blocks := b.blockNames
  let items := b.itemNames
  let tools := b.toolNames
  let look (inside : String) (l : Array String) (names : List String) : List Issue := (names.filter (!l.contains ·)).map (.unknown inside)
  (b.blocks.flatMap fun x => look x.name items (x.drops.map (·.1)) ++ look x.name blocks (x.turns.toList ++ (x.grows.map (·.1)).toList ++
    (x.fluid.bind (·.meets)).toList.flatMap fun (a,b) => [a,b]) ++ look x.name tools x.tool.toList) ++
  (b.items.flatMap fun x => look x.name blocks x.puts.toList) ++
  (b.crafts.flatMap fun c => look c.name items ((c.takes ++ c.gives).map (·.1)) ++ look c.name blocks c.at_.toList) ++
  (b.creatures.flatMap fun c => look c.name items (c.drops.map (·.1))) ++
  look "layers" blocks (b.land.layers.map (·.block)) ++ look "veins" blocks (b.land.veins.flatMap fun v => v.block :: v.hosts) ++ look "pools" blocks (b.land.pools.map (·.block)) ++
  look "plants" blocks (b.land.plants.flatMap fun p => p.block :: p.on ++ p.crown.toList) ++ look "home" blocks (b.land.home.map (·.2)) ++
  look "builds" blocks (b.builds.map (·.2)) ++ look "owns" items (b.owns.map (·.1)) ++ look "bag" items (b.bag.map (·.1))

/-- The second tool lasts as long as the first one. Without a number, it lasts for ever. -/
private def lasts : Option Nat → Option Nat → Bool
  | some a,some b => decide (a ≤ b)
  | none,some _ => false
  | _,none => true
/-- All problems in the data. `hardest` is the largest number of ticks for one block of a layer before an ore, for `Issue.walled`. `read` names items that only a rule outside of the engine uses. -/
def issues (b : BlockWorld) (hardest : Nat := 40) (read : List String := []) : List Issue :=
  let g := b.game
  let natural := g.natural
  let home := g.land.home.map (·.2)
  let there (k : Nat) := natural.getD k false || home.contains k
  let have_ := g.gets there
  let kinds := List.range g.blocks.size
  let goods := List.range g.items.size
  let name (k : Nat) := (g.block k).name
  let good (i : Nat) := (g.item i).name
  let twice (list : String) (l : List String) : List Issue := (l.filter fun s => 1 < l.count s).eraseDups.map (.repeated list)
  let sprouts := kinds.flatMap fun k => (g.block k).turns.toList ++ ((g.block k).grows.map (·.1)).toList ++ (((g.block k).fluid.bind (·.meets)).map (·.2)).toList
  let taken (i : Nat) := g.crafts.any (·.takes.any (·.1 = i)) || g.owns.any (·.1 = i)
  let acts (i : Nat) := let x := g.item i; x.puts.isSome || 0 < x.food || x.tool.any (fun t => kinds.any fun k => (g.block k).tool == some t) || g.rules.bare < x.harm || 0 < x.shield
  let glow := (goods.filterMap fun i => (g.item i).puts.map (get g.optics.glow ·)).foldl max 0
  unknowns b ++
  twice "blocks" g.names.toList ++ twice "items" g.goods.toList ++ twice "crafts" (b.crafts.map (·.name)) ++ twice "creatures" (b.creatures.map (·.name)) ++
  (((kinds.drop 2).filter fun k => !there k && !sprouts.contains k && !goods.any fun i => (g.item i).puts == some k).map fun k => .absent (name k)) ++
  ((goods.filter fun i => !taken i && !acts i && !read.contains (good i)).map fun i => .unused (good i)) ++
  ((goods.filter fun i => !have_.getD i false).map fun i => .blocked "item" (good i)) ++
  ((g.crafts.toList.filter fun c => !c.takes.all fun (i,_) => have_.getD i false).map fun c => .blocked "craft" c.name) ++
  ((kinds.filter fun k => let b := g.block k; b.hard.isSome && 0 < b.tier && !goods.any fun i => (g.item i).tool == b.tool && b.tier ≤ (g.item i).tier).map fun k => .sealed (name k)) ++
  (goods.flatMap fun i => let x := g.item i
    if x.uses.isNone && x.tool.isNone && x.harm = 0 && x.shield = 0 then [] else if x.puts.isSome || taken i then [] else
    ((goods.find? fun j => let y := g.item j; i ≠ j && (x.tool.isNone || x.tool == y.tool) && x.tier ≤ y.tier && (x.tool.isNone || x.speed ≤ y.speed) && x.harm ≤ y.harm && x.shield ≤ y.shield &&
      lasts x.uses y.uses && g.price j ≤ g.price i && (g.price j < g.price i || j < i)).map fun j => .outdone (good i) (good j)).toList) ++
  ((goods.filter fun i => let x := g.item i; x.tool.isSome && !(g.payback i).isEmpty && x.harm ≤ g.rules.bare &&
    -- A tool that opens a block is worth any price.
    !(kinds.any fun k => let b := g.block k; b.tool == x.tool && 0 < b.tier && b.tier ≤ x.tier &&
        !goods.any fun j => j ≠ i && (g.item j).tool == x.tool && b.tier ≤ (g.item j).tier && (g.item j).tier < x.tier) &&
    (g.payback i).all fun (_,n) => match n,x.uses with | some n,some u => decide (u < n) | some _,none => false | none,_ => true).map fun i => .vain (good i)) ++
  (g.land.veins.flatMap fun v =>
    let depth (n : Nat) : Option Nat := (g.land.layers.find? (n < ·.until_)).map (·.block)
    let hosts := ((List.range' v.low (v.high-v.low+1)).filterMap depth).eraseDups
    let fits := hosts.filter v.hosts.contains
    if fits.isEmpty then [.barren (name v.block)] else
    let bag := ((g.block v.block).drops.head?.map (·.1)).elim have_ fun i => g.gets there (some i)
    let bag := bag.map fun b => if b then 1 else 0
    -- The easiest layer with this ore.
    match (fits.map fun k => ((World.digTicks g bag k).getD never,k)).mergeSort (fun a b => a.1 ≤ b.1) with
    | (n,k) :: _ => if hardest < n then [.walled (name v.block) (name k) n] else []
    | [] => []) ++
  (g.loops.map fun (x,l) => .free x l) ++
  ((b.creatures.filter fun c => !c.tame && glow ≤ c.light+1).map fun c => .undaunted c.name) ++
  ((b.creatures.filter fun c => c.light < c.dark || c.high < c.low || b.land.high ≤ c.low || c.weight = 0 || c.pace = 0).map fun c => .range c.name) ++
  (if b.land.wide < 16 || b.land.deep < 16 || b.land.high < 24 || b.land.high < b.land.ground+b.land.hills+10 || b.land.layers.isEmpty then [.range "land"] else []) ++
  (if g.rules.second = 0 || g.rules.day ≤ g.rules.night || g.rules.hunger = 0 || g.rules.health = 0 || g.rules.step = 0 then [.range "rules"] else []) ++
  (if b.builds.isEmpty && b.owns.isEmpty then [.range "goal"] else [])

end Gamelib.BlockWorld
