import Gamelib.Simulation.BlockWorld.Route

/-! Computer players for a world of blocks. A player has a list of goals and finds the steps by itself: which recipe makes a thing, which tool a block needs, where a station stands and where to
look for ore.

A `Skill` makes players different: wasted time, late meals, no lamps, no rest, or a search at the wrong depth.
All players see only `World.seen` and `World.finds`, and they know the recipes and the depths of the ores, as a handbook in the game tells them.
A player plays by simple rules. The results compare versions of a design and do not predict people. -/

namespace Gamelib.BlockWorld

/-- What a player wants next. The player goes on to the next goal when a goal is met once. -/
inductive Goal where
  /-- Have so many of a good. The tools and the stations on the way come by themselves. -/
  | own (item : String) (count : Nat := 1)
  /-- Build the goal of the game. -/
  | build
  /-- Have so many points of food in the bag. -/
  | meals (points : Nat)
  /-- Dig a hole, close it and stay there until the end of the game. This is a test for a safe place that costs nothing. -/
  | hide
  deriving Repr, DecidableEq, Inhabited

/-- How well a player plays.
* `slow` is the percent of free ticks without an order, and `strikes` the percent of blows that the player gives in time.
* The player eats below `eats` points of food. With less than `stock` points in the bag and the body together, the player looks for food until there are `store` points.
* Below `wary` health, the player rests if no creature is near. With `hides`, the player stays in a hole during a night in the open.
* The player puts a lamp where the light is below `lamp`.
* `errs` is the number of cells by which the player looks for ore too high or too low.
* The player makes a tool, a weapon or a coat as soon as it would have paid its price `thrift` times, see `World.worth`. With zero, the player only follows the goals.
* In a search for ore, the player compares `survey` places that nobody has seen, and takes the one with the least known ground around it.
* With a weapon that does less damage than `armed`, the player stays in a hole during a night in the open, as with `hides`. -/
structure Skill where
  name : String
  slow : Nat := 0
  strikes : Nat := 100
  eats : Nat := 60
  stock : Nat := 70
  store : Nat := 160
  wary : Nat := 40
  hides : Bool := false
  lamp : Nat := 0
  errs : Nat := 0
  /-- The price in ticks that the player gives to a dig beside a hot fluid or straight down into the unknown. A player with care also closes a hole through which such a fluid comes. -/
  care : Nat := 60
  thrift : Nat := 1
  survey : Nat := 1
  armed : Nat := 0
  deriving Repr, Inhabited

/-- A step of the present work. -/
inductive Task where
  | none
  /-- Dig this cell while it holds this kind. -/
  | mine (cell kind : Nat)
  | craft (recipe : Nat)
  | place (cell item : Nat)
  /-- Walk to a place in the hope of a good. -/
  | look (item : Nat)
  | hunt (creature : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- What a player remembers. -/
structure Mind where
  goals : List Goal
  dice : Lab.Dice
  scratch : Scratch := {}
  task : Task := .none
  path : List Nat := []
  /-- Cells that the player gave up. -/
  skip : Array Nat := #[]
  fails : Nat := 0
  /-- The kinds of blocks that belong to the land, in the way of `Game.natural`. -/
  natural : Array Bool := #[]
  /-- Cells to which a planned step was not possible, for example above a pit that is too deep. Without them, the player would plan the same way for ever. -/
  bad : Array Nat := #[]
  /-- Each find for which the player has planned a way, once for each plan. A find with many plans lies behind a pit or a pool, and the player gives it up. -/
  tried : Array Nat := #[]
  /-- `Game.price` of each good. -/
  prices : Array Nat := #[]
  /-- The cell where the present hole began, or zero. -/
  hole : Nat := 0
  /-- The player looks for food until the store is full. -/
  hungry : Bool := false
  /-- After a failure, the player thinks again at this tick. -/
  again : Nat := 0
  deriving Inhabited

/-- Marks the blocks that a new world can hold, with what comes from them later. -/
def Game.natural (g : Game) : Array Bool := Id.run do
  let l := g.land
  let first := l.layers.map (·.block) ++ l.veins.map (·.block) ++ l.pools.map (·.block) ++ l.plants.flatMap fun p => p.block :: p.crown.toList
  let mut marks := (Array.range g.blocks.size).map first.contains
  for _ in [0:3] do
    for k in [0:g.blocks.size] do
      if marks.getD k false then
        for j in (g.block k).turns.toList ++ ((g.block k).grows.map (·.1)).toList do marks := marks.setIfInBounds j true
  return marks
namespace Game
variable (g : Game)
/-- The ticks of digging and crafting for a good, without ways. Each block takes the slowest tool that opens it. A tool or a station on the way does not count, because it stays. -/
def price (item : Nat) : Nat := go 12 item 1
where go : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | fuel+1,i,n =>
    let natural := g.natural
    match (List.range g.blocks.size).find? fun k => natural.getD k false && (g.block k).hard.isSome && (g.block k).drops.any fun (j,m) => j = i && 0 < m with
    | some k =>
      let b := g.block k
      let speeds := (List.range g.items.size).filterMap fun t => if (g.item t).tool == b.tool && b.tier ≤ (g.item t).tier then some (g.item t).speed else none
      let speed := if b.tier = 0 then 100 else (speeds.min?).getD 100
      n*((b.hard.getD 0)*100/max 1 speed)/max 1 ((b.drops.lookup i).getD 1)
    | none => match g.crafts.find? fun c => c.gives.any (·.1 = i) with
      | some c => (n*c.ticks+(c.takes.map fun (j,m) => go fuel j (m*n)).sum)/max 1 ((c.gives.lookup i).getD 1)
      | none => 0

end Game
/-- The least and the greatest depth of a kind of block, as the handbook of the game tells it. Zero is the surface. -/
def Game.depths (g : Game) (kinds : List Nat) : Option (Nat × Nat) :=
  let l := g.land
  let rows := (l.veins.filter fun v => kinds.contains v.block).map (fun v => (v.low,v.high)) ++
    ((l.plants.filter fun p => kinds.contains p.block || p.crown.any kinds.contains).map fun p => p.under.getD (0,0)) ++
    (l.layers.zipIdx.filter fun (y,_) => kinds.contains y.block).map fun (_,i) => (((l.layers.take i).getLast?.map (·.until_)).getD 0,((l.layers.take i).getLast?.map (·.until_)).getD 0)
  match rows with | [] => none | a :: _ => some a

/-- The next step to a good. -/
inductive Step where
  | mine (kinds : List Nat) (item : Nat)
  | craft (recipe : Nat)
  /-- Go to a station of this kind, or put this item down. -/
  | visit (kind : Nat)
  | put (item : Nat)
  | hunt (creature item : Nat)
  | stuck
  deriving Repr, DecidableEq, Inhabited

/-- Find the first step to `n` of a good: a natural block that the tools can dig, a better tool, a missing part, a station, or the recipe itself. -/
def World.step (g : Game) (w : World) (natural : Array Bool) (item n : Nat) : Nat → Step
  | 0 => .stuck
  | fuel+1 =>
    let kinds := (List.range g.blocks.size).filter fun k => natural.getD k false && (g.block k).drops.any fun (i,m) => i = item && 0 < m
    let ready := kinds.filter fun k => (World.toolFor g w.bag k).2.1 && (g.block k).hard.isSome
    if !ready.isEmpty then .mine ready item else
    match kinds.find? fun k => (g.block k).hard.isSome with
    | some k =>
      let b := g.block k
      let tools := (List.range g.items.size).filter fun i => (g.item i).tool == b.tool && b.tier ≤ (g.item i).tier
      match tools with
      | [] => .stuck
      | a :: l => w.step g natural (l.foldl (fun a b => if (g.item b).tier < (g.item a).tier then b else a) a) 1 fuel
    | none =>
      match g.crafts.findIdx? fun c => c.gives.any (·.1 = item) with
      | some c =>
        let r := g.crafts.getD c default
        let runs := (n-get w.bag item+((r.gives.lookup item).getD 1)-1)/max 1 ((r.gives.lookup item).getD 1)
        match r.takes.find? fun (i,k) => get w.bag i < k*max 1 runs with
        | some (i,k) => w.step g natural i (k*max 1 runs) fuel
        | none =>
          match r.at_ with
          | none => .craft c
          | some s =>
            if w.station g s then .craft c else
            if (w.finds.getD s #[]).any fun i => w.grid.kind i = s && w.grid.far i w.at_ ≤ 24 then .visit s else
            match (List.range g.items.size).find? fun i => (g.item i).puts == some s with
            | some i => if 0 < get w.bag i then .put i else w.step g natural i 1 fuel
            | none => .visit s
      | none =>
        match g.creatures.findIdx? fun c => c.drops.any (·.1 = item) with
        | some c => .hunt c item
        | none => .stuck

/-- The ticks that a good would have saved in this world up to now, compared with the bag. A person learns in the same way: after much digging in earth, a spade looks useful.
* A tool saves a part of the work on its blocks. A lost point of health counts as the time of its healing, and a weapon or a coat saves a part of it. -/
def World.worth (g : Game) (w : World) (item : Nat) : Nat := Id.run do
  let x := g.item item
  let mut sum := 0
  if x.tool.isSome then
    for k in [0:g.blocks.size] do
      let b := g.block k
      let toil := get w.book.toil k
      if 0 < toil && b.tool == x.tool && b.tier ≤ x.tier then
        let now := (World.toolFor g w.bag k).1
        if now < x.speed then sum := sum+toil*(x.speed-now)/x.speed
  let hurt := g.rules.mend*(g.creatures.size.fold (fun k _ n => n+get w.book.harm k) 0)
  let now := (World.weapon g w.bag).1
  if x.tool.isNone && now < x.harm then sum := sum+hurt*(x.harm-now)/x.harm
  sum := sum+hurt*(x.shield-World.shield g w.bag)/100
  return sum

namespace Mind

/-- The cell `t` is in reach of a body in `c`, if the way of the hands is free. -/
private def near (grid : Grid) (c t : Nat) : Bool :=
  let (x,y,z) := grid.spot c; let (a,b,h) := grid.spot t
  let across := ((x : Int)-a).natAbs+((y : Int)-b).natAbs
  (across = 0 && (h+1 = z || h = z+2)) || (across = 1 && z ≤ h+1 && h ≤ z+2)

private def filler? (g : Game) (w : World) : Option (Nat × Nat) :=
  (List.range g.items.size).foldl (init := none) fun best i =>
    let n := get w.bag i
    if n = 0 || !((g.item i).puts.any fun k => g.common.getD k false && g.isSolid k && k ≠ air) || best.any (n ≤ ·.2) then best else some (i,n)

/-- Ask for a way and remember the task. A failed search remembers `cell`, so that the player tries another one. -/
private def goTo (g : Game) (skill : Skill) (w : World) (m : Mind) (task : Task) (aim : Option Nat) (goal : Nat → Bool) (cell : Option Nat := none) (most : Nat := 6000) : Mind × Bool :=
  let me := {w.walker g ((filler? g w).any fun x => 4 ≤ x.2) with greed := 5, most, care := skill.care, bad := m.bad, keep := g.builds.filterMap fun (d,_) => w.grid.offset? w.home d}
  let scratch := m.scratch
  let m := {m with scratch := {}}
  let (path,scratch) := w.route g me scratch aim goal
  match path with
  | some path => ({m with scratch, path, task, fails := 0},true)
  | none => ({m with scratch, path := [], task := .none, fails := m.fails+1, skip := match cell with | some c => m.skip.push c | none => m.skip},false)

private def roll (m : Mind) (n : Nat) : Nat × Mind := let (k,d) := m.dice.roll n; (k,{m with dice := d})

/-- The highest solid cell of a column. -/
private def top (g : Game) (w : World) (x y : Nat) : Nat := Id.run do
  let mut i := w.grid.cell x y (w.grid.high-2)
  for _ in [0:w.grid.high] do
    if w.solid g i then break
    i := i-w.grid.up
  return i

/-- Go to a place where the good can be: on the surface, or at the depth of the handbook. -/
private def look (g : Game) (skill : Skill) (w : World) (m : Mind) (kinds : List Nat) (item : Nat) : Mind := Id.run do
  let (low,high) := (g.depths kinds).getD (0,0)
  let (x,y,_) := w.grid.spot w.at_
  let reach := if high = 0 then 14 else 9
  let height := (w.grid.spot w.home).2.2
  let mut m := m
  let mut target := w.at_
  -- Prefer a place that nobody has seen, and compare how much of the ground around some of them is new.
  let mut best := 0
  let mut news := 0
  for _ in [0:4+skill.survey] do
    let (a,d) := m.dice.roll (2*reach+1); let (b,d) := d.roll (2*reach+1); let (c,d) := d.roll (high-low+1); let (e,d) := d.roll (2*skill.errs+1)
    m := {m with dice := d}
    let px := min (w.grid.wide-3) (max 2 (x+a-reach))
    let py := min (w.grid.deep-3) (max 2 (y+b-reach))
    let place := if high = 0 then top g w px py+w.grid.up else
      w.grid.cell px py (min (height-1) (max 2 (height+skill.errs-low-c-e)))
    if news = 0 then target := place
    if !w.seen.getD place true then
      let fresh := 1+([0,1,2,3,4].foldl (fun n a => [0,1,2,3,4].foldl (fun n b => [0,1,2].foldl (fun n c =>
        if w.seen.getD (place+3*a+3*b*w.grid.wide+3*c*w.grid.up-6-6*w.grid.wide-3*w.grid.up) true then n else n+1) n) n) 0)
      if best < fresh then
        target := place
        best := fresh
      news := news+1
      if skill.survey ≤ news then break
  let goal := target
  return (m.goTo g skill w (.look item) (some goal) (fun c => w.grid.far c goal ≤ 2) none 12000).1

/-- Kinds of the finds that still stand and that the player did not give up. The nearest one comes first. -/
private def nearest (w : World) (m : Mind) (kinds : List Nat) : Option (Nat × Nat) := Id.run do
  let mut best : Option (Nat × Nat × Nat) := none
  for k in kinds do
    for i in w.finds.getD k #[] do
      if w.grid.kind i = k && !m.skip.contains i then
        let d := w.grid.far i w.at_
        if best.all (d < ·.2.2) then best := some (i,k,d)
  return best.map fun (i,k,_) => (i,k)

/-- Cells that must stay as they are: those of the goal and the start. -/
private def kept (g : Game) (w : World) (i : Nat) : Bool := i = w.home || i = w.home+w.grid.up || i+w.grid.up = w.home || g.builds.any fun (d,_) => w.grid.offset? w.home d = some i

/-- Start the work for a good. -/
private def fetch (g : Game) (skill : Skill) (w : World) (m : Mind) (item n : Nat) : Mind :=
  match w.step g m.natural item n 24 with
  | .mine kinds item =>
    if kinds.all fun k => g.common.getD k false then
      let grid := w.grid
      let fits (i : Nat) : Bool := w.seen.getD i false && kinds.contains (grid.kind i) && !kept g w i
      let u := grid.up
      let at_ (c : Nat) : Option Nat := ([0,1,2,3].flatMap fun d => let s := grid.next c d; [s+u,s]).find? fits <|> [c-u].find? fits
      let (m,ok) := m.goTo g skill w .none none (fun c => (at_ c).isSome) none 2500
      if ok then
        let last := m.path.getLastD w.at_
        match at_ last with | some i => {m with task := .mine i (grid.kind i)} | none => m
      else m.look g skill w kinds item
    else match m.nearest w kinds with
    | some (i,k) =>
      let m := {m with tried := m.tried.push i}
      let m := if 8 ≤ m.tried.count i then {m with skip := m.skip.push i, tried := m.tried.filter (· ≠ i)} else m
      (m.goTo g skill w (.mine i k) (some i) (fun c => near w.grid c i) (some i) 9000).1
    | none => m.look g skill w kinds item
  | .craft c => {m with task := .craft c, path := []}
  | .visit s =>
    match m.nearest w [s] with
    | some (i,_) => (m.goTo g skill w .none (some i) (fun c => w.grid.far c i ≤ 3) (some i) 9000).1
    | none => {m with fails := m.fails+1}
  | .put x =>
    let u := w.grid.up
    let sides := [0,1,2,3].map (w.grid.next w.at_ ·)
    match (sides ++ sides.map (·+u) ++ sides.map (·-u)).find? fun s => !kept g w s &&
        ((g.block (w.grid.kind s)).hard.isSome || (w.isOpen g s && w.leans g s && !w.beasts.any fun b => b.at_ = s || b.at_+u = s)) with
    | some s => {m with task := .place s x, path := []}
    | none => {m with fails := m.fails+1}
  | .hunt c item =>
    match w.beasts.find? (·.kind = c) with
    | some b => (m.goTo g skill w (.hunt c) (some b.at_) (fun i => w.grid.far i b.at_ ≤ 1) none 3000).1
    | none => m.look g skill w [] item
  | .stuck => {m with fails := m.fails+1}

private def mealPoints (g : Game) (w : World) : Nat := (List.range g.items.size).foldl (fun n i => n+get w.bag i*(g.item i).food) 0
/-- The food with a known place, or a food that the player hopes to find. -/
private def forage (g : Game) (skill : Skill) (w : World) (m : Mind) : Mind :=
  let foods := (List.range g.items.size).filter fun i => 0 < (g.item i).food
  let kinds := (List.range g.blocks.size).filter fun k => m.natural.getD k false && (g.block k).drops.any fun (i,_) => foods.contains i
  let bush := m.nearest w kinds
  let far := (bush.map fun (i,_) => w.grid.far i w.at_).getD 16
  -- An animal nearby is food too.
  let prey := w.beasts.find? fun b => let c := g.creatures.getD b.kind default; c.tame && c.drops.any (fun (i,_) => foods.contains i) && w.grid.far b.at_ w.at_ < far
  match prey,bush with
  | some b,_ => (m.goTo g skill w (.hunt b.kind) (some b.at_) (fun i => w.grid.far i b.at_ ≤ 1) none 3000).1
  | none,some (i,k) => (m.goTo g skill w (.mine i k) (some i) (fun c => near w.grid c i) (some i) 9000).1
  | none,none =>
    let (n,m) := m.roll (max 1 kinds.length)
    match kinds[n]? with
    | some k => m.look g skill w [k] (((g.block k).drops.head?.map (·.1)).getD 0)
    | none => {m with fails := m.fails+1}

/-- Gear that would have paid by now, and whose next part is near. Each new piece of the same kind must pay again. -/
private def wish (g : Game) (skill : Skill) (w : World) (m : Mind) : Option Nat := Id.run do
  let mut best : Option (Nat × Nat) := none
  for i in [0:g.items.size] do
    let x := g.item i
    if get w.bag i = 0 && (x.uses.isSome || 0 < x.shield) then
      let price := skill.thrift*get m.prices i*(1+get w.book.made i)+100
      let worth := w.worth g i
      if price ≤ worth && best.all (·.2 < worth-price) then
        let close : Bool := match w.step g m.natural i 1 24 with
          | .mine kinds _ => kinds.all (g.common.getD · false) || (m.nearest w kinds).any fun (i,_) => w.grid.far i w.at_ ≤ 24
          | .hunt c _ => w.beasts.any fun b => b.kind = c && w.grid.far b.at_ w.at_ ≤ 24
          | .stuck => false
          | _ => true
        if close then best := some (i,worth-price)
  return best.map (·.1)
/-- Take the first goal that is not met, and start the work for it. -/
private def plan (g : Game) (skill : Skill) (w : World) (m : Mind) : Mind := Id.run do
  let mut m := {m with task := .none, path := []}
  if 6 ≤ m.fails then
    -- Nothing worked. Forget the bad cells and walk away.
    m := {m with fails := 0, skip := #[], bad := #[]}
    return m.look g skill w [] 0
  let meals := w.food+mealPoints g w
  if meals < skill.stock then m := {m with hungry := true}
  if skill.store ≤ meals then m := {m with hungry := false}
  if m.hungry then return m.forage g skill w
  if 0 < skill.thrift then if let some i := m.wish g skill w then return m.fetch g skill w i 1
  for _ in [0:m.goals.length] do
    match m.goals with
    | .own item n :: rest =>
      let i := g.itemOf item
      if n ≤ get w.bag i then m := {m with goals := rest} else return m.fetch g skill w i n
    | .meals n :: rest => if n ≤ mealPoints g w then m := {m with goals := rest} else return m.forage g skill w
    | .hide :: _ => return {m with hole := if m.hole = 0 then w.at_ else m.hole}
    | .build :: _ =>
      for (i,n) in g.owns do if get w.bag i < n then return m.fetch g skill w i n
      let open_ := g.builds.filterMap fun (d,k) => (w.grid.offset? w.home d).bind fun c => if w.grid.kind c = k then none else some (c,k)
      -- First carry all blocks, then build.
      for (_,k) in open_ do
        let some i := (List.range g.items.size).find? fun i => (g.item i).puts == some k | return {m with fails := m.fails+1}
        let need := open_.countP (·.2 = k)
        if get w.bag i < need then return m.fetch g skill w i need
      match open_ with
      | (c,k) :: _ =>
        let some i := (List.range g.items.size).find? fun i => (g.item i).puts == some k | return m
        let u := w.grid.up
        return (m.goTo g skill w (.place c i) (some c) (fun p => near w.grid p c && p ≠ c && p+u ≠ c) none 40000).1
      | [] => return m
    | [] => return m
  return m

/-- The order for a cell that the hands must reach: dig what covers it. -/
private def uncover (g : Game) (w : World) (i : Nat) (order : Order) : Option Order :=
  if (w.touched g w.at_).contains i then some order else
  let u := w.grid.up
  if !near w.grid w.at_ i then none else
  let side := (List.range 4).map (w.grid.next w.at_ ·) |>.find? fun s => s%u = i%u
  side.bind fun s => if i < s then some (.dig s) else some (.dig (s+u))

/-- Do the present task. `none` means that the task is over or impossible. -/
private def work (g : Game) (w : World) (m : Mind) : Option Order :=
  match m.path with
  | n :: _ => w.toward g n ((filler? g w).map (·.1))
  | [] => match m.task with
    | .mine i k => if w.grid.kind i = k then uncover g w i (.dig i) else none
    | .craft c => some (.craft c)
    | .place i x =>
      if !w.isOpen g i then (if (g.item x).puts == some (w.grid.kind i) then none else uncover g w i (.dig i)) else
      uncover g w i <| match filler? g w with
        | some (y,_) => if w.leans g i then .put i x else .put (i-w.grid.up) y
        | none => .put i x
    | _ => none

/-- Drop the cells of the path up to the present place. -/
private def advance (w : World) (m : Mind) : Mind :=
  match m.path.findIdx? (· = w.at_) with | some n => {m with path := m.path.drop (n+1)} | none => m

/-- Stay in a hole of two cells with a closed top. -/
private def shelter (g : Game) (w : World) (m : Mind) : Order × Mind :=
  let u := w.grid.up
  let c := w.at_
  let soft (i : Nat) : Bool := w.solid g i && (g.block (w.grid.kind i)).hard.isSome
  if m.hole < c+3*u && soft (c-u) then (.dig (c-u),m) else
  match (List.range 4).find? fun d => !w.solid g (w.grid.next c d) || !w.solid g (w.grid.next c d+u),filler? g w with
  | some _,some (x,_) =>
    -- The hole can open into a cave. Then the player closes what has a block beside it, or gives the hole up.
    match ((List.range 4).flatMap fun d => [w.grid.next c d,w.grid.next c d+u]).find? fun i => !w.solid g i && w.leans g i with
    | some i => (.put i x,m)
    | none => (.wait,{m with hole := 0})
  | _,none => (.wait,m)
  | _,some (x,_) =>
    let lid := c+2*u
    if w.solid g lid then (.wait,m) else if w.leans g lid then (.put lid x,m) else
    -- The lid needs a block beside it.
    match (List.range 4).map (w.grid.next lid ·) |>.find? fun i => w.isOpen g i && w.leans g i with
    | some i => (.put i x,m)
    | none => (.wait,{m with hole := 0})

/-- One decision. The simulation asks only while the player is free. -/
def think (g : Game) (skill : Skill) (w : World) (m : Mind) : Order × Mind := Id.run do
  let u := w.grid.up
  let c := w.at_
  let (late,m) := m.roll 100
  if late < skill.slow then return (.wait,m)
  let hostile (b : Beast) : Bool := !(g.creatures.getD b.kind default).tame
  let items := List.range g.items.size
  if let some j := w.beasts.findIdx? fun b => World.close w.grid c b.at_ && (hostile b || m.task == .hunt b.kind) then
    let (n,m) := m.roll 100
    if n < skill.strikes then return (.hit j,m)
  -- Close the hole through which a hot fluid comes, or run from it.
  let hot (i : Nat) : Bool := let k := w.grid.kind i; k ≠ air && !g.isSolid k && 0 < (g.block k).harm
  if hot c || hot (c+u) then
    let safe (i : Nat) : Bool := !hot i && !hot (i+u) && !hot (i-u)
    if m.path.isEmpty || !safe (m.path.getLastD c) then
      let (m',_) := m.goTo g skill w .none none (fun i => i ≠ c && safe i) none 1500
      if let some o := m'.path.head?.bind fun n => w.toward g n ((filler? g w).map (·.1)) then return (o,m')
  if 0 < skill.care then
    if let some (x,_) := filler? g w then
      if let some i := (w.touched g c).find? fun i => hot i && i ≠ c && i ≠ c+u && [0,1,2,3,4,5].any fun d => w.solid g (w.grid.next i d) then return (.put i x,{m with path := [], task := .none})
  let foods := items.filter fun i => 0 < get w.bag i && 0 < (g.item i).food
  if w.food < skill.eats then
    if let i :: l := foods then return (.eat (l.foldl (fun a b => if (g.item a).food < (g.item b).food then b else a) i),m)
  let alone := !w.beasts.any fun b => hostile b && w.grid.far b.at_ c ≤ 8
  if w.health < skill.wary && alone && g.rules.fed ≤ w.food then return (.wait,m)
  let outside := bright ≤ get w.grid.sky (c+u)
  -- A hole for the night, or for ever.
  let forever := m.goals.head? == some .hide
  -- After a defeat, the player is no longer in the hole.
  let m := if m.hole % u = c % u then m else {m with hole := 0}
  if 0 < m.hole then
    if forever || (w.isNight g && 20 < w.food) then return m.shelter g w
    let m := {m with hole := 0, path := [], task := .none}
    return (.wait,m)
  if (skill.hides || (World.weapon g w.bag).1 < skill.armed) && outside && alone && w.isNight g && 40 < w.food
    && (filler? g w).isSome && !kept g w c && w.solid g (c-u) then return (.wait,{m with hole := c})
  -- A full bag: throw away the most common stone or earth.
  if g.rules.slots < World.slotsUsed g w.bag+2 then
    if let some (x,n) := filler? g w then if (g.item x).stack < n then return (.toss x,m)
  if 0 < skill.lamp && w.grid.kind c = air && w.solid g (c-u) && m.path.head? != some (c+u) && w.light g c < skill.lamp && !outside && get w.grid.lamp c < skill.lamp then
    if let some x := items.find? fun i => 0 < get w.bag i && (g.item i).puts.any fun k => !g.isSolid k && 0 < get g.optics.glow k && !g.builds.any (·.2 = k) then return (.put c x,m)
  let mut m := m.advance w
  -- A search ends when the eyes have found something.
  if let .look item := m.task then
    let kinds := (List.range g.blocks.size).filter fun k => m.natural.getD k false && !g.common.getD k true && (g.block k).drops.any (·.1 = item)
    if (m.nearest w kinds).isSome then m := {m with path := [], task := .none}
  let order := if m.task == .none && m.path.isEmpty then none else m.work g w
  if let some o := order then
    -- A craft and a placed block end the task.
    let ends := match o with | .craft _ => true | .put .. => true | _ => false
    return (o,if ends then {m with task := .none} else m)
  if w.time < m.again then return (.wait,m)
  m := m.plan g skill w
  if 0 < m.fails then m := {m with again := w.time+4*m.fails}
  if 0 < m.hole then return (.wait,m)
  match m.advance w |>.work g w with
  | some o => return (o,m)
  | none =>
    -- The first step is not possible, so give this cell up for some time.
    let skip := match m.task with | .mine i _ => m.skip.push i | _ => m.skip
    let bad := match m.path with | n :: _ => (if 12 ≤ m.bad.size then #[] else m.bad).push n | [] => m.bad
    return (.wait,{m with skip, bad, task := .none, path := [], fails := m.fails+1, again := w.time+2*m.fails})

end Mind
end Gamelib.BlockWorld
