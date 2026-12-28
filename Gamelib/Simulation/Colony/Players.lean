import Gamelib.Simulation.Colony.Run

/-! Players for a `Colony`: a plan of the designer, a steward who reads only the shortages, a player who builds by chance and one who does nothing. `Skill` makes each of them slow and forgetful.

These players are no people. They compare versions of a design. -/

namespace Gamelib.Colony

/-! ## Where to build -/

/-- The free sites for a kind. An upgrade needs a finished building of the old kind. -/
def sitesFor (g : @& Game) (w : World) (kind : Nat) : List Nat :=
  let over := ((g.kinds[kind]?).bind (·.over))
  let ground := g.grounds.getD kind #[]
  (List.range g.sites.size).filter fun s => ground.getD s false && match w.taken.getD s none with
    | none => over.isNone
    | some b => over = some (w.building b).kind && (w.building b).work = 0

/-- The site for a kind: ground with something left to dig, near to the first building. A noisy kind keeps away from homes, a pretty one looks for them, and a home does the same with its neighbors. -/
def site? (g : @& Game) (w : World) (kind : Nat) : Option Nat :=
  let k := g.kinds.getD kind default
  let digs := k.recipes.flatMap (·.digs)
  let center := ((w.buildings[0]?).map (·.at_)).getD (0,0)
  let near := w.buildings.filterMap fun b => if b.gone then none else let x := kindOf g b; if x.homes = 0 && x.charm = 0 then none else some (b.at_,x)
  let charm (p : Spot) : Int := near.foldl (init := 0) fun n (q,x) =>
    let d := g.rules.far p q
    let n := if 0 < x.homes && k.charm ≠ 0 && d ≤ k.reach then n+k.charm else n
    if 0 < k.homes && x.charm ≠ 0 && d ≤ x.reach then n+x.charm else n
  ((sitesFor g w kind).foldl (init := (none : Option (Nat × Int))) fun best s =>
    let p := ((g.sites[s]?).map (·.at_)).getD (0,0)
    let rich := digs.isEmpty || digs.any fun (d,n) => n ≤ get (w.deposits.getD s #[]) d
    let d : Int := (g.rules.far center p : Int)-charm p+(if rich then 0 else 1000000)
    if best.any (·.2 ≤ d) then best else some (s,d)).map (·.1)

/-- The order for one more building of a kind, if the player can pay for it now. -/
def raise? (g : @& Game) (w : World) (kind : String) : Option Order :=
  let k := at? g.names.kinds kind
  (site? g w k).bind fun s => if (refuses g w k s).isNone then some (.build kind s) else none

/-- The orders for all of these kinds that the player can pay together, each on its own site. A kind without a site or without money is left out. -/
def raiseAll (g : @& Game) (w : World) (kinds : List String) : List Order :=
  (kinds.foldl (init := (w,#[])) fun (w,out) k => match raise? g w k with | some o => (order g w o,out.push o) | none => (w,out)).2.toList

/-! ## A plan -/

/-- A step of a plan. `build` is done if the place has this number of the kind, with those under construction. A lost building is built again. -/
inductive Goal where
  | build (kind : String) (count : Nat := 1)
  | learn (tech : String)
  /-- Wait until this holds. -/
  | wait (until_ : World → Bool)
  deriving Inhabited
def Goal.done (w : World) : Goal → Bool | .build k n => n ≤ w.planned k | .learn t => w.knows t | .wait p => p w
/-- The orders for a list of goals. The player looks at the first `wide` open goals and orders each one that it can pay. With `wide` one the player saves for the first goal. With more, a cheap later goal can delay a dear first one. A kind at its greatest number and an unknown name are left out. -/
def pursue (g : @& Game) (goals : List Goal) (w : World) (wide : Nat := 1) : List Order :=
  let ahead := goals.takeWhile fun | .wait p => p w | _ => true
  let can : Goal → Bool | .build k _ => (g.kinds[at? g.names.kinds k]?).any fun x => x.most.all (w.planned k < ·) | .learn t => (g.techs[at? g.names.techs t]?).any fun x => x.needs.all (· < g.techs.size) | .wait _ => false
  (((ahead.filter fun x => !x.done w && can x).take wide).foldl (init := (w,#[])) fun (w,out) x =>
    let next : Option Order := match x with
      | .build k _ => raise? g w k
      | .learn t => if (g.techs[at? g.names.techs t]?).any fun x => x.needs.all (w.techs.getD · false) && (lack? (get w.stock) x.cost).isNone then some (.learn t) else none
      | .wait _ => none
    match next with | some o => (order g w o,out.push o) | none => (w,out)).2.toList

/-- A player with a list of goals and rules that react. The rules act first. -/
def plan (g : Game) (name : String) (goals : List Goal) (rules : List (World → List Order) := []) (wide : Nat := 1) (every : Nat := 1) : Player :=
  {name, every, think := fun w d => (rules.flatMap (· w) ++ pursue g goals w wide,d)}

/-! ## A steward -/

/-- What the steward wants most. -/
inductive Want where | good (g : Nat) | kind (k : Nat) | job (j : Nat) | tech (t : Nat) deriving DecidableEq, Repr, Inhabited

/-- The next step to more of something: build, learn, or send hands. A thing that misses an input or a price leads to the next want, up to `n` steps. -/
def answer (g : @& Game) (w : World) : Nat → Want → List Order
  | 0,_ => []
  | _,.job j => [.prefer (g.names.jobs.getD j "") 6]
  | n+1,.tech t =>
    if w.techs.getD t true then [] else
    let x := g.techs.getD t default
    match x.needs.find? (!w.techs.getD · false) with
    | some s => answer g w n (.tech s)
    | none => match lack? (get w.stock) x.cost with
      | some good => answer g w n (.good good)
      | none => [.learn x.name]
  | n+1,.kind k =>
    let x := g.kinds.getD k default
    match x.needs.find? (!w.techs.getD · false) with
    | some t => answer g w n (.tech t)
    | none =>
      if w.buildings.any fun b => b.kind = k && !b.gone && 0 < b.work then [.prefer "build" 7] else
      match x.over.filter fun _ => (sitesFor g w k).isEmpty with
      | some old => answer g w n (.kind old)
      | none => match lack? (get w.stock) x.cost with
        | some good => answer g w n (.good good)
        | none => (raise? g w x.name).toList
  | n+1,.good x =>
    let makers := (List.range g.kinds.size).filter fun k => ((g.kinds[k]?).map (·.recipes)).getD [] |>.any fun r => r.gives.any (·.1 = x)
    let mine := w.buildings.filter fun b => !b.gone && makers.contains b.kind
    if mine.any fun b => 0 < b.work then [.prefer "build" 7] else
    let why := (mine.map (block g w)).toList
    let input := why.findSome? fun | .missing y | .upkeep y => some y | _ => none
    if why.contains .broken then [.prefer "mend" 8] else
    if why.contains .hands then (mine.toList.filter fun b => block g w b = .hands).take 1 |>.map fun b => .prefer (g.names.jobs.getD (g.jobs.getD b.kind 0) "") 6 else
    match input with
    | some y => if y = x then [] else answer g w n (.good y)
    | none =>
      -- The first maker that works soon, and else the first one that needs a technology.
      let open_ := makers.filter fun k => (g.kinds.getD k default).needs.all (w.techs.getD · false) && !(sitesFor g w k).isEmpty
      match (open_ ++ makers).head? with
      | some k => answer g w n (.kind k)
      | none => []

/-- A player who knows only the rules of the game and no plan of the designer. It looks at stocks, needs and homes, answers the worst shortage, first of all for needs that can kill, and builds the next goal if there is none.
`margin` is the number of ticks for which a stock must last. The steward gives a missing job a higher priority and all others the usual one, so set the priorities of a design with `prefer` in `rules`. -/
def steward (g : Game) (goals : List Goal := []) (margin : Nat := 5) (rules : List (World → List Order) := []) (every : Nat := 1) : Player := {name := "steward", every, think := fun w d => Id.run do
  let past := w.stats.pages.back?.getD default
  let now := w.stats.page
  let homeless := w.folk.any fun f => f.home.isNone && !f.kin.visitor
  let home : List Want := if homeless then (((List.range g.kinds.size).find? fun k => 0 < (g.kinds.getD k default).homes && !(sitesFor g w k).isEmpty).map Want.kind).toList else []
  -- Needs that are low, the lowest first.
  let mean (n : Nat) := (w.folk.foldl (fun s f => s+get f.level n*f.count) 0)/max 1 w.heads
  let hard (n : Nat) : Bool := 0 < (g.needs.getD n default).harm
  let low := ((List.range g.needs.size).filter fun n => let x := g.needs.getD n default; 2*mean n < min x.most (2*x.seek) && w.folk.any fun f => 0 < get f.falls n).mergeSort fun a b => mean a ≤ mean b
  let help (n : Nat) : List Want :=
    let size := g.goods.size+2
    let miss := (Array.range size).map fun i => get past.missed (n*size+i)+get now.missed (n*size+i)
    let k := greatest miss
    let serving := (List.range g.kinds.size).filter fun k => ((g.kinds[k]?).map (·.serves)).getD [] |>.any fun s => s.fills.any (·.1 = n)
    if get miss k = 0 then [] else if k < g.goods.size then [.good k] else match serving.find? fun k => w.buildings.any fun b => b.kind = k && b.ready with
      | some s => if k = g.goods.size then (serving.take 1).map .kind else [.job (g.jobs.getD s 0)]
      | none => (serving.filter fun k => !(sitesFor g w k).isEmpty).take 1 |>.map .kind
  -- Stocks that end soon.
  let ticks := max 1 (w.time-past.from_)
  let ends := (List.range g.goods.size).filter fun x => let use := get past.used x+get now.used x; x ≠ g.coin && 0 < use && !carried g x && !(g.goods.getD x default).flow && get w.stock x*ticks < use*margin
  let all := g.anywhere.toList ++ g.kinds.toList.flatMap (·.serves)
  let vital (x : Nat) : Bool := all.any fun s => s.uses.any (·.1 = x) && s.fills.any fun (n,_) => hard n
  let wants := (ends.filter vital).map .good ++ (low.filter hard).flatMap help ++ home ++ (low.filter (!hard ·)).flatMap help ++ (ends.filter (!vital ·)).map .good
  let first := wants.findSome? fun x => match answer g w 6 x with | [] => none | l => some l
  let calm := g.names.jobs.toList.map (Order.prefer · 3)
  return (calm ++ rules.flatMap (· w) ++ first.getD (pursue g goals w 2),d)}

/-! ## Simple players -/

/-- Does nothing. If this player wins, the game has no test. -/
def idler : Player := {name := "idler", think := fun _ d => ([],d)}
/-- Builds any kind that it can pay on any site, and learns by chance. -/
def chancer (g : Game) (every : Nat := 5) : Player := {name := "chance", every, think := fun w d =>
  let l := (List.range g.kinds.size).filterMap fun k => ((sitesFor g w k).find? fun s => (refuses g w k s).isNone).map fun _ => k
  let techs := (g.techs.toList.filter fun t => !w.knows t.name && t.needs.all (w.techs.getD · false) && (lack? (get w.stock) t.cost).isNone).map fun t => Order.learn t.name
  let (i,d) := d.roll (l.length+techs.length)
  if l.length ≤ i then ((techs[i-l.length]?).toList,d) else
  let k := l.getD i 0
  let sites := sitesFor g w k
  let (j,d) := d.roll sites.length
  ([.build ((g.kinds.getD k default).name) (sites.getD j 0)],d)}

/-- How well a player plays: it looks each `every` ticks and forgets each order with `slip` percent. In `wild` percent of its looks it also builds something by chance. -/
structure Skill where
  every : Nat := 1
  slip : Nat := 0
  wild : Nat := 0
  deriving Repr, DecidableEq, Inhabited
def novice : Skill := {every := 6, slip := 40, wild := 25}
def usual : Skill := {every := 3, slip := 15, wild := 5}
def expert : Skill := {}
def Skill.of (s : Skill) (g : Game) (p : Player) : Player := {p with every := max s.every p.every, think := fun w d => Id.run do
  let (l,d) := p.think w d
  let mut d := d
  let mut out := #[]
  for o in l do
    let (no,d') := d.chance s.slip
    d := d'
    if !no then out := out.push o
  let (wild,d') := d.chance s.wild
  if !wild then return (out.toList,d')
  let (more,d') := (chancer g).think w d'
  return (out.toList ++ more,d')}

end Gamelib.Colony
