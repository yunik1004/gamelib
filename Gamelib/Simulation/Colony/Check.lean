import Gamelib.Simulation.Colony.Players

/-! Checks of the data of a `Colony` without a game: names that do not exist, chains that cannot start, goods that nothing uses, needs that nothing serves and buildings without an effect.
`burden` compares the labor for all needs of one person with the time of this person. Over 100 percent, no place can feed itself. -/

namespace Gamelib.Colony

inductive Issue where
  /-- A name that no list has. `inside` tells where it is written. -/
  | unknown (inside name : String)
  | repeated (list name : String)
  /-- A building that nobody can ever pay, place or allow, or a recipe that can never run. -/
  | blocked (what name : String)
  /-- A good that nothing takes. Name goods that only the goal reads in `issues`. -/
  | unused (good : String)
  | unserved (need : String)
  | useless (kind : String)
  /-- The price is higher than any limit of the stock. -/
  | tooDear (kind good : String)
  /-- No person of the game can do the job. -/
  | nobody (job : String)
  /-- No building and no person has this shield. -/
  | bare (event shield : String)
  | range (what : String)
  deriving Repr, DecidableEq, Inhabited

variable (c : Colony)

/-- All people that the game can have. -/
def everybody : List People := c.people ++ c.arrivals.map (·.who) ++ c.events.flatMap fun e => e.acts.filterMap fun | .come p => some p | _ => none
def services : List (String × Service) := (c.kinds.flatMap fun k => k.serves.map (k.name,·)) ++ c.anywhere.map ("anywhere",·)

private def unknowns : List Issue :=
  let n := c.names
  let look (inside : String) (l : Array String) (names : List String) : List Issue := (names.filter (!l.contains ·)).map (.unknown inside)
  let recipe (inside : String) (r : Recipe) := look inside n.goods ((r.takes ++ r.gives).map (·.1)) ++ look inside n.deposits (r.digs.map (·.1)) ++ look inside n.phases (r.rates.map (·.1)) ++ look inside n.techs r.needs
  look "start" n.goods (c.stock.map (·.1)) ++ look "start" n.kinds (c.built.map (·.1)) ++ look "coin" n.goods (if c.coin == "" then [] else [c.coin]) ++
  (c.kinds.flatMap fun k => look k.name n.goods ((k.cost ++ k.upkeep ++ k.holds).map (·.1)) ++ look k.name n.kinds k.over.toList ++ look k.name n.techs k.needs ++ look k.name n.shields (k.shields.map (·.1)) ++ k.recipes.flatMap (recipe k.name)) ++
  (c.deals.flatMap fun r => recipe r.name r) ++
  (c.services.flatMap fun (k,s) => look k n.needs (s.fills.map (·.1)) ++ look k n.goods (s.uses.map (·.1)) ++ look k n.ails s.cures ++ look k n.techs s.needs) ++
  (c.techs.flatMap fun t => look t.name n.goods (t.cost.map (·.1)) ++ look t.name n.techs t.needs) ++
  (c.needs.flatMap fun x => look x.name n.phases (x.rates.map (·.1)) ++ look x.name n.ails (x.sickens.map (·.1)).toList) ++
  (c.everybody.flatMap fun p => look p.name n.jobs (p.skills.map (·.1)) ++ look p.name n.needs (p.needs.map (·.1)) ++ look p.name n.shields (p.shields.map (·.1))) ++
  (c.arrivals.flatMap fun a => look a.name n.goods (a.price.map (·.1))) ++
  c.events.flatMap fun e => e.acts.flatMap fun | .gain x _ | .lose x _ => look e.name n.goods [x] | .ill x _ => look e.name n.ails [x] | .drain x _ => look e.name n.needs [x] | _ => []

/-- What the game can reach at all. -/
structure Reach where
  goods : List String
  kinds : List String
  techs : List String
  recipes : List (String × Nat) := []
  deriving Repr, DecidableEq, Inhabited

/-- Follow all prices, inputs and technologies from the start of the game. Amounts, limits of time and hunger do not count, so a reachable good can still be too slow. -/
def reach : Reach := Id.run do
  let hands (job : String) := c.everybody.any fun p => p.works && (p.skills.lookup job).getD p.other ≠ 0
  let ground (l : Option String) (digs : Bill) := c.sites.any fun s => l.all s.tags.contains && digs.all fun (d,n) => n ≤ (s.holds.lookup d).getD 0
  let coin := c.coin != "" && (0 < c.credit || c.services.any fun (_,s) => 0 < s.price)
  let mut r : Reach := {
    goods := ((c.stock.filter (0 < ·.2)).map (·.1) ++ (if coin then [c.coin] else []) ++ c.events.flatMap fun e => e.acts.filterMap fun | .gain x _ => some x | _ => none).eraseDups
    kinds := (c.built.map (·.1)).eraseDups, techs := []}
  for _ in [0:c.goods.length+c.kinds.length+c.techs.length+1] do
    let old := r
    let has (l : Bill) := l.all fun (x,n) => n = 0 || old.goods.contains x
    let techs := (c.techs.filter fun t => t.needs.all old.techs.contains && has t.cost).map (·.name)
    let kinds := (c.kinds.filter fun k => old.kinds.contains k.name || (k.most ≠ some 0 && k.needs.all techs.contains && has k.cost && ground k.on [] && k.over.all old.kinds.contains && (k.labor = 0 || hands "build"))).map (·.name)
    let recipes := c.kinds.flatMap fun k => if !kinds.contains k.name || (0 < k.slots && !hands k.job) then [] else
      k.recipes.zipIdx.filterMap fun (x,i) => if has x.takes && x.needs.all techs.contains && ground k.on x.digs then some (x.gives,(k.name,i)) else none
    let deals := (c.deals.filter fun x => has x.takes && x.needs.all techs.contains).flatMap (·.gives)
    let tax := if c.kinds.any fun k => kinds.contains k.name && k.outside && 0 < k.wage then [c.coin] else []
    r := {goods := (old.goods ++ (recipes.flatMap (·.1) ++ deals).map (·.1) ++ tax).eraseDups, kinds, techs, recipes := recipes.map (·.2)}
    if r == old then break
  return r

/-- All problems in the data. `read` names goods that only the goals or the functions of the design use. -/
def issues (read : List String := []) : List Issue :=
  let n := c.names
  let r := c.reach
  let twice (list : String) (l : List String) : List Issue := (l.filter fun s => 1 < l.count s).eraseDups.map (.repeated list)
  let takes := (c.kinds.flatMap fun k => k.cost ++ k.upkeep ++ k.recipes.flatMap (·.takes)) ++ (c.services.flatMap (·.2.uses)) ++ c.techs.flatMap (·.cost) ++ c.deals.flatMap (·.takes) ++ c.arrivals.flatMap (·.price)
  c.unknowns ++
  twice "goods" (c.goods.map (·.name)) ++ twice "needs" (c.needs.map (·.name)) ++ twice "kinds" (c.kinds.map (·.name)) ++ twice "techs" (c.techs.map (·.name)) ++ twice "events" (c.events.map (·.name)) ++ twice "ails" (c.ails.map (·.name)) ++
  ((c.kinds.filter fun k => !r.kinds.contains k.name).map fun k => .blocked "kind" k.name) ++
  (c.kinds.flatMap fun k => if !r.kinds.contains k.name then [] else (k.recipes.zipIdx.filter fun (_,i) => !r.recipes.contains (k.name,i)).map fun (x,i) => .blocked "recipe" (if x.name == "" then s!"{k.name} {i}" else x.name)) ++
  ((c.techs.filter fun t => !r.techs.contains t.name).map fun t => .blocked "tech" t.name) ++
  ((c.goods.filter fun x => x.name != c.coin && !read.contains x.name && !takes.any (·.1 == x.name)).map (.unused ·.name)) ++
  ((c.needs.filter fun x => !c.services.any fun (k,s) => (k == "anywhere" || r.kinds.contains k) && s.fills.any fun (y,v) => y == x.name && 0 < v).map (.unserved ·.name)) ++
  ((c.kinds.filter fun k => k.recipes.isEmpty && k.serves.isEmpty && k.homes = 0 && k.holds.isEmpty && k.shields.isEmpty && k.charm = 0 && k.porters = 0 && !k.store && !c.kinds.any (·.over = some k.name)).map (.useless ·.name)) ++
  (c.kinds.flatMap fun k => k.cost.filterMap fun (x,v) => (c.goods.find? (·.name == x)).bind fun y => y.limit.bind fun m => if m < v && !c.kinds.any (fun h => h.holds.any (·.1 == x)) then some (.tooDear k.name x) else none) ++
  ((n.jobs.toList.filter fun j => (j != "build" || c.kinds.any (0 < ·.labor)) && (j != "mend" || c.kinds.any (0 < ·.wear)) && !c.everybody.any fun p => p.works && (p.skills.lookup j).getD p.other ≠ 0).map .nobody) ++
  (c.events.filterMap fun e => e.shield.bind fun s => if c.kinds.any (·.shields.any (·.1 == s)) || c.everybody.any (·.shields.any (·.1 == s)) then none else some (.bare e.name s)) ++
  ((c.levers.filter fun l => l.start < l.low || l.high < l.start).map (.range ·.name)) ++
  (if c.span = 0 then [.range "span"] else []) ++ (if c.limit = 0 then [.range "limit"] else []) ++ (if c.period = 0 then [.range "period"] else []) ++ if c.sites.isEmpty then [.range "sites"] else []

/-! ## Labor -/

/-- The least labor in minutes for one unit of each good, without ways, buildings and seasons. A good without a way to make it has no entry. -/
def prices : List (String × Rat) := Id.run do
  let mut l : List (String × Rat) := []
  for _ in [0:c.goods.length+1] do
    let now := l
    l := c.goods.filterMap fun x =>
      let ways := c.kinds.flatMap fun k => k.recipes.filterMap fun r =>
        let n := (r.gives.lookup x.name).getD 0
        if n = 0 then none else
        (r.takes.mapM fun (y,(m : Nat)) => (now.lookup y).map fun v => v*(m : Rat)).map fun (costs : List Rat) => ((if k.slots = 0 then 0 else (r.minutes : Rat))+costs.sum)/(n : Rat)
      match ways with | [] => none | a :: b => some (x.name,b.foldl min a)
    if l == now then break
  return l

/-- For each need the least minutes of labor and of service that one person of this sort needs in each tick. `none` means that no service can fill it from goods that somebody makes. -/
def care (p : People) : List (String × Option Rat) :=
  let l := c.prices
  (c.needs.filter fun n => (p.needs.lookup n.name).getD 100 ≠ 0).map fun n =>
    let ways := c.services.filterMap fun (_,s) =>
      let v := (s.fills.lookup n.name).getD 0
      if v = 0 then none else (s.uses.mapM fun (y,(m : Nat)) => (l.lookup y).map fun v => v*(m : Rat)).map fun (costs : List Rat) => (costs.sum+(s.labor : Rat)+(s.minutes : Rat))/(v : Rat)
    (n.name,match ways with | [] => none | a :: b => some ((b.foldl min a)*n.falls*((p.needs.lookup n.name).getD 100 : Nat)/100))
/-- The percent of a tick that one person needs for all own needs. Over 100 there is no steady state. `none` means that a need depends on a good that nobody makes, so the stock of the start ends one day. -/
def burden (p : People) : Option Rat := ((c.care p).mapM fun (x : String × Option Rat) => x.2).map fun (l : List Rat) => 100*l.sum/(max 1 c.span : Nat)

/-- Kinds that no game of a sample built. -/
def unbuilt (c : Colony) (l : List Report) : List String := (c.kinds.map (·.name)).filter fun k => !c.built.any (·.1 == k) && l.all fun r => !r.built.any (·.1 == k)

end Gamelib.Colony
