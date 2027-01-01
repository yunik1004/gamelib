import Gamelib.World.Rules.MatterCraft
import Gamelib.World.Rules.MatterWay

/-! A computer player that gets goods out of a land by itself: it digs, makes tools, puts stations down and crafts, until it has what it wants. It eats, lights its way, strikes what attacks it and
hides in the night.
It gives the same orders as a person: `go`, `jump`, `dig`, `pour`, `make`, `work`, `fetch`, `build`, `wear` and `eat`.

It knows the recipes and which material gives a good, as a handbook tells it. Of the land it knows only what it has seen, and its way leads through that: around walls, over steps, down shafts, through
tunnels that it digs, and up over blocks that it puts down. Without a known place it goes on in a direction by chance, and downward if the good lies in the deep.

Limits: it sees a material up to `view` meters away at once, but it notices a cave only with its looks. Near a planet it goes straight on. After `patience` seconds without success at a place it tries
another one. It does not run away and does not swim on purpose. -/

namespace Gamelib.World.Matter
open Blockout (Vec)

/-- Where a good comes from: the fact `stuff` of a land or a block, a `tool` that must be in the bag, and whether it lies `deep` under the ground. -/
structure Source where
  good : String
  stuff : String
  tool : String := ""
  deep : Bool := false
  deriving Repr, Inhabited

/-- The next step to a good. `stuck` names a good that nobody can get. -/
inductive Step where
  | dig (s : Source)
  | make (r : Craft)
  /-- Put the good down as a station with this stat. -/
  | put (station good : String) (half : Float)
  | stuck (good : String)
  deriving Inhabited

/-- Find the first step to `n` of a good: dig it, get the tool for it, make it, get what the recipe needs, or get the station. `near` tells whether a station with this stat is known, and `stations`
gives the good that becomes a station. `none` means that the bag already holds enough. -/
def stepTo (recipes : List Craft) (sources : List Source) (stations : List (String × String × Float)) (near : String → Bool) (held : String → Nat)
    (good : String) (n : Nat) : (fuel : Nat := 24) → Option Step
  | 0 => some (.stuck good)
  | fuel+1 =>
    if n ≤ held good then none else
    let want (g : String) (n : Nat) := stepTo recipes sources stations near held g n fuel
    match sources.find? (·.good == good) with
    | some s => if s.tool == "" then some (.dig s) else (want s.tool 1).or (some (.dig s))
    | none => match recipes.find? fun r => r.gives.any (·.1 == good) with
      | none => some (.stuck good)
      | some r =>
        let one := max 1 (((r.gives.find? (·.1 == good)).map (·.2)).getD 1)
        let runs := (n - held good + one - 1)/one
        -- The station first, because its parts could use up the ingredients.
        let station := if r.at_ == "" || near r.at_ then none else match stations.find? (·.1 == r.at_) with
          | none => some (.stuck r.at_)
          | some (_,g,half) => (want g 1).or (some (.put r.at_ g half))
        station.or ((r.takes.findSome? fun (g,k) => want g (k*runs)).or (some (.make r)))

/-- The habits of a miner.
* `view` is how far it sees and `reach` the length of its arm in meters, which must not be longer than that of the rules `dig`, `cells` and `craft`. `patience` is in seconds.
* `at_` and `cell` are the corner and the edge of the cells of the land, for its ways. `way` is how it moves through them.
* `stairs` lists goods that it may put down as blocks by the order `pour`, for stairs, bridges and the lid of its hole.
* `goods` tells what is food. It eats when a meter falls below the part `eats`, and without food it gets some first.
* `night` is the first and the last hour that it spends in a hole with a lid, by the thing with the stat `day`.
* `lamp` is a good that `build` puts down where the own meter `light` is below the last number, with half of its height.
* `arms` is a verb with its reach in meters against enemies up to 6 meters away. Somebody with the fact `mind` leaves the fight to this mind.
* `hot` lists kinds of areas that it never enters. -/
structure Miner where
  view : Float := 24
  reach : Float := 0.8
  patience : Float := 8
  at_ : Vec := {}
  cell : Float := 1
  way : Digs := {}
  stairs : List String := []
  goods : List Good := []
  eats : Float := 0.4
  night : Option (Float × Float) := none
  lamp : Option (String × Float × Float) := none
  arms : Option (String × Float) := none
  hot : List String := ["fire"]
  deriving Inhabited

/-- What one miner remembers: the land that it has seen, the piece that it wants, since when it has no success, its goods then, pieces that it gave up, where it searches and until when, its way with
the goal and the time for a new one, the cell in which its hole began, and the cell that it digs with the time since then. -/
structure Digger where
  known : Known := {}
  spot : Option Vec := none
  since : Float := 0
  had : Nat := 0
  was : Spot := (0,0,0)
  skip : List Vec := []
  to : Option Vec := none
  turn : Float := 0
  path : List Spot := []
  goal : Spot := (0,0,0)
  again : Float := 0
  hole : Option Spot := none
  digs : Spot × Float := ((0,0,0),0)
  deriving Inhabited

private def nearest (t : Thing) (p : Part) (from_ : Vec) : Vec := match p.shape with
  | .box s =>
    let f := p.place t
    let q := f.toLocal from_
    let clip (x h : Float) : Float := max (0.02-h) (min (h-0.02) x)
    f.toWorld ⟨clip q.x (s.x/2),clip q.y (s.y/2),clip q.z (s.z/2)⟩
  | _ => (p.place t).at_

private def goal? (s : String) : Option (Nat × String) := match s.splitOn " " with
  | n :: g :: rest => n.toNat?.map (·," ".intercalate (g :: rest))
  | _ => none

/-- Go in a direction without a map: over a step, and through what stands there. -/
private def straight (w : World) (i : Id) (t : Thing) (d : Vec) : Array Change := Id.run do
  let up := w.up t.at_
  let own (k : Id) : Bool := root w.things k == root w.things i
  let order (verb : String) (aim : Vec := {}) : Change := .order {who := i,verb,aim}
  let d := (level up d).unit
  let out := #[order "go" d]
  let size := edge t d
  if (w.ray (t.at_ + d.scale (size + 0.4)) (-up) (t.stand + 4) own).isNone then return #[]
  let ahead (p : Vec) : Option Sight := w.ray p d (size + 0.35) own
  if (ahead t.at_).isSome then return out.push (order "dig" d)
  if (ahead (t.foot + up.scale (t.legs + 0.1))).isNone then return out
  -- There is room over the step, or else its roof must go.
  match ahead (t.at_ + up.scale (edge t up + 0.5)) with
  | some s => return out.push (order "dig" (s.at_ + d.scale 0.05 - t.at_))
  | none => return out.push (order "jump")

/-- Go on along a way through the known land to a cell with `goal`, or straight on if there is none. -/
private def travel (c : Miner) (w : World) (i : Id) (t : Thing) (m : Digger) (to : Vec) (goal : Known → Spot → Bool) : Array Change × Digger := Id.run do
  let k := m.known
  let up := w.up t.at_
  let order (verb : String) (aim : Vec := {}) (what : String := "") : Change := .order {who := i,verb,aim,what}
  if !w.wells.isEmpty then return (straight w i t (to - t.at_),m)
  let here := k.spot (t.foot + up.scale (0.1*c.cell))
  let fill := c.stairs.find? fun g => 0 < t.count g
  let way := {c.way with stairs := fill.isSome}
  let aim := k.spot to
  let mut m := m
  if let some n := m.path.findIdx? (· == here) then m := {m with path := m.path.drop (n+1)}
  let lost := m.path.head?.all fun n => 1 < (n.far here).1
  if m.goal != aim || m.again ≤ w.time || lost && m.again ≤ w.time + 1.5 then
    m := {m with path := (k.way? way here aim (goal k)).getD [],goal := aim,again := w.time + 2}
  let some n := m.path.head? | return (if goal k here then #[] else straight w i t (to - t.at_),m)
  match k.need way here n with
  | .clear e =>
    let d := k.middle e - t.at_
    if m.digs.1 != e then m := {m with digs := (e,w.time)}
    else if c.patience ≤ w.time - m.digs.2 then
      -- No success: this material is too hard.
      let hard := (w.ray t.at_ d.unit (d.length + c.cell) fun j => root w.things j == root w.things i).bind fun s => (w.things[s.id]?).bind (·.fact? "stuff")
      let firm := hard.toList ++ k.firm
      return (#[],{m with path := [],again := 0,digs := (e,w.time),known := {k with firm,map := k.map.insert e .firm}})
    return (#[order "dig" d],m)
  | .fill e => match fill with
    | some g => return (#[order "pour" (k.middle e - t.at_) g],m)
    | none => return (#[],{m with path := []})
  | .go =>
    -- Look down before the step. Where no ground is, the map gets a hole.
    let down := c.way.drop + 1
    if (w.ray (k.middle n) (-up) ((down.real + 0.4)*c.cell) fun j => root w.things j == root w.things i).isNone && (w.areasAt "water" (k.middle n)).isEmpty then
      let map := (List.range (down+1)).foldl (fun m e => m.insert (n.up (-e-1)) Seen.open_) k.map
      return (#[],{m with path := [],again := 0,known := {k with map}})
    let d := level up (k.middle n - t.at_)
    let out := #[order "go" (d.unit.scale (min 1 (d.length/(0.3*c.cell))))]
    return (if here.2.2 < n.2.2 && t.support.isSome && d.length < 1.3*c.cell then out.push (order "jump") else out,m)

/-- Things with the fact `goal`, for example `3 plank`, work until they have so many of this good.
`stations` lists a stat of stations, the good that `build` puts down for it, and half of its height in meters.
What a station has made stays in it, so give it the stat `store` for the rule `store`. The event `stuck` names a good that nobody can get. -/
def miners (recipes : List Craft) (sources : List Source) (stations : List (String × String × Float) := []) (c : Miner := {}) :
    Rule (List (Id × Digger)) := .keep "miners" (fun _ => []) fun w minds => Id.run do
  let mut out : Array Change := #[]
  let mut next := []
  let mut dice := w.dice "miners"
  let hour := (w.things.findSome? fun t => if !t.gone && 0 < t.base "day" then t.meter? "hour" else none).map (·.value)
  let night := c.night.any fun (a,b) => hour.any fun h => if a ≤ b then a ≤ h && h < b else a ≤ h || h < b
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.facts.isEmpty || w.stat i "act" 1 ≤ 0 then continue
    let some (n,good) := (t.fact? "goal").bind goal? | continue
    let mut m := ((minds.find? (·.1 == i)).map (·.2)).getD {known := {at_ := c.at_,cell := c.cell}}
    let (a,d) := dice.roll 360
    dice := d
    let up := w.up t.at_
    let own (k : Id) : Bool := root w.things k == root w.things i
    let order (verb : String) (aim : Vec := {}) (target : Option Id := none) (what : String := "") (amount : Float := 1) : Change := .order {who := i,verb,aim,target,what,amount}
    let eye := t.at_ + up.scale (0.8*edge t up)
    -- Somebody who still falls to the land at the start has seen nothing.
    if t.support.isNone && m.known.map.isEmpty && w.wells.isEmpty then continue
    let acted := w.events.any fun e => e.who == some i && (e.kind == "dug" || e.kind == "poured" || e.kind == "built")
    if w.wells.isEmpty && (acted || m.known.map.isEmpty || (w.steps + i) % w.ticks 0.5 == 0) then m := {m with known := m.known.look w i eye c.view 40 (w.steps/w.ticks 0.5) c.hot}
    let here := m.known.spot (t.foot + up.scale (0.1*c.cell))
    if acted || here != m.was then m := {m with since := w.time,was := here}
    -- Enemies first.
    if let some (verb,far) := c.arms then
      let foe := w.things.zipIdx.foldl (init := (none : Option (Float × Vec))) fun b (u,j) =>
        if u.gone || u.parts.isEmpty || !(u.meter? "health").isSome || !w.hostile i j then b else
          let d := u.at_ - t.at_
          if d.length ≤ 6 && b.all (d.length < ·.1) && w.sees i j then some (d.length,d) else b
      if let some (x,d) := foe then
        if (t.fact? "mind").isNone then out := out ++ (if x ≤ far then #[order verb d.unit] else straight w i t d)
        next := (i,m) :: next
        continue
    -- A meter is low: eat, or get something to eat.
    let low := t.meters.filter fun (_,x) => x.value < x.least + c.eats*(x.most - x.least)
    let foods := c.goods.filter fun g => g.food.any fun (k,x) => 0 < x && low.any (·.1 == k)
    if let some g := foods.find? fun g => 0 < t.count g.name then
      if w.steps % w.ticks 0.5 == 0 then out := out.push (order "eat" {} none g.name)
    let station (stat : String) : Option (Id × Thing) := (w.things.zipIdx.foldl (init := (none : Option (Float × Id × Thing))) fun b (u,j) =>
      if u.gone || u.stats.isEmpty || u.base stat ≤ 0 || u.parts.isEmpty then b else
        let far := (u.at_ - t.at_).length
        if far ≤ c.view && b.all (far < ·.1) && (reaches w i j c.reach || w.sees i j) then some (far,j,u) else b).map (·.2)
    let plan (g : String) (n : Nat) := stepTo recipes sources stations (fun s => (station s).isSome) t.count g n
    let food := if foods.any fun g => 0 < t.count g.name then none else foods.find? fun g => !((plan g.name 1) matches some (.stuck _))
    let (good,n) := match food with | some g => (g.name,1) | none => (good,n)
    -- The night in a hole with a lid.
    if night && w.wells.isEmpty && food.isNone then
      let high : Int := c.way.high
      if m.hole.isNone && t.support.isSome then
        if (w.ray eye up 50 own).isNone then m := {m with hole := some here,path := []}
      if let some top := m.hole then
        let lid := top.up (-1)
        if top.2.2 - high - 1 < here.2.2 then out := out.push (order "dig" (-up))
        else if m.known.map[(here.1,here.2.1,lid.2.2)]? == some .open_ then
          if let some g := c.stairs.find? fun g => 0 < t.count g then out := out.push (order "pour" (m.known.middle (here.1,here.2.1,lid.2.2) - t.at_) none g)
        next := (i,m) :: next
        continue
    else if m.hole.isSome then m := {m with hole := none,path := [],again := 0}
    if let some (g,half,least) := c.lamp then
      if 0 < t.count g && (t.meter? "light").any (·.value < least) && t.support.isSome && w.steps % w.ticks 1 == 0 then
        let side := (upright {} a.real up).ex
        out := out.push (order "build" (side.scale (edge t side + half + 0.05) + up.scale ((t.foot - t.at_).dot up + half)) none g)
    let beside (u : Thing) (k : Known) (s : Spot) : Bool := away u (k.middle s + up.scale (t.stand - 0.5*c.cell)) ≤ t.reach + 0.7*c.reach
    -- First take what a station near by has made.
    let ready := w.things.zipIdx.findSome? fun (u,j) => if u.gone || u.goods.isEmpty || w.stat j "store" ≤ 0 || c.view < (u.at_ - t.at_).length || (u.fact? "job").getD "" != "" then none else
      (u.goods.find? fun (g,_) => recipes.any fun r => r.at_ != "" && 0 < u.base r.at_ && r.gives.any (·.1 == g)).bind fun (g,k) => if w.sees i j || reaches w i j c.reach then some (j,u,g,k) else none
    if let some (j,u,g,k) := ready then
      if (plan good n).isSome then
        if reaches w i j c.reach then out := out.push (order "fetch" {} (some j) g k.real) else
          let (o,m') := travel c w i t m u.at_ (beside u)
          out := out ++ o
          m := m'
        next := (i,m) :: next
        continue
    match plan good n with
    | none => m := {m with spot := none}
    | some (.stuck g) => if w.steps % w.ticks 5 == 0 then out := out.push (.event {kind := "stuck",who := some i,at_ := t.at_,what := g})
    | some (.put _ g half) => if w.steps % w.ticks 0.5 == 0 then
        let side := (upright {} a.real up).ex
        out := out.push (order "build" (side.scale (edge t side + half*1.5 + 0.1) + up.scale ((t.foot - t.at_).dot up + half)) none g)
    | some (.make r) =>
      match if r.at_ == "" then some (i,t) else station r.at_ with
      | none => pure ()
      | some (j,u) =>
        let target := if j == i then none else some j
        if j != i && !reaches w i j c.reach then
          let (o,m') := travel c w i t m u.at_ (beside u)
          out := out ++ o
          m := m'
        else out := out.push (if (u.fact? "job").getD "" == r.name then order "work" {} target else order "make" {} target r.name)
    | some (.dig s) =>
      if s.tool != "" && !t.facts.any fun (k,v) => k.startsWith "worn:" && v == s.tool then out := out.push (order "wear" {} none s.tool)
      let count := t.goods.foldl (fun c (_,k) => c+k) 0
      if count != m.had then m := {m with had := count,since := w.time,skip := m.skip.take 8}
      if m.spot.isSome && c.patience ≤ w.time - m.since then m := {m with skip := m.spot.toList ++ m.skip,spot := none,since := w.time,path := []}
      -- Look around: the nearest visible piece of the material.
      if m.spot.isNone || (w.steps + i) % w.ticks 0.5 == 0 then
        let skip := m.skip
        let all := w.things.zipIdx.flatMap fun (u,j) => if u.gone || u.fact? "stuff" != some s.stuff || c.view + u.reach < (u.at_ - t.at_).length then #[] else
          u.parts.filterMap fun p => let q := nearest u p t.at_; let far := (q - t.at_).length
            if far ≤ c.view && skip.all fun o => 1 < (o - q).length then some (far,q,j) else none
        let found := ((all.qsort fun a b => a.1 < b.1).extract 0 16).find? fun (far,q,j) => (w.ray t.at_ (q - t.at_).unit (far + 0.1) own).any (·.id == j)
        m := match found with
          | some (_,q,_) => {m with spot := some q,since := if m.spot.isNone then w.time else m.since}
          -- It goes on to a piece that it has seen before.
          | none => if m.spot.any fun q => (q - t.at_).length ≤ c.reach + t.reach then {m with spot := none} else m
      match m.spot with
      | some q =>
        let d := q - t.at_
        if d.length ≤ c.reach + t.reach - 0.05 then out := out.push (order "dig" d) else
          let (o,m') := travel c w i t m q fun k s => (q - (k.middle s + up.scale (t.stand - 0.5*c.cell))).length ≤ c.reach + t.reach - 0.3
          out := out ++ o
          m := m'
      | none =>
        -- Search: go to the last known ground in a direction by chance, and from there on. What lies deep asks for a shaft.
        if m.turn ≤ w.time || c.patience ≤ w.time - m.since || m.to.all fun p => ((m.known.spot p).far here).1 ≤ 1 then
          let dir := (upright {} a.real up).ex
          let best := m.known.map.fold (init := (none : Option (Float × Spot))) fun b s x =>
            if x != .open_ || !(m.known.map[s.up (-1)]? matches some .soft | some .firm) then b else
              let far := (m.known.middle s - t.at_).dot dir
              if b.all (·.1 < far) then some (far,s) else b
          let to := (best.map fun (_,s) => m.known.middle s).getD (t.at_ + dir.scale 8)
          m := {m with to := some (if s.deep then to + dir.scale (4*c.cell) - up.scale (6*c.cell) else to),turn := w.time + 3*c.patience,since := w.time,path := []}
        let to := m.to.getD t.at_
        let (o,m') := travel c w i t m to fun k s => let (a,b) := (k.spot to).far s; a ≤ 1 && b ≤ 1
        out := out ++ o
        m := m'
    next := (i,m) :: next
  return (out,next)

end Gamelib.World.Matter
