import Gamelib.World.Rules.FightWay
import Gamelib.World.Rules.MatterCraft

/-! A computer player for stations: it carries goods, starts jobs and works at them. It gives the same orders as a person. A team plans from what somebody waits for: a guest wants bread, so the
oven needs dough, and so the bench needs flour. Helpers walk around walls on a real way, and they pass goods over a counter to a partner if their own way is closed or too long. -/

namespace Gamelib.World.Matter
open Blockout (Vec)

private def names (s : String) : List String := ((s.splitOn ",").map (·.trimAscii.toString)).filter (· != "")
private def ours (t u : Thing) : Bool := u.side == "" || u.side == t.side
private def wantsIt (t : Thing) (g : String) : Bool := (t.fact? "wants").any fun l => (names l).contains g

/-- What the open wishes of a side need now: recipes with the number of their runs. It starts at the facts `wants` and goes back through the recipes. Goods that lie somewhere and jobs that run serve a
need first. A wanted good counts once, or as often as open wishes ask for it at this thing. -/
def plansOf (w : World) (recipes : List Craft) (side : String) (goods : List Good := []) : List (Craft × Nat) := Id.run do
  let me : Thing := {name := "",side}
  let all := w.things.zipIdx.filter fun (t,_) => !t.gone && ours me t
  let add (l : List (String × Nat)) (g : String) (n : Nat) : List (String × Nat) := if l.any (·.1 == g) then l.map fun (h,m) => (h,if h == g then m+n else m) else (g,n) :: l
  let mut stock : List (String × Nat) := []
  for (t,_) in all do
    for (g,n) in t.goods do if 0 < n && !wantsIt t g then stock := add stock g n
    if let some r := recipes.find? fun r => t.fact? "job" == some r.name && r.ready t then
      for (g,n) in r.takes do stock := stock.map fun (h,m) => (h,if h == g then m-n else m)
      for (g,n) in r.gives do stock := add stock g n
  let mut plan : List (Craft × Nat) := []
  for (t,i) in all do
    let some l := t.fact? "wants" | continue
    for g in names l do
      if fits goods w i g = 0 then continue
      let asked := w.things.countP fun u => !u.gone && u.fact? "wish" == some g && 0 < u.tie i "place"
      -- The goods that are still to get, each with the depth of its step.
      let mut open_ : List (String × Nat × Nat) := [(g,max 1 asked,0)]
      for _ in [0:40] do
        let (g,n,deep) :: rest := open_ | break
        open_ := rest
        let have_ := ((stock.find? (·.1 == g)).map (·.2)).getD 0
        stock := stock.map fun (h,m) => (h,if h == g then m-n else m)
        if n ≤ have_ || 12 < deep then continue
        let some r := recipes.find? fun r => r.gives.any (·.1 == g) && (r.at_ == "" || all.any fun (u,_) => 0 < u.base r.at_) | continue
        let one := max 1 (((r.gives.find? (·.1 == g)).map (·.2)).getD 1)
        let runs := (n - have_ + one - 1)/one
        plan := if plan.any (·.1.name == r.name) then plan.map fun (p,k) => (p,if p.name == r.name then k+runs else k) else plan ++ [(r,runs)]
        stock := add stock g (runs*one - (n - have_))
        open_ := r.takes.map (fun (h,k) => (h,k*runs,deep+1)) ++ open_
  return plan

/-- What a helper remembers: the station that it serves, the thing to which it goes, its way, the time for a new one, and things without a good way with the time until it tries them again. -/
structure Walking where
  serves : Option Id := none
  to : Id := 0
  path : Array Vec := #[]
  again : Float := 0
  shut : List (Id × Float) := []
  deriving Repr, Inhabited

/-- Go to a thing. Without a way, or with one that is `pass` meters longer than the straight line, the thing counts as shut for some seconds. -/
private def walkTo (w : World) (i j : Id) (t u : Thing) (pass : Float) (m : Walking) : Change × Walking := Id.run do
  let up := w.up t.at_
  let line := level up (u.at_ - t.at_)
  let order (d : Vec) : Change := .order {who := i,verb := "go",aim := d}
  if !w.wells.isEmpty then return (order line.unit,m)
  let mut m := m
  if m.to != j || m.again ≤ w.time then
    let l := Rules.Fight.legs w i
    let base := u.foot
    let spots := (Array.range 8).map fun k =>
      let a := Angle.radians (45*k.real)
      let d : Vec := ⟨a.cos,a.sin,0⟩
      let p := u.at_ + d.scale (edge u d + l.radius + 0.15)
      (⟨p.x,p.y,t.foot.z⟩ : Vec)
    let spots := (spots.qsort fun a b => (a - t.at_).length < (b - t.at_).length).filter fun p => (l.ground? w p.x p.y (max t.foot.z base.z)).any fun (q,_) => (q.z - t.foot.z).abs < 2.5
    let mut best : Option (Float × Array Vec) := none
    -- First with small steps through narrow gaps, and then with great ones for a long way around.
    let tries : List (Vec × Float) := (spots.toList.take 3).map (·,0.5) ++ (spots.toList.take 1).map (·,1)
    for (p,cell) in tries do
      if cell == 1 && best.isSome then break
      let (path,ok) := l.way w t.foot p cell 1200
      if ok then
        let long := ((#[t.foot] ++ path).zip path).foldl (fun s (a,b) => s + (b - a).length) 0
        if best.all (long < ·.1) then best := some (long,path)
        if long < line.length + 1 then break
    m := {m with to := j,path := (best.map (·.2)).getD #[],again := w.time + 2,shut := m.shut.filter fun (k,x) => w.time < x && k != j}
    if best.all fun (long,_) => line.length + pass < long then m := {m with shut := (j,w.time + 6) :: m.shut}
  for _ in [0:4] do if (m.path[0]?).any fun p => (p - t.foot).flat.length < 0.35 then m := {m with path := m.path.drop 1}
  let d := match m.path[0]? with | some p => level up (p - t.foot) | none => line
  return (order d.unit,m)

/-- Things with the stat `helper` serve the stations of their side, and those without a side. They know the stations and the stores of their side, also behind walls.
A station with the fact `recipe` gets this recipe again and again. Other stations get what `plansOf` needs. In this order, and the nearest station first, a helper
* brings goods that a station has made to a thing whose fact `wants` names them, if the station has the stat `store`,
* works at a job that needs hands,
* brings the ingredients for the recipe of a station from things with the stat `store`, and starts the job,
* brings a part of the ingredients to a free station while a partner still makes the rest.

Who holds the ingredients for a station chooses first. Nobody takes the ingredients of a station away from it.
Two helpers never take the same station, except to work at it, where `team` of them help each other. `slack` is the part of the ticks in which a helper does nothing, for a slower player.
With the fact `roles`, for example `bake, serve`, a helper does only these recipes, and `serve` stands for what it brings to `wants`.
A thing with the stats `store` and `counter` takes goods for a partner. A helper lays them there if its own way to the goal is closed, or more than `pass` meters longer than the straight line.
With roles it also lays there what it made for the station of a partner, if the counter is nearer than the station. -/
def helpers (recipes : List Craft) (goods : List Good := []) (reach : Float := 0.7) (team : Nat := 2) (slack : Float := 0) (pass : Float := 12) : Rule (List (Id × Walking)) :=
    .keep "helpers" (fun _ => []) fun w minds => Id.run do
  let mut out : Array Change := #[]
  let mut next := []
  let mut taken : List Id := []
  let mut dice := w.dice "helpers"
  let named := w.things.zipIdx.filterMap fun (t,i) => if t.gone then none else
    let job := (t.fact? "job").getD ""
    match recipes.find? fun r => r.name == (if job == "" then (t.fact? "recipe").getD "" else job) with
    | some r => if t.base "auto" ≤ 0 || job == "" then some (i,t,r,job != "") else none
    | none => none
  -- Free stations get the plans of each side that has helpers.
  let sides := (w.things.toList.filterMap fun t => if !t.gone && 0 < t.base "helper" then some t.side else none).eraseDups
  let planned := sides.toArray.flatMap fun side => Id.run do
    let me : Thing := {name := "",side}
    let some_ (g : String) : Nat := w.things.foldl (fun s t => if t.gone || !ours me t then s else s + t.count g) 0
    let mut given : Array (Id × Thing × Craft × Bool) := #[]
    -- Goods that a station of the plan gets already.
    let mut used : List (String × Nat) := []
    -- First the recipes with all ingredients, and then those for which a part is there, so that nobody waits with empty hands.
    let plan := plansOf w recipes side goods
    for (r,runs,whole) in plan.map (fun (r,n) => (r,n,true)) ++ plan.map fun (r,n) => (r,n,false) do
      if r.at_ == "" then continue
      for _ in [0:min runs 8] do
        let gone := used
        let there (x : String × Nat) : Bool := x.2 + gone.foldl (fun s (h,k) => if h == x.1 then s+k else s) 0 ≤ some_ x.1
        if !(if whole then r.takes.all there else r.takes.any there && !r.takes.all there) then break
        let old := given
        let found := w.things.zipIdx.foldl (init := (none : Option (Nat × Id × Thing))) fun b (t,i) =>
          if t.gone || !ours me t || w.stat i r.at_ ≤ 0 || named.any (·.1 == i) || old.any (·.1 == i) || 0 < t.base "auto" && r.ready t then b else
            -- A station that somebody with this role can get to comes first.
            let open_ := minds.any fun (k,m) => (w.thing? k).any fun h => h.side == side && ((h.fact? "roles").map names).all (·.contains r.name) && !m.shut.any fun (j,x) => j == i && w.time < x
            let has := r.takes.foldl (fun s (g,n) => s + min n (t.count g)) (if open_ then 1000 else 0)
            if b.all (·.1 < has) then some (has,i,t) else b
        let some (_,i,t) := found | break
        given := given.push (i,{t with side},r,false)
        used := r.takes.filter there ++ used
    return given
  let stations := named ++ planned
  -- Nobody takes the ingredients of a station away from it.
  let keeps (k : Id) (g : String) : Bool := stations.any fun (j,_,r,_) => j == k && r.takes.any (·.1 == g)
  let crew := (w.things.zipIdx.filter fun (t,_) => !t.gone && 0 < t.base "helper").toList
  -- Who holds the ingredients for a station chooses first.
  let holds (t : Thing) : Bool := stations.any fun (_,u,r,runs) => !runs && ours t u && !r.takes.isEmpty && r.takes.all fun (g,n) => n ≤ t.count g
  for (t,i) in crew.filter (holds ·.1) ++ crew.filter (!holds ·.1) do
    let mut m := ((minds.find? (·.1 == i)).map (·.2)).getD {}
    let (x,d) := dice.roll 1000
    dice := d
    let roles := (t.fact? "roles").map names
    let does (r : String) : Bool := roles.all (·.contains r)
    -- The laws carry out the last order just now.
    if (w.orders.any fun o => o.who == i && ["fetch","make","give"].contains o.verb) || x.real < 1000*slack then
      next := (i,m) :: next
      continue
    let shut (k : Id) : Bool := m.shut.any fun (j,x) => j == k && w.time < x
    let far (u : Thing) : Float := (u.at_ - t.at_).length
    -- The station of the last tick comes first, or else a helper between two of them never decides.
    let last := m.serves
    let some_ (r : Craft) : Bool := r.takes.all fun (g,n) => n ≤ w.things.foldl (fun s u => if u.gone || !ours t u then s else s + u.count g) 0
    let key (j : Id) (u : Thing) (r : Craft) : Float := far u + if !some_ r then 50 else if last == some j then -100 else 0
    let sorted := ((stations.filter fun (_,u,r,_) => ours t u && does r.name).map fun (j,u,r,runs) => (key j u r,j,u,r,runs)).qsort fun (x,a,_) (y,b,_) => x < y || x == y && a < b
    let sorted := sorted.map (·.2)
    let counter (u : Thing) : Bool := 0 < u.base "counter" && 0 < u.base "store"
    -- Lay a good down on the counter that is nearest to its goal.
    let aside (g : String) (u : Thing) : Option (Id × Thing) := (w.things.zipIdx.foldl (init := (none : Option (Float × Id × Thing))) fun b (c,k) =>
      if c.gone || !counter c || shut k || !ours t c || fits goods w k g = 0 then b else let d := (c.at_ - u.at_).length; if b.all (d < ·.1) then some (d,k,c) else b).map (·.2)
    let busy := taken
    -- Each job names the station that it serves, the thing to go to, and the order there.
    let work : Option (Id × Id × Thing × Order) := sorted.findSome? fun (j,u,r,runs) => do
      if runs then
        guard (!r.alone && t.base "auto" ≤ 0 && busy.count j < team && r.ready u && !shut j)
        return (j,j,u,{who := i,verb := "work"})
      guard (!busy.contains j && 0 < (if r.at_ == "" then 1 else w.stat j r.at_) && r.needs.all fun f => (t.fact? f).isSome)
      let lacks := r.takes.filterMap fun (g,n) => if u.count g < n then some (g,n - u.count g) else none
      if shut j then
        -- It cannot get there, so it brings one ingredient to a counter.
        lacks.findSome? fun (g,n) => do
          guard (!w.things.any fun c => !c.gone && counter c && n ≤ c.count g)
          let (k,c) ← aside g u
          if n ≤ t.count g then return (j,k,c,{who := i,verb := "give",what := g,amount := n.real})
          let (s,k) ← w.things.zipIdx.find? fun (s,k) => !s.gone && k != i && k != j && !shut k && 0 < s.base "store" && !counter s && n ≤ s.count g && ours t s && !keeps k g
          return (j,k,s,{who := i,verb := "fetch",what := g,amount := n.real})
      else
      let missing := lacks.filter fun (g,n) => t.count g < n
      if missing.isEmpty then return (j,j,u,{who := i,verb := "make",what := r.name})
      let fetch := missing.findSome? fun (g,n) => do
        let n := n - t.count g
        let all := (w.things.zipIdx.filter fun (s,k) => !s.gone && k != i && k != j && !shut k && 0 < s.base "store" && 0 < s.count g && ours t s && !keeps k g).qsort
          fun (a,k) (b,m) => far a < far b || far a == far b && k < m
        -- Goods that somebody else waits for only if there is no other source.
        let stores := all.filter fun (s,_) => !wantsIt s g
        let (s,k) ← (if stores.isEmpty then all else stores)[0]?
        guard (0 < fits goods w i g)
        return (j,k,s,{who := i,verb := "fetch",what := g,amount := n.real})
      -- A partner has the rest, so it brings what it holds.
      fetch.or ((lacks.find? fun (g,_) => 0 < t.count g).map fun (g,n) => (j,j,u,{who := i,verb := "give",what := g,amount := (min n (t.count g)).real}))
    -- What is ready goes to who waits for it, before anything new.
    let bring : Option (Id × Id × Thing × Order) := do
      guard (does "serve")
      -- Away with what is done: first what is in the bag, and then what lies in a station.
      let made (g : String) : Bool := recipes.any fun r => r.gives.any (·.1 == g)
      let goal (g : String) (not : Id) : Option (Id × Thing) := ((w.things.zipIdx.find? fun (s,k) =>
        !s.gone && k != not && k != i && wantsIt s g && ours t s && 0 < fits goods w k g)).map fun (s,k) => (k,s)
      match t.goods.findSome? fun (g,n) => if made g && 0 < n then (goal g i).map fun x => (g,n,x) else none with
      | some (g,n,k,s) =>
        let (k,s) := if shut k then (aside g s).getD (k,s) else (k,s)
        return (k,k,s,{who := i,verb := "give",what := g,amount := (min n (fits goods w k g)).real})
      | none =>
        let from_ := (w.things.zipIdx.filter fun (u,j) => !u.gone && ours t u && 0 < u.base "store" && j != i && !busy.contains j && !shut j && (u.fact? "job").getD "" == "").qsort
          fun (u,a) (v,b) => far u < far v || far u == far v && a < b
        from_.findSome? fun (u,j) => do
          let (g,n) ← u.goods.find? fun (g,n) => 0 < n && made g && !wantsIt u g && (goal g j).any fun (k,s) => !shut k || !counter u && (aside g s).isSome
          guard (0 < fits goods w i g)
          return (j,j,u,{who := i,verb := "fetch",what := g,amount := n.real})
    -- With roles, it brings what it made for the station of a partner to a counter on the way.
    let job := (bring.or work).or do
      let _ ← roles
      stations.toList.findSome? fun (j,u,r,runs) => do
        guard (!runs && ours t u && !does r.name)
        r.takes.findSome? fun (g,n) => do
          guard (u.count g < n && (recipes.any fun q => does q.name && q.gives.any (·.1 == g)) && !w.things.any fun c => !c.gone && counter c && n ≤ c.count g)
          let (k,c) ← aside g u
          if n ≤ t.count g then return (k,k,c,{who := i,verb := "give",what := g,amount := n.real})
          let (s,x) ← w.things.zipIdx.find? fun (s,x) => !s.gone && x != i && x != j && !shut x && 0 < s.base "store" && !counter s && n ≤ s.count g && ours t s && !wantsIt s g && !keeps x g
          guard ((c.at_ - s.at_).length < (u.at_ - s.at_).length)
          return (x,x,s,{who := i,verb := "fetch",what := g,amount := n.real})
    if let some (j,k,u,o) := job then
      taken := j :: taken
      m := {m with serves := some j}
      if reaches w i k reach then out := out.push (.order {o with target := some k}) else
        let partner := w.things.zipIdx.any fun (v,j) => j != i && !v.gone && 0 < v.base "helper" && v.side == t.side
        let (c,m') := walkTo w i k t u (if partner && w.things.any fun c => !c.gone && counter c && ours t c then pass else 1e9) m
        m := m'
        out := out.push c
    next := (i,m) :: next
  return (out,next)

end Gamelib.World.Matter
