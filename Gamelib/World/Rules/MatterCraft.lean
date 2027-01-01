import Gamelib.World.Rules.MatterGoods

/-! Jobs that turn goods into other goods or into things, and the power for machines. One rule serves the own hands, a kitchen, a workshop, a factory, a smelter that runs alone, food that burns in the
oven, and a generator that eats coal.

A station is any thing with the stat that a recipe names in `at_`, for example `oven`. The value is its speed. Without `at_` the own hands are enough, and then the worker is the station.
The ingredients lie in the station during the whole job. At the end they become the results in one deal, so nothing gets lost or appears twice, and a job whose ingredients somebody takes away stands
still.

Orders: `make` with a recipe in `what` and a station in `target` brings the missing ingredients from the bag of the worker to the station and starts the job. `work` at `target` helps on.
Each
helper adds the speed of the stat `craft` (1). A recipe with `alone` goes on without anybody after its start. A station with the stat `auto` starts by itself: the recipe of its fact `recipe`, or
the first one
in the list whose ingredients are there. So write a recipe after which food is ruined as a slow recipe that takes the food.

The fact `halt` tells why a station with the stat `auto` stands still: `starved` without ingredients, `full` without room for the results, or `dark` without power or fuel. It is empty while it works.

Everybody can read the running job: the fact `job` is the recipe, and the meter `job` holds the seconds of work that are done and needed. -/

namespace Gamelib.World.Matter
open Blockout (Vec Frame)

/-- One recipe. `seconds` is the work of one pair of hands. `needs` is a fact that the worker must know. `spends` lists meters of the station and what the work of one second takes from them.
`builds` lists things that come to stand before the station. With a `pattern` the goods must lie in this order in the places of the station, see `shows` and the rule `places`. -/
structure Craft where
  name : String
  takes : List (String × Nat) := []
  gives : List (String × Nat) := []
  at_ : String := ""
  seconds : Float := 1
  alone : Bool := false
  needs : Option String := none
  spends : List (String × Float) := []
  builds : List Thing := []
  pattern : List (List String) := []
  deriving Inhabited

/-- A recipe that takes one good from each place of a pattern. -/
def Craft.laid (name : String) (pattern : List (List String)) (gives : List (String × Nat)) (at_ : String) (seconds : Float := 1) : Craft :=
  let l := pattern.flatten.filter (· != "")
  {name,gives,at_,seconds,pattern,takes := l.eraseDups.map fun g => (g,l.count g)}

/-- The station has all ingredients, in the right places if the recipe has a pattern. -/
def Craft.ready (r : Craft) (t : Thing) : Bool := (r.takes.all fun (g,n) => n ≤ t.count g) && (r.pattern.isEmpty || shows t r.pattern)

/-- The results fit into the station after the ingredients are gone. -/
def Craft.room (r : Craft) (goods : List Good) (b : Bag) (held : List (String × Nat)) : Bool :=
  let rest := held.map fun (g,n) => (g,n - ((r.takes.find? (·.1 == g)).map (·.2)).getD 0)
  (r.gives.foldl (init := some rest) fun l (g,n) => l.bind fun l =>
    if b.fits goods l g < n then none else some ((g,n + ((l.find? (·.1 == g)).map (·.2)).getD 0) :: l.filter (·.1 != g))).isSome

def craft (recipes : List Craft) (goods : List Good := []) (reach : Float := 0.8) : Rule Unit := .of "craft" fun w => Id.run do
  let mut out : Array Change := #[]
  let speed (i : Id) (r : Craft) : Float := if r.at_ == "" then 1 else w.stat i r.at_
  let start (i : Id) (r : Craft) : Array Change := #[.learn i "job" r.name,.meter i "job" (some ⟨0,max 1e-3 r.seconds,0⟩)]
  let mut begun : List Id := []
  let mut help : List (Id × Float) := []
  for o in acts w do
    if o.verb != "make" && o.verb != "work" then continue
    let some t := w.thing? o.who | continue
    let i := o.target.getD o.who
    let some s := w.thing? i | continue
    let mut job := (s.fact? "job").getD ""
    if o.verb == "make" && !begun.contains i then
      let some r := recipes.find? (·.name == o.what) | continue
      if job == r.name then pure () else
      let lacks := r.takes.filterMap fun (g,n) => if s.count g < n then some (g,n - s.count g) else none
      let b := bagOf w i s
      let fit := i == o.who || (lacks.foldl (init := some s.goods) fun l (g,n) => l.bind fun l =>
        if b.fits goods l g < n then none else some ((g,n + ((l.find? (·.1 == g)).map (·.2)).getD 0) :: l.filter (·.1 != g))).isSome
      if speed i r ≤ 0 || r.needs.any (fun f => (t.fact? f).isNone) || !fit || !r.pattern.isEmpty && !r.ready s || (if i == o.who then !lacks.isEmpty else lacks.any fun (g,n) => t.count g < n) ||
          !reaches w o.who i reach then
        out := out.push (.event {kind := "refused",who := some o.who,whom := some i,at_ := t.at_,what := o.what})
        continue
      begun := i :: begun
      out := out.push (.pay (lacks.map fun (g,n) => ⟨some o.who,some i,g,n⟩) (start i r))
    else if o.verb == "work" && reaches w o.who i reach then
      -- Work at a station without a job starts the first one that is ready.
      if job == "" && !begun.contains i then
        if let some r := recipes.find? fun r => 0 < speed i r && r.ready s && !r.takes.isEmpty && r.needs.all fun f => (t.fact? f).isSome then
          begun := i :: begun
          out := out ++ start i r
          job := r.name
      if job != "" then help := (i,w.stat o.who "craft" 1*w.pace o.who) :: help
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || begun.contains i then continue
    let job := (t.fact? "job").getD ""
    let auto := 0 < t.base "auto"
    let halt (why : String) : Array Change := if auto && (t.fact? "halt").getD "" != why then #[.learn i "halt" why] else #[]
    if job == "" then
      if auto then
        let fixed := (t.fact? "recipe").getD ""
        if let some r := recipes.find? fun r => (if fixed == "" then true else r.name == fixed) && r.at_ != "" && 0 < t.base r.at_ && r.ready t then out := out ++ start i r
        else out := out ++ halt "starved"
      continue
    let some r := recipes.find? (·.name == job) | continue
    let some m := t.meter? "job" | continue
    let stop : Array Change := #[.learn i "job" "",.meter i "job" none]
    if !r.ready t then
      if auto then out := out ++ stop
      continue
    if m.most - 1e-6 ≤ m.value then
      if r.room goods (bagOf w i t) t.goods then
        let gifts : List Gift := (r.takes.map fun (g,n) => ⟨some i,none,g,n⟩) ++ r.gives.map fun (g,n) => ⟨none,some i,g,n⟩
        let size (u : Thing) (d : Vec) : Float := edge {u with frame := t.frame} d
        let up := w.up t.at_
        let new := r.builds.map fun u => Change.spawn {u with
          side := if u.side == "" then t.side else u.side
          velocity := t.velocity
          frame := {t.frame with at_ := t.at_ + t.frame.ex.scale (edge t t.frame.ex + size u (-t.frame.ex) + 0.1) + up.scale (max 0 (size u (-up) + (t.foot - t.at_).dot up + 0.02))}}
        out := out.push (.pay gifts (stop ++ new.toArray ++ #[.event {kind := "made",who := some i,at_ := t.at_,what := r.name}]))
      else out := out ++ halt "full"
      continue
    let hands := help.foldl (fun s (j,v) => if j == i then s + v else s) (if r.alone || auto then 1 else 0)
    let live := if 0 < t.base "draw" then min 1 (w.stat i "live" 1) else 1
    let work := hands*speed i r*live*w.tick*w.pace i
    if work ≤ 0 || r.spends.any fun (k,_) => t.level k ≤ 0 then
      out := out ++ halt "dark"
      continue
    out := out ++ halt ""
    out := out.push (.fill i "job" work)
    for (k,x) in r.spends do out := out.push (.fill i k (-x*work))
  return out

/-- Share the power of a net. Things with the same fact `net` belong together. The stat `yields` gives watts and `draw` needs watts. The mark `live` tells each consumer which part of its need it gets.
Something with the stat `auto` counts only while it has a job, and with the fact `on` equal to `no` nothing counts. So a generator is a station whose recipe uses up fuel. -/
def mains : Rule Unit := .of "mains" fun w => Id.run do
  let mut nets : List (String × Float × Float) := []
  let mut users : Array (Id × String) := #[]
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.stats.isEmpty then continue
    let (gives,needs) := (t.base "yields",t.base "draw")
    if gives ≤ 0 && needs ≤ 0 then continue
    let net := (t.fact? "net").getD s!"{i}"
    let works := t.fact? "on" != some "no" && (t.base "auto" ≤ 0 || ((t.fact? "job").getD "") != "")
    let (a,b) := if works then (w.stat i "yields",w.stat i "draw") else (0,0)
    nets := match nets.find? (·.1 == net) with
      | some _ => nets.map fun (n,x,y) => if n == net then (n,x+a,y+b) else (n,x,y)
      | none => (net,a,b) :: nets
    if 0 < needs then users := users.push (i,net)
  return users.map fun (i,net) => match nets.find? (·.1 == net) with
    | some (_,a,b) => .mark {who := i,stat := "live",times := if b ≤ 0 then (if 0 < a then 1 else 0) else min 1 (a/b)}
    | none => .mark {who := i,stat := "live",times := 0}

/-- Belts, pipes and chutes that pass goods on. A holder with the stat `belt` sends so many units in a second to the things at the other ends of its ties `flow`, one after the other.
* If its fact `only ID` names a good, this good goes only to the holder with that number, and the holder gets nothing else. So a belt sorts.
* A receiver takes only the goods in its fact `wants`, for example `ore, coal`, if it has one. The stats of its bag limit the amount. A full receiver stops the belt, and then the belts before it.

The memory holds the part of the next unit and whose turn it is. Things that lie on a moving surface need no rule: give the part a `belt`. -/
def convey (goods : List Good := []) : Rule (List (Id × Float × Nat)) := .keep "convey" (fun _ => []) fun w s => Id.run do
  let mut out : Array Change := #[]
  let mut next := []
  -- What has left and reached each holder in this tick.
  let mut left : List (Id × String) := []
  let mut came : List (Id × String) := []
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    -- A unit stays on an empty belt for its whole time.
    if t.gone || t.base "belt" ≤ 0 || t.goods.isEmpty then continue
    let (_,old,first) := (s.find? (·.1 == i)).getD (i,0,0)
    let gain := w.stat i "belt"*w.tick*w.pace i
    let mut credit := min (1 + gain) (old + gain)
    let mut turn := first
    let ways := t.ties.toArray.filterMap fun (j,axis,v) => if axis == "flow" && 0 < v then some (j,t.fact? s!"only {j}") else none
    for _ in [0:8] do
      if credit < 1 - 1e-6 then break
      let gone := left
      let new := came
      let begin_ := turn
      let found := t.goods.findSome? fun (g,n) =>
        if n ≤ gone.count (i,g) then none else
        let only := ways.any fun (_,own) => own == some g
        (List.range ways.size).findSome? fun k => do
          let k := (begin_ + k) % ways.size
          let (j,own) ← ways[k]?
          guard (if only then own == some g else own.isNone)
          let u ← w.thing? j
          guard ((u.fact? "wants").all fun l => ((l.splitOn ",").map (·.trimAscii.toString)).contains g)
          let bag := new.foldl (init := u.goods) fun l (a,b) => if a != j then l else (b,1 + ((l.find? (·.1 == b)).map (·.2)).getD 0) :: l.filter (·.1 != b)
          guard (0 < (bagOf w j u).fits goods bag g)
          return (g,k,j)
      let some (g,k,j) := found | break
      out := out.push (.deal [⟨some i,some j,g,1⟩])
      left := (i,g) :: left
      came := (j,g) :: came
      credit := credit - 1
      turn := k + 1
    next := (i,credit,turn) :: next
  return (out,next)

end Gamelib.World.Matter
