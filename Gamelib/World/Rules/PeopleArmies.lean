import Gamelib.World.Rules.PeopleBase

/-! Armies, caravans and other groups that travel as one thing, roads, supply and battles between whole troops.

A troop is an ordinary thing with a body, the stat `troop`, and `health` for its strength, so it walks, rides, swims and takes each hit like everybody else. One meter of the world can stand for a
longer way on a map: then the caller makes `walk` smaller.
The battle has no lines and no single soldiers. -/

namespace Gamelib.World.Rules.People
open Blockout (Vec)

/-- The cheapest way over roads. A road is the tie `road` from one thing to another, and its value multiplies the length. It goes in both directions. The answer begins at `a`. At most
`w.things.size` places are looked at. -/
def route (w : World) (a b : Id) : Option (List Id) := Id.run do
  let at_ (i : Id) : Vec := ((w.thing? i).map (·.at_)).getD {}
  let roads := w.things.zipIdx.foldl (init := (#[] : Array (Id × Id × Float))) fun r (t,i) => if t.gone then r else t.ties.foldl (fun r (j,k,x) => if k == "road" && 0 < x && (w.thing? j).isSome then
    let d := x*(at_ i - at_ j).length; (r.push (i,j,d)).push (j,i,d) else r) r
  let mut cost : Array (Option (Float × Id)) := .replicate w.things.size none
  let mut done : Array Bool := .replicate w.things.size false
  if a < cost.size then cost := cost.set! a (some (0,a))
  for _ in [0:w.things.size] do
    let mut best : Option (Float × Id) := none
    for h : i in [0:cost.size] do if let some (x,_) := cost[i] then if !done.getD i true && best.all (x < ·.1) then best := some (x,i)
    let some (x,i) := best | break
    if i == b then break
    done := done.set! i true
    for (p,q,d) in roads do if p == i && !done.getD q true && (cost.getD q none).all (x + d < ·.1) then cost := cost.set! q (some (x + d,i))
  let mut i := b
  let mut l := [b]
  if (cost.getD b none).isNone then return none
  for _ in [0:w.things.size] do
    if i == a then return some l
    i := ((cost.getD i none).map (·.2)).getD a
    l := i :: l
  return none

/-- The order `march` goes to `target` or to the place `aim`, over roads from the nearest place with a road if that helps, until the thing is there or gets the order `halt`. The memory holds the
way. `arrived` is an event. A rule about legs or ships carries out the orders `go`. -/
def marches (reach : Float := 1) : Rule (List (Id × List (Vec × Option Id))) := .keep "marches" (fun _ => []) fun w s => Id.run do
  let mut s := s
  let mut out := #[]
  for o in w.orders do
    if o.verb == "halt" then s := s.filter (·.1 != o.who)
    if o.verb != "march" then continue
    let some t := w.thing? o.who | continue
    let some (goal,j) := (match o.target with | some j => (w.thing? j).map fun u => (u.at_,some j) | none => some (o.aim,none) : Option (Vec × Option Id)) | continue
    let nodes : Array (Id × Vec) := w.things.zipIdx.filterMap fun (u,i) => if !u.gone && (u.ties.any fun (_,a,x) => a == "road" && 0 < x) then some (i,u.at_) else none
    let nearest (p : Vec) : Option Id := (nodes.foldl (init := (none : Option (Float × Id))) fun b (i,q) => let d := (q - p).length; if b.all (d < ·.1) then some (d,i) else b).map (·.2)
    let way := match (nearest t.at_).bind fun a => (match j with | some j => some j | none => nearest goal).bind (route w a ·) with
      | some l =>
        let l := l.filterMap fun i => if some i == j then none else (w.thing? i).map fun u => (u.at_,some i)
        -- The first place is no help if it lies behind.
        match l with | (p,_) :: (q,k) :: r => if (q - t.at_).length < (q - p).length then (q,k) :: r else l | [(p,_)] => if (goal - t.at_).length < (goal - p).length then [] else l | [] => []
      | none => []
    s := (o.who,way ++ [(goal,j)]) :: s.filter (·.1 != o.who)
  let mut next := []
  for (i,way) in s do
    if (w.thing? i).isNone then continue
    match way with
    | [] => pure ()
    | (p,j) :: rest =>
      let (p,size) := match j.bind w.thing? with | some u => (u.at_,u.reach) | none => (p,0)
      match approach w i p (reach + size) j with
      | some o => next := (i,way) :: next; out := out.push (.order o)
      | none => if rest.isEmpty then out := out.push (.event {kind := "arrived",who := some i,whom := j,at_ := p}) else next := (i,rest) :: next
  return (out,next)

/-- Ground changes stats: in an area of a kind, things of `who` get a factor and a sum on stats. So a forest slows a march and a hill helps the defense. -/
def grounds (l : List (String × List (String × Float × Float))) (who : Ask := Ask.any) : Rule Unit :=
    .of "grounds" fun w => if !w.areas.any (fun a => l.any (·.1 == a.kind)) then #[] else Id.run do
  let mut out := #[]
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.parts.isEmpty || !who w i then continue
    for (kind,marks) in l do
      if (w.areasAt kind t.at_).isEmpty then continue
      for (stat,times,plus) in marks do out := out.push (.mark {who := i,stat,times,plus})
  return out

/-- A troop eats `eats` units of `food` in a day, from its own goods first, and then from the nearest thing of no enemy side that has the stat `supply`, a radius in meters, and food. Without food
it loses `hunger` health in a day. A troop with food heals by `heal` in a day within a supply of its own side and by `camp` elsewhere, but not within `calm` seconds after a hit. -/
structure Supply where
  food : String := "food"
  eats : Float := 1
  hunger : Float := 12
  heal : Float := 20
  camp : Float := 10
  calm : Float := 5

/-- The memory holds the parts of a meal and the last hit. -/
def supplies (day every : Float) (c : Supply := {}) : Rule (List (Id × Float × Float)) := .keep "supplies" (fun _ => []) fun w s => Id.run do
  let mut s := s
  for e in w.events do
    if e.kind == "hit" then if let some i := e.whom then if (w.thing? i).any (0 < ·.base "troop") then s := (i,((s.find? (·.1 == i)).map (·.2.1)).getD 0,w.time) :: s.filter (·.1 != i)
  if !due w every then return (#[],s)
  let part := every/day
  let mut out := #[]
  let mut purse := w.things
  let stores := w.things.zipIdx.filterMap fun (t,i) => if !t.gone && 0 < t.base "supply" then some (i,t.at_,t.base "supply",t.side) else none
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.base "troop" ≤ 0 then continue
    let (owed,last) := ((s.find? (·.1 == i)).map (·.2)).getD (0,-1e9)
    let need := owed + c.eats*part
    let meal := (need + 1e-9).floor.toUInt64.toNat
    let near := stores.filter fun (j,p,r,_) => (p - t.at_).length ≤ r && !w.hostile i j
    let source := if purse[i]?.any fun u => max 1 meal ≤ u.count c.food then some i else (near.find? fun (j,_,_,_) => purse[j]?.any fun u => max 1 meal ≤ u.count c.food).map (·.1)
    match source with
    | some j =>
      s := (i,max 0 (need - meal.real),last) :: s.filter (·.1 != i)
      if 0 < meal then
        out := out.push (.deal [⟨some j,none,c.food,meal⟩])
        purse := (deal? purse [⟨some j,none,c.food,meal⟩]).getD purse
      if last + c.calm ≤ w.time then out := out.push (.fill i "health" (part*(if near.any fun (_,_,_,side) => side == t.side then c.heal else c.camp)))
    | none => out := out ++ #[.fill i "health" (-c.hunger*part),.event {kind := "harm",who := some i,amount := c.hunger*part,what := c.food}]
  return (out,s)

/-- A battle: each `every` seconds a troop hits the nearest enemy in `reach` meters. The stat `range` makes it longer. The harm is `harm` times the stat `attack` of one over the stat `defense` of
the other, 10 without them, and a chance from `low` to `high`. A troop with half health has three quarters of its strength. Each other troop of the same
side near the enemy adds `flank`. A troop that stood still for `digs` seconds gets the part `trench` less. -/
structure Battle where
  harm : Float := 30
  every : Float := 1
  reach : Float := 2
  low : Float := 0.8
  high : Float := 1.2
  flank : Float := 0.1
  digs : Float := 10
  trench : Float := 0.25

/-- The harm of one blow before the chance. -/
def Battle.blow (b : Battle) (attack defense health : Float) (helpers : Nat) (dug : Bool) : Float :=
  b.harm*attack/max 1e-6 defense*(0.5 + health/2)*(1 + b.flank*helpers.real)*(if dug then 1 - b.trench else 1)

/-- The memory holds since when each troop stands still. -/
def battles (b : Battle := {}) : Rule (List (Id × Vec × Float)) := .keep "battles" (fun _ => []) fun w s => if !due w b.every then (#[],s) else Id.run do
  let troops := w.things.zipIdx.filterMap fun (t,i) => if !t.gone && 0 < t.base "troop" then some (i,t) else none
  let s := troops.toList.map fun (i,t) => match s.find? (·.1 == i) with | some (_,p,at_) => if (p - t.at_).length < 0.3 then (i,p,at_) else (i,t.at_,w.time) | none => (i,t.at_,w.time)
  let mut out := #[]
  let mut dice := w.dice "battles"
  for (i,t) in troops do
    if w.stat i "act" 1 ≤ 0 then continue
    let gap (u v : Thing) : Float := (u.at_ - v.at_).length - u.reach - v.reach
    let best := troops.foldl (init := (none : Option (Float × Id × Thing)))
        fun x (j,u) => if j == i then x else let d := gap t u; if d ≤ max b.reach (w.stat i "range") && x.all (d < ·.1) && w.hostile i j then some (d,j,u) else x
    let some (_,j,u) := best | continue
    let helpers := troops.foldl (fun n (k,v) => if k != i && k != j && v.side == t.side && gap v u ≤ b.reach && w.hostile k j then n+1 else n) 0
    let dug := s.any fun (k,_,at_) => k == j && at_ + b.digs ≤ w.time
    let part := match t.meter? "health" with | some m => m.value/max 1e-9 m.most | none => 1
    let (r,d) := luck dice
    dice := d
    let amount := b.blow (w.stat i "attack" 10) (w.stat j "defense" 10) part helpers dug*(b.low + (b.high - b.low)*r)
    out := out.push (.hit {target := j,amount,source := some i,origin := some t.at_,at_ := u.at_,kind := "battle"})
  return (out,s)

/-- What the map of a nation tells about a thing: the place, the side, the stat `might` and the second of the last look. -/
def charted? (nation : Thing) (j : Id) : Option (Vec × String × Float × Float) := ((nation.fact? s!"map:{j}").map (·.splitOn "/")).bind fun
  | [x,y,z,side,m,t] => do
    let n (s : String) : Option Float := s.toInt?.map Int.toFloat
    return (⟨← n x,← n y,← n z⟩,side,← n m,← n t)
  | _ => none

/-- The fog of war. Each thing with the stat `sight` in meters that stands for a side tells its nation each `every` seconds about land and troops of others that it sees. The nation keeps the last look
as the fact `map:ID`, in whole meters and seconds, also when it is no longer true. The nation knows the places of its own side by itself. -/
def maps (every : Float := 1) : Rule Unit := .of "maps" fun w => if !due w every then #[] else Id.run do
  let mut out := #[]
  let marks := w.things.zipIdx.filter fun (t,_) => !t.gone && (0 < t.base "land" || 0 < t.base "troop")
  let heads := (w.things.foldl (fun l t => if t.gone || t.side == "" || l.contains t.side then l else t.side :: l) ([] : List String)).filterMap fun s => (w.head? s).map (s,·)
  for (side,h) in heads do
    let eyes := w.things.zipIdx.filter fun (t,_) => !t.gone && t.side == side && 0 < t.base "sight"
    for (u,j) in marks do
      if u.side == side || !eyes.any fun (_,i) => w.sees i j (w.stat i "sight") then continue
      let n (x : Float) : String := toString x.round.toInt64.toInt
      let text := "/".intercalate [n u.at_.x,n u.at_.y,n u.at_.z,u.side,n (u.base "might"),n w.time]
      out := out.push (.learn h s!"map:{j}" text)
  return out

/-- A computer general for each troop with the stat `general`. Each `every` seconds it gives the order `march`: to the nearest land of an enemy, which is public on the map, or to an enemy troop
that it sees within `sight` meters and that is nearer. With `fog` it knows only the enemy land on the map of its nation, see `maps`. With less than the part `weak` of its health it goes to the
nearest land of its own. -/
def generals (every : Float := 5) (sight : Float := 30) (weak : Float := 0.4) (fog : Bool := false) : Rule Unit := .of "generals" fun w => if !due w every then #[] else
  w.things.zipIdx.filterMap fun (t,i) => if t.gone || t.base "general" ≤ 0 then none else
    let hurt := (t.meter? "health").any fun m => m.value < weak*m.most
    let nation := if fog then (w.head? t.side).bind w.thing? else none
    let best := w.things.zipIdx.foldl (init := (none : Option (Float × Id))) fun b (u,j) =>
      let d := (u.at_ - t.at_).length
      if u.gone || j == i || !b.all (d < ·.1) then b
      else if hurt then if 0 < u.base "land" && u.side == t.side then some (d,j) else b
      else if (0 < u.base "land" && (!fog || nation.any fun n => (charted? n j).isSome) || 0 < u.base "troop" && d ≤ sight && w.sees i j sight) && w.hostile i j then some (d,j) else b
    best.map fun (_,j) => .order {who := i,verb := "march",target := some j}

end Gamelib.World.Rules.People
