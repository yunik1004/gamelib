import Gamelib.Space.Continent.Audit
import Gamelib.Space.Continent.Sight

/-! Simulated travellers in a large open world. A traveller looks at all open places and quest steps, takes the one with the greatest worth for its time, goes there and does it.

The caller gives the taste of a traveller, the time and the outcome of fights, and the use of money. A traveller moves between places by the times of an `Atlas`, so each way is the quickest one or
a little longer.
Nobody gets lost, stops to look at the land, fights on the road or puts the controller away. So real players need more time. -/

namespace Gamelib.Continent

/-- A line of the diary: the traveller came to a place after `trip` tenths of a second and finished at `time`. `quest` is the position of a quest with a step here. `took` tells that this was the
first visit. -/
structure Entry where
  time : Nat
  trip : Nat
  place : Nat
  from_ : Nat
  quest : Option Nat := none
  took : Bool := true
  /-- The level of the traveller before this entry. -/
  level : Nat := 0
  /-- The facts that the traveller held on the way. -/
  held : List String := []
  deriving Repr, DecidableEq, Inhabited

/-- The state of a journey. Times are in tenths of a second. -/
structure Walker where
  time : Nat := 0
  at_ : Nat
  held : List String := []
  goods : List (String × Nat) := []
  done : Array Bool
  seen : Array Bool
  /-- The number of finished steps of each quest. -/
  steps : Array Nat
  log : Array Entry := #[]
  /-- The traveller found nothing more to do. -/
  over : Bool := false
  deriving Repr, Inhabited

namespace Walker
def has (s : Walker) (good : String) : Nat := (s.goods.lookup good).getD 0
def gain (s : Walker) (l : List (String × Nat)) : Walker :=
  let add (g : List (String × Nat)) (n : String) (k : Nat) := match g.lookup n with
    | some v => g.map fun (m,x) => if m == n then (m,v+k) else (m,x)
    | none => g ++ [(n,k)]
  {s with goods := l.foldl (fun g (n,k) => add g n k) s.goods}
/-- Pay some goods. The amount never falls under zero. -/
def pay (s : Walker) (good : String) (n : Nat) : Walker := {s with goods := s.goods.map fun (m,x) => if m == good then (m,x-n) else (m,x)}
def learn (s : Walker) (facts : List String) : Walker := {s with held := facts.filter (!s.held.contains ·) ++ s.held}
end Walker

/-- A kind of player. -/
structure Traveller where
  name : String
  /-- The worth of a step of the main story, of another quest and of a place. The traveller takes the greatest worth for each second of travel and work. Zero means no interest. -/
  main : Nat := 1000
  side : Nat := 100
  value : Place → Nat := fun _ => 0
  /-- The traveller knows all places. Otherwise a place or a side quest counts only after somebody could see it. -/
  knows : Bool := false
  /-- The seconds for the fights at a place, or `none` if the traveller would lose. -/
  fight : Walker → Place → Option Nat := fun _ _ => some 0
  /-- What the traveller does after each entry, for example buy better gear. -/
  tend : Walker → Walker := id
  level : Walker → Nat := fun _ => 1
  /-- The journey ends with this fact, or with an empty name when nothing is left. -/
  goal : String := ""
  hours : Nat := 200

/-- A map for each gear, which several travellers can share. -/
abbrev Shelf := List Atlas

namespace World
variable (w : World)

/-- One map for each of the given sets of facts. -/
def shelf (sets : List (List String)) : Shelf := sets.foldl (fun l held =>
  if l.any fun a => a.mover = w.design.mover held && a.shut = w.shut held then l else l ++ [w.atlas held]) []

/-- The times and the places before each place, from a place or by the map from a known post. -/
private def reach (a : Atlas) (s : Walker) : Array Nat × Array Nat := Id.run do
  let n := w.places.size
  let mut cost : Array Nat := (Array.replicate n never).setIfInBounds s.at_ 0
  let mut pred : Array Nat := .replicate n never
  if let some f := a.mover.fast then
    for i in [0:n] do if s.done[i]! && w.places[i]!.post && f < cost[i]! then cost := cost.set! i f
  -- Pass better times on until nothing changes. Each round looks only at the places with a new time.
  let mut now := (List.range n).filter (cost[·]! < never)
  for _ in [0:n] do
    if now.isEmpty then break
    let mut next := []
    let mut waits : Array Bool := .replicate n false
    for u in now do
      for (v,t) in a.links[u]! do
        if cost[u]!+t < cost[v]! then
          cost := cost.set! v (cost[u]!+t)
          pred := pred.set! v u
          if !waits[v]! then
            waits := waits.set! v true
            next := v :: next
    now := next
  return (cost,pred)

/-- Send a traveller through the world. `views` comes from `World.views`. A gear without a map on the shelf gets a new one, which takes longer. -/
def travel (who : Traveller) (views : Array (List Nat)) (shelf : Shelf) (start : Walker := default) : Walker := Id.run do
  let n := w.places.size
  let quests := w.design.quests.toArray
  let steps := quests.map fun q => (q.steps.map fun s => (w.find s.place,s.seconds)).toArray
  let mut shelf := shelf
  let first := w.find w.design.start
  let mut s : Walker := {start with at_ := first,done := .replicate n false,seen := (Array.replicate n false).setIfInBounds first true,steps := .replicate quests.size 0}
  for _ in [0:n+(steps.map (·.size)).sum+1] do
    if who.goal != "" && s.held.contains who.goal || who.hours*36000 ≤ s.time then return s
    let (m,shut) := (w.design.mover s.held,w.shut s.held)
    let a ← match shelf.find? fun a => a.mover = m && a.shut = shut with
      | some a => pure a
      | none =>
        let a := w.atlas s.held
        shelf := shelf ++ [a]
        pure a
    let (cost,pred) := w.reach a s
    -- The best thing to do: its worth for each second, the place, its time and the quest.
    let mut best : Nat × Nat × Nat × Option Nat := (0,n,0,none)
    let work (i : Nat) : Option Nat :=
      let p := w.places[i]!
      if s.done[i]! then some 0 else if !p.needs.all s.held.contains then none else (who.fight s p).map (·+p.seconds)
    let rate (worth cost seconds : Nat) := worth*10000/(cost/10+seconds+20)
    for q in [0:quests.size] do
      let quest := quests[q]!
      if let some (i,seconds) := steps[q]![s.steps[q]!]? then
        if i < n && cost[i]! < never && quest.needs.all s.held.contains && (quest.main || who.knows || 0 < s.steps[q]! || s.seen[i]!) then
          if let some t := work i then
            let r := rate (if quest.main then who.main else who.side) cost[i]! (t+seconds)
            if best.1 < r then best := (r,i,t+seconds,some q)
    for i in [0:n] do
      if !s.done[i]! && cost[i]! < never && (who.knows || s.seen[i]!) then
        let v := who.value w.places[i]!
        if 0 < v then if let some t := work i then
          let r := rate v cost[i]! t
          if best.1 < r then best := (r,i,t,none)
    let (r,i,t,quest) := best
    if r = 0 then return {s with over := true}
    let p := w.places[i]!
    let entry : Entry := {time := s.time+cost[i]!+10*t,trip := cost[i]!,place := i,from_ := s.at_,quest,took := !s.done[i]!,level := who.level s,held := s.held}
    -- The traveller sees the places on the way and what lies in sight from them.
    let mut seen := s.seen
    let mut v := i
    for _ in [0:n] do
      if v = never then break
      seen := (views.getD v []).foldl (fun a k => a.setIfInBounds k true) (seen.set! v true)
      v := pred[v]!
    if !s.done[i]! then s := (s.gain p.gains).learn p.grants
    s := {s with time := entry.time,at_ := i,seen,done := s.done.set! i true,log := s.log.push entry}
    if let some q := quest then
      s := {s with steps := s.steps.modify q (·+1)}
      if s.steps[q]! = steps[q]!.size then s := (s.gain quests[q]!.gains).learn quests[q]!.grants
    s := who.tend s
  return s

/-! ## Reading a diary -/

/-- The share of a journey in percent that the traveller spent on the way. -/
def onTheWay (s : Walker) : Nat := 100*(s.log.map (·.trip)).sum/max 1 s.time
/-- The number of finished entries in each hour, whatever they were. -/
def perHour (s : Walker) : List Nat := (List.range (s.time/36000)).map fun h => s.log.countP fun e => e.time/36000 = h
/-- The longest time between two entries, in seconds. -/
def longestWait (s : Walker) : Nat := (s.log.foldl (fun (b,last) e => (max b (e.time-last),e.time)) (0,0)).1/10
/-- How far the level of a place was above the level of the traveller, at worst, with the place. -/
def worstGap (s : Walker) : Nat × String := s.log.foldl (fun b e => let p := w.places[e.place]!; if e.took && b.1 < p.level-e.level then (p.level-e.level,p.name) else b) (0,"")
/-- The goods of one kind that the finished places and quests give for each hour, for all hours of a journey. The last hour is not complete and does not count. -/
def income (s : Walker) (good : String) : List Nat := Id.run do
  let quests := w.design.quests.toArray
  let mut out : Array Nat := .replicate (s.time/36000+1) 0
  let mut steps : Array Nat := .replicate quests.size 0
  let of_ (l : List (String × Nat)) := (l.lookup good).getD 0
  for e in s.log do
    let h := e.time/36000
    if e.took then out := out.modify h (·+of_ w.places[e.place]!.gains)
    if let some q := e.quest then
      steps := steps.modify q (·+1)
      if steps[q]! = quests[q]!.steps.length then out := out.modify h (·+of_ quests[q]!.gains)
  return out.toList.dropLast
/-- Regions without a finished entry. -/
def unseenRegions (s : Walker) : List String :=
  (w.design.regions.zipIdx.filter fun (_,k) => !s.log.any fun e => w.region[w.spots[e.place]!]! = k).map (·.1.name)
end World
end Gamelib.Continent
