import Gamelib.Space.Continent.World

/-! Questions about a large open world that need no player: which places open with which gear, places without a way back, crowded and empty land, long detours, and what a traveller meets on a way.

These checks use the quickest ways of `Ground.flood`. People do not take the quickest way, so an empty stretch or a hidden landmark beside the way stays unseen here. -/

namespace Gamelib.Continent

/-- A map with the travel times between neighboring places, in tenths of a second. -/
structure Atlas where
  /-- The gear and the shut zones of this map. -/
  mover : Mover
  shut : Nat
  links : Array (List (Nat × Nat))
  deriving Inhabited

namespace World
variable (w : World)

/-- One round of `rounds`: the facts at its start, and the places that a player can finish for the first time in it. -/
structure Round where
  held : List String
  opened : List String
  deriving Repr, DecidableEq, Inhabited

/-- Play all that is open, again and again, until nothing new opens. Each round takes every place and each quest that a player with the facts of the round can reach. Fights always end well here.
`never_` lists facts that nobody gets, to see what a piece of gear is good for. -/
def rounds (never_ : List String := []) (start : List String := []) : List Round := Id.run do
  let mut held := start
  let mut done : Array Bool := .replicate w.places.size false
  let mut quests : List Quest := w.design.quests
  let mut out := #[]
  for _ in [0:w.design.quests.length+w.places.size+1] do
    let f := w.from_ held w.design.start
    let old := held
    let can (i : Nat) (done : Array Bool) := done.getD i false
    let mut opened := []
    for i in [0:w.places.size] do
      let p := w.places[i]!
      if !done[i]! && p.needs.all old.contains && (f.time? w.spots[i]!).isSome then
        done := done.set! i true
        opened := p.name :: opened
        held := (p.grants.filter fun s => !held.contains s && !never_.contains s) ++ held
    for q in quests do
      if q.needs.all old.contains && q.steps.all fun s => can (w.find s.place) done then
        held := (q.grants.filter fun s => !held.contains s && !never_.contains s) ++ held
        quests := quests.filter (·.name != q.name)
    out := out.push ⟨old,opened.reverse⟩
    if held.length = old.length then break
  return out.toList
/-- The places that no player ever finishes. -/
def lost (l : List Round) : List String := (w.places.toList.map (·.name)).filter fun n => !l.any (·.opened.contains n)

/-- Places that a player can reach but not leave with the same gear and without the map: no way goes from there to the start. `drop` is the longest fall in centimeters that a desperate player
survives, see `Mover.drop`. -/
def traps (held : List String) (drop : Nat := 0) : List String := Id.run do
  let g := w.ground
  let f := w.from_ held w.design.start
  let reached := (Array.range w.places.size).filterMap fun i => (f.time? w.spots[i]!).map fun t => (t,i)
  let order := reached.qsort fun a b => a.1 < b.1 || a.1 = b.1 && a.2 < b.2
  let mut safe := (Array.replicate g.size false).setIfInBounds (w.cell w.design.start) true
  let mut open_ := order.toList.map (·.2)
  let mut desk := g.desk 60000
  -- A place is safe if some safe place can be reached from it. A second round helps places that lead home only through a later one.
  for _ in [0:order.size] do
    let mut left := []
    for i in open_ do
      let s := w.spots[i]!
      if safe[s]! then continue
      desk := g.search {w.design.mover held with drop} (w.shut held) w.docks [(s,0)] 60000 safe 1 desk
      let home := w.spots.any fun k => safe.getD k false && desk.cost.getD k never < never
      desk := desk.clear
      if home then safe := safe.set! s true else left := i :: left
    if left.length = open_.length then break
    open_ := left.reverse
  return open_.map fun i => w.places[i]!.name

/-- Pairs of places of the designer and the rules that lie closer than `gap` meters. -/
def close (gap : Nat) : List (String × String) :=
  (List.range w.places.size).flatMap fun i => (List.range i).filterMap fun k =>
    if w.ground.far w.spots[i]! w.spots[k]! < gap then some (w.places[k]!.name,w.places[i]!.name) else none
/-- The greatest number of places within `radius` meters of one place, with its name. -/
def crowd (radius : Nat) : Nat × String :=
  (List.range w.places.size).foldl (fun b i => let n := (List.range w.places.size).countP fun k => w.ground.far w.spots[i]! w.spots[k]! ≤ radius; if b.1 < n then (n,w.places[i]!.name) else b) (0,"")

/-- For each cell that a traveller reaches with this gear: the tenths of a second from the nearest place. -/
def empties (held : List String) : List (Nat × Nat) :=
  let g := w.ground
  let m := w.design.mover held
  let all := w.from_ held w.design.start
  let f := g.flood {m with glide := 0} (w.shut held) w.docks (w.spots.toList.map (·,0))
  (List.range g.size).filterMap fun i => if (all.time? i).isSome && g.depth i ≤ 30 && g.rests m i then (f.time? i).map (i,·) else none

/-- The travel times from each place to the `next` nearest places, and between all docks for a traveller with a boat, who does not climb or fly on such a way. With this map, a simulated traveller
needs no search on the land.
A place that lies too far from its neighbors, such as a rock for a glider, gets one more link from the last place on the quickest way from the start. -/
def atlas (held : List String) (next : Nat := 12) (limit : Nat := 20000) : Atlas := Id.run do
  let n := w.places.size
  let m := w.design.mover held
  let shut := w.shut held
  let cell (i : Nat) := w.spots.getD i nowhere
  let docks := w.docks.countP id
  -- The links of one place. The arrays of the search come back empty.
  let one (i : Nat) (d : Desk) : List (Nat × Nat) × Desk := Id.run do
    let s := cell i
    if w.ground.size ≤ s || w.ground.zones[s]! &&& shut ≠ 0 then return ([],d)
    let time (d : Desk) (k : Nat) : Option (Nat × Nat) := let c := d.cost.getD (cell k) never; if c < never then some (k,c) else none
    let mut d := w.ground.search m shut w.docks [(s,0)] limit w.marks (next+1) d
    let near := (List.range n).filterMap fun k => if k = i then none else time d k
    d := d.clear
    if m.sail = 0 || !w.docks[s]! then return (near,d)
    -- The way between two docks needs a boat and legs. Without climbs and flights the search is ten times as fast.
    d := w.ground.search {m with climbs := 0,glide := 0,swims := 0} shut w.docks [(s,0)] limit w.docks docks d
    let far := (List.range n).filterMap fun k => if k = i || !w.docks.getD (cell k) false || near.any (·.1 = k) then none else time d k
    return (near ++ far,d.clear)
  let parts := 16
  let tasks := (List.range parts).map fun t => Task.spawn fun _ => Id.run do
    let mut d := w.ground.desk limit
    let mut out := []
    for i in [0:n] do if i%parts = t then
      let (l,e) := one i d
      d := e
      out := (i,l) :: out
    return out
  let mut links : Array (List (Nat × Nat)) := .replicate n []
  for t in tasks do for (i,l) in t.get do links := links.set! i l
  let all := w.from_ held w.design.start
  let mut known : Array Bool := .replicate n false
  let mut todo := [w.find w.design.start]
  for _ in [0:2] do
    -- Mark all places that the links reach.
    for _ in [0:n+1] do
      if todo.isEmpty then break
      let now := todo.filter (!known.getD · true)
      known := now.foldl (·.setIfInBounds · true) known
      todo := (now.flatMap fun i => links[i]!.map (·.1)).eraseDups.filter (!known.getD · true)
    for k in [0:n] do
      if !known[k]! then if let some t := all.time? (cell k) then
        let way := all.way (cell k)
        let last := way.foldl (fun (b : Option (Nat × Nat)) (c,at_) => if w.marks.getD c false then ((List.range n).find? fun i => cell i = c && known[i]!).elim b fun i => some (i,at_) else b) none
        if let some (i,at_) := last then
          links := links.modify i (·++[(k,t-at_)])
          todo := k :: todo
  return ⟨m,shut,links⟩

/-- Neighbors for which the way takes more than `factor` percent of the time for a straight walk on grass. Only pairs with at least `least` meters between them count. -/
def detours (a : Atlas) (factor : Nat) (least : Nat := 200) : List (String × String × Nat) :=
  (List.range w.places.size).flatMap fun i => a.links[i]!.filterMap fun (k,t) =>
    let d := w.ground.far w.spots[i]! w.spots[k]!
    let share := t*a.mover.walk/(max 1 d*10)
    if least ≤ d && factor < share then some (w.places[i]!.name,w.places[k]!.name,share) else none

/-! ## Along a way. A way is a list of cells with times, see `World.way` -/

/-- The longest time without a place that a passer-by notices, in tenths of a second, and the cell at its end. -/
def quiet (way : List (Nat × Nat)) : Nat × Nat := Id.run do
  let mut last := (way.head?.map (·.2)).getD 0
  let mut best := (0,0)
  for (i,t) in way do
    if best.1 < t-last then best := (t-last,i)
    if w.noticed.getD i false then last := t
  return best
/-- How far the level of the land is above the level of a player on the way, at worst, with the region. Zero means that the player is strong enough everywhere. -/
def danger (level : Nat) (way : List (Nat × Nat)) : Nat × String :=
  way.foldl (fun b (i,_) => let r := w.regionOf i; if b.1 < r.level-level then (r.level-level,r.name) else b) (0,"")
end World
end Gamelib.Continent
