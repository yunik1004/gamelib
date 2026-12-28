import Gamelib.Core.Decimal
import Gamelib.Simulation.Workshop.Basic
import Gamelib.Space.Blockout.Skirmish

/-! Read the floor of a workshop from the solids of a level: cells of one meter, ways, stations within reach and changes during the round. -/

namespace Gamelib.Blockout

/-- A level with stations. Each station has the name of its solid. The workers start at `starts`. Add a place in `islands` for each part of the floor
that no worker reaches from a start. A box on a path with its top at the height of the first start is found without such a place. The floor has cells of one meter, counted from the first start, so put the sides of the counters halfway between
two cells. A worker reaches a station from cells at most `reach` meters away from its solid. Thin walls between them do not count. The level is
read every `every` seconds. Workers do not climb steps higher than `rise` meters. Solids can stand still, follow a path, appear after `wait` or disappear
after `gone`. -/
structure Workplace where
  level : Blockout
  stations : List Workshop.Station
  starts : List Vec
  islands : List Vec := []
  every : Float := 0.5
  reach : Float := 0.6
  rise : Float := 0.3
  radius : Float := 30
  deriving Repr, Inhabited

namespace Workplace

inductive Issue where
  /-- No solid has the name of the station. -/
  | noSolid (station : String)
  /-- The solid turns, swings or reacts to forces, so this model cannot follow it. -/
  | badDrive (solid : String)
  /-- No floor below this start or island at the beginning. The number counts the starts first. -/
  | noFloor (place : Nat)
  deriving Repr, DecidableEq

/-- The level at a time, with all solids at rest. -/
def frozen (g : Blockout) (time : Float) : Blockout :=
  {g with solids := g.solids.filterMap fun s =>
    if s.gone.any (· ≤ time) then none else some {s with at_ := (s.pose time).at_,drive := .still,gone := none,wait := 0}}

/-- The cells of the floor with their heights and ways, at rest. -/
private def cells (p : Workplace) (g : Blockout) : Nav := Id.run do
  let some first := p.starts.head? | return {origin := {},floor := ∅}
  let blank : Nav := {origin := first,floor := ∅}
  let mut out := blank
  -- A raft or a bridge can leave the starts, so look for the floor on top of each moving box of the same height too.
  let rafts := p.level.solids.toList.filterMap fun s => match s.shape,s.drive,g.solids.find? (·.name == s.name) with
    | .box size,.path ..,some now => if now.turns.isEmpty && (now.at_.z + size.z/2 - first.z).abs ≤ p.rise then some (now.at_ + ⟨0,0,size.z/2⟩) else none
    | _,_,_ => none
  for s in p.starts ++ p.islands ++ rafts do
    let k := blank.key s
    if out.floor.contains k then continue
    let o : Vec := ⟨first.x + .ofInt k.1,first.y + .ofInt k.2,s.z⟩
    let nav := g.nav o p.radius
    -- `nav` climbs one meter, so walk again with the limit for a step.
    let mut queue := if nav.floor.contains (0,0) then #[((0 : Int),(0 : Int))] else #[]
    let mut seen : Std.HashSet (Int × Int) := .ofList queue.toList
    let mut i := 0
    while h : i < queue.size do
      let q := queue[i]
      let z := nav.floor.getD q 0
      out := {out with floor := out.floor.insert (k.1+q.1,k.2+q.2) z}
      for t in nav.links q do
        if (nav.floor.getD t 0 - z).abs ≤ p.rise && !seen.contains t then
          seen := seen.insert t
          queue := queue.push t
      i := i+1
    for (a,b) in nav.shut.toList do
      out := {out with shut := out.shut.insert ((k.1+a.1,k.2+a.2),(k.1+b.1,k.2+b.2))}
  return out

/-- The floors and spans for a round of `time` ticks, the cells of the starts and the place of each cell. -/
def layout (p : Workplace) (time rate : Nat) : Workshop.Layout × List Nat × Array Vec := Id.run do
  let step := max 1 (parts (p.every*rate.real))
  let moving := p.level.solids.filter fun s => s.drive != .still || s.gone.isSome
  let pose (t : Float) : List (Int × Int × Int) := moving.toList.map fun s =>
    let v := (s.pose t).at_
    let mm (x : Float) := (x*1000).round.toInt64.toInt
    if s.gone.any (· ≤ t) then (0,0,-1000000) else (mm v.x,mm v.y,mm v.z)
  -- Each different state of the solids needs one reading.
  let mut states : Array (List (Int × Int × Int) × Blockout × Nav) := #[]
  let mut spans : Array (Nat × Nat) := #[]
  for k in [0:time/step+1] do
    let t := (k*step).real/rate.real
    let now := pose t
    let i ← match states.findIdx? (·.1 == now) with
      | some i => pure i
      | none =>
        let g := frozen p.level t
        states := states.push (now,g,p.cells g)
        pure (states.size-1)
    if (spans.back?).all (·.2 != i) then spans := spans.push (k*step,i)
  -- Number the cells of all floors.
  let mut keys : Array (Int × Int) := #[]
  let mut number : Std.HashMap (Int × Int) Nat := ∅
  let mut places : Array Vec := #[]
  for (_,_,nav) in states do
    for k in (nav.floor.toArray.map (·.1)).qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2) do
      if !number.contains k then
        number := number.insert k keys.size
        keys := keys.push k
        places := places.push (nav.place k)
  let floors := states.map fun (_,g,nav) => ({
    links := keys.map fun k => if !nav.floor.contains k then #[] else
      ((nav.steps k).filterMap fun (q,way) => if p.rise < (nav.floor.getD q 0 - nav.floor.getD k 0).abs then none else (number[q]?).map (·,1.2 < way)).toArray
    touch := (p.stations.map fun s => match g.solids.find? (·.name == s.name) with
      | none => #[]
      | some o => (Array.range keys.size).filter fun i =>
        let k := keys.getD i (0,0)
        nav.floor.contains k &&
          let at_ := nav.place k
          (o.at_.z - at_.z).abs ≤ 1.5 && (o.shape.gap (o.start.toLocal {at_ with z := o.at_.z})).1 ≤ p.reach).toArray} : Workshop.Floor)
  let rows := spans.zipIdx.map fun ((at_,i),j) =>
    if j = 0 then (at_,i,#[]) else
    let (_,old,before) := states.getD ((spans.getD (j-1) (0,0)).2) default
    let (_,new,after) := states.getD i default
    let still := new.solids.filter (·.kind.stands)
    (at_,i,keys.map fun k =>
      if !before.floor.contains k then some ((number[k]?).getD 0) else
      let from_ := before.place k
      -- A solid under the feet carries the worker.
      let under := old.solids.find? fun s => moving.any (·.name == s.name) && (s.shape.gap (s.start.toLocal (from_ - ⟨0,0,0.05⟩))).1 ≤ 0.02
      let to := match under.bind fun s => (new.solids.find? (·.name == s.name)).map fun n => n.at_ - s.at_ with
        | some d => from_ + d | none => from_
      let q := after.key to
      if after.floor.contains q && (after.floor.getD q 0 - to.z).abs ≤ p.rise+0.1 then number[q]? else
      -- A solid in the way pushes the worker to the nearest free cell. Without floor and solid the worker falls.
      let body := to + ⟨0,0,p.level.runner.height/2⟩
      if still.all fun s => 0.4 < (s.shape.gap (s.start.toLocal body)).1 then none else
      ((keys.filterMap fun c => if !after.floor.contains c then none else
          let d := (after.place c - to).length
          if d ≤ 2.3 then some (c,d) else none).foldl (init := (none : Option ((Int × Int) × Float))) fun best (c,d) =>
        if best.all (d < ·.2) then some (c,d) else best).bind fun (c,_) => number[c]?)
  let start := (p.starts.filterMap fun s => number[(({origin := p.starts.headD {},floor := ∅} : Nav).key s)]?)
  return ({floors,spans := rows},start,places)

def issues (p : Workplace) : List Issue :=
  let g := frozen p.level 0
  let nav := p.cells g
  (p.stations.filterMap fun s => if p.level.solids.any (·.name == s.name) then none else some (.noSolid s.name)) ++
  (p.level.solids.toList.filterMap fun s => match s.drive with | .still | .path .. => none | _ => some (.badDrive s.name)) ++
  (p.starts ++ p.islands).zipIdx.filterMap fun (s,i) => if nav.floor.contains (nav.key s) then none else some (.noFloor i)

/-- Put the stations, the floor, the starts and the walking speed of the level into a workshop. -/
def fit (p : Workplace) (w : Workshop) : Workshop :=
  let (layout,starts,_) := p.layout w.time w.rate
  {w with stations := p.stations,layout,starts,pace := max 1 (parts (w.rate.real/p.level.runner.speed).round)}

/-- The place of each cell in meters. Use it to find the place of a number in `Round.jams`. -/
def places (p : Workplace) (w : Workshop) : Array Vec := (p.layout w.time w.rate).2.2

end Workplace
end Gamelib.Blockout
