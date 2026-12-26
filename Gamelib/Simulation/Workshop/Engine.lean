import Gamelib.Simulation.Workshop.Basic

/-! The tables of a workshop: numbers in place of names, and the ticks between cells and stations on each floor. The simulated workers and the upper limits read them. -/

namespace Gamelib.Workshop

/-- A shelf whose sides are this number of meters apart on foot serves to pass items. -/
def passGap : Nat := 10

/-- This number of ticks or a greater one says that no way exists. -/
def noWay : Nat := 1000000

/-- A step with numbers in place of names. -/
structure Engine.Task where
  kind : Nat
  inputs : Array (Nat × Nat)
  output : Nat
  work : Nat
  alone : Nat
  spoils : Option Nat
  scrub : Nat
  vessel : Option Nat
  deriving Inhabited

/-- What a station does, with numbers in place of names. -/
inductive Engine.Place where
  | crate (item : Nat)
  | bench (kind : Nat)
  | shelf (kind : Nat)
  | stack (item count : Nat)
  | hatch
  | bin
  | belt (to ticks : Nat)
  deriving Inhabited, BEq

/-- The workshop with numbers in place of names, and all distances. Compute it once for many rounds. -/
structure Engine where
  shop : Workshop
  places : Array Engine.Place
  tasks : Array Engine.Task
  /-- The step that makes an item. -/
  maker : Array (Option Nat)
  dishes : Array (Nat × Dish)
  /-- Stations with items that return when the item is lost. -/
  inside : Array (List Nat)
  /-- Ticks to a station from a cell, for each floor. -/
  far : Array (Array (Array Nat))
  /-- Ticks to a cell from a cell, for each floor. -/
  pairs : Array (Array (Array Nat))
  /-- Ticks between two stations on one floor. -/
  direct : Array (Array (Array Nat))
  /-- Ticks between two stations with help from shelves and belts on any floor, and the least number of ways. -/
  any : Array (Array (Nat × Nat))
  /-- Shelves with a long way or no way from one side to the other. -/
  passes : Array Bool
  deriving Inhabited

/-- Ticks to the nearest of the goals from each cell of a floor, or `noWay`. -/
def Floor.ticks (f : Floor) (w : Workshop) (goals : Array Nat) : Array Nat := Id.run do
  let mut far := goals.foldl (fun (a : Array Nat) g => a.setIfInBounds g 0) (Array.replicate f.links.size noWay)
  let mut queue := goals
  let mut i := 0
  while h : i < queue.size do
    let k := queue[i]
    let d := far.getD k noWay
    -- All ways go in both directions.
    for (q,diagonal) in f.links.getD k #[] do
      let e := d + w.stride diagonal
      if e < far.getD q 0 then
        far := far.set! q e
        queue := queue.push q
    i := i+1
  return far

private def least (l : Array Nat) (d : Array Nat) : Nat := l.foldl (fun m c => min m (d.getD c noWay)) noWay

/-- Prepare a workshop for many rounds. -/
def engine (w : Workshop) : Engine := Id.run do
  let items := w.items.toArray
  let item (i : String) : Nat := (items.findIdx? (· == i)).getD 0
  let kinds := ((w.steps.map (·.at_)) ++ w.stations.filterMap (·.use.kind?)).eraseDups.toArray
  let kind (k : String) : Nat := (kinds.findIdx? (· == k)).getD 0
  let places := (w.stations.map fun s => match s.use with
    | .crate i => Engine.Place.crate (item i) | .bench k => .bench (kind k) | .shelf k => .shelf (kind k) | .stack i n => .stack (item i) n
    | .hatch => .hatch | .bin => .bin | .belt to t => .belt ((w.stations.findIdx? (·.name == to)).getD 0) t).toArray
  let tasks := (w.steps.map fun s => ({
    kind := kind s.at_, inputs := (s.inputs.map fun (i,n) => (item i,n)).toArray, output := item s.output
    work := s.work, alone := s.alone, spoils := s.spoils, scrub := s.scrub, vessel := s.vessel.map item} : Engine.Task)).toArray
  let maker := items.map fun i => w.steps.findIdx? (·.output == i)
  let stack (i : Nat) : Option Nat := places.findIdx? fun | .stack j _ => i == j | _ => false
  let rec inner (i fuel : Nat) : List Nat := match fuel with
    | 0 => []
    | fuel+1 => match stack i with
      | some s => [s]
      | none => match (maker.getD i none).bind (tasks[·]?) with
        | none => []
        | some t => (t.inputs.toList.flatMap fun (j,n) => (List.replicate n (inner j fuel)).flatten) ++ (t.vessel.toList.flatMap (inner · fuel))
  let n := places.size
  let far := w.layout.floors.map fun f => f.touch.map (f.ticks w)
  let direct := w.layout.floors.zipIdx.map fun (f,k) => (Array.range n).map fun a => (Array.range n).map fun b =>
    least (f.touch.getD a #[]) ((far.getD k #[]).getD b #[])
  let ever := (Array.range n).map fun a => (Array.range n).map fun b => direct.foldl (fun m d => min m ((d.getD a #[]).getD b noWay)) noWay
  let mut any := ever.map (·.map fun d => (d,if d < noWay then 1 else noWay))
  -- The stations at which an item can wait for the next worker, with the station that the first worker walks to.
  let stops : Array (Nat × Nat × Nat) := (Array.range n).filterMap fun r => match places.getD r .bin with
    | .shelf _ => some (r,r,60) | .belt to t => some (r,to,60+t) | _ => none
  for _ in [0:4] do
    let old := any
    any := (Array.range n).map fun a => (Array.range n).map fun b =>
      stops.foldl (init := (old.getD a #[]).getD b (noWay,noWay)) fun best (r,out,extra) =>
        let d := (ever.getD a #[]).getD r noWay
        let (e,k) := (old.getD out #[]).getD b (noWay,noWay)
        if d < noWay && e < noWay then (min best.1 (d+extra+e),min best.2 (k+1)) else best
  let passes := (Array.range n).map fun s => (places.getD s .bin matches .shelf _) && direct.zipIdx.any fun (d,k) =>
    let cells := ((w.layout.floors.getD k default).touch.getD s #[]).toList
    d.size = n && cells.any fun c =>
      let way := (w.layout.floors.getD k default).ticks w #[c]
      cells.any fun e => passGap*w.pace ≤ way.getD e noWay
  return {shop := w,places,tasks,maker,dishes := (w.dishes.map fun d => (item d.item,d)).toArray
          inside := (Array.range items.size).map (inner · 12),far,pairs := w.layout.floors.map fun f => (Array.range f.links.size).map fun c => f.ticks w #[c]
          direct,any,passes}

namespace Engine
def way (r : @& Engine) (floor a b : Nat) : Nat := ((r.direct.getD floor #[]).getD a #[]).getD b noWay
def walk (r : @& Engine) (floor station cell : Nat) : Nat := ((r.far.getD floor #[]).getD station #[]).getD cell noWay
/-- The best cell to take an item from one station for another one, and the ticks of the whole way from a cell. -/
def pick (r : @& Engine) (floor cell from_ to : Nat) : Nat × Nat :=
  ((r.shop.layout.floors.getD floor default).touch.getD from_ #[]).foldl (init := (cell,noWay)) fun best q =>
    let d := ((r.pairs.getD floor #[]).getD q #[]).getD cell noWay + r.walk floor to q
    if d < best.2 then (q,d) else best
/-- The stacks of all returning items in a batch. -/
def content (r : @& Engine) (task : Nat) (have_ : Array Nat) : List Nat :=
  ((r.tasks.getD task default).inputs.toList.zip have_.toList).flatMap fun (i,k) => (List.replicate k (r.inside.getD i.1 [])).flatten
def ever (r : @& Engine) (a b : Nat) : Nat × Nat := (r.any.getD a #[]).getD b (noWay,noWay)

/-- The station to which an item goes next. `dist` gives the ticks to each station now, and `ways` is the least number of ways to the goal. With `pass` a
shelf or a belt can also shorten a way that is open. -/
def hop (r : @& Engine) (floor goal ways : Nat) (pass : Option Nat) (dist : Nat → Nat) (free : Nat → Bool) : Option Nat :=
  let whole := dist goal
  if whole < noWay && pass.all (whole ≤ ·) then some goal else
  let best := (List.range r.places.size).foldl (init := (none : Option (Nat × Nat))) fun best s =>
    let out? := match r.places.getD s .bin with | .shelf _ => some (s,60) | .belt to t => some (to,60+t) | _ => none
    match out? with
    | none => best
    | some (out,extra) =>
      if s = goal || out = goal then best else
      let (e,k) := r.ever out goal
      let d := dist s
      if !(d < noWay && e < noWay && free s) then best else
      let rest := r.way floor out goal
      let ok := if whole < noWay then d + rest + (pass.getD 0) < whole else rest < noWay || k < ways
      if ok && best.all (d+extra+e < ·.2) then some (s,d+extra+e) else best
  match best with | some (s,_) => some s | none => if whole < noWay then some goal else none
end Engine
end Gamelib.Workshop
