import Gamelib.Simulation.Workshop.Basic

/-! Play a round of a workshop with workers who follow simple rules. The result is a score that this team reaches, so it is a lower limit for the best
team. It does not predict real players: these workers see the whole floor, never talk and never plan further than the open orders. -/

namespace Gamelib.Workshop

/-- How a team works. After each job a worker rests for up to `pause` ticks. The team works on the first `look` open orders. In `stray` of 100 choices a
worker takes any useful job and not the best one. In `double` of 100 choices a worker walks to a job that a partner already does. The team notices
finished food up to `late` ticks after it is ready, and fetches its plate `early` ticks before. The team prepares for `ahead` further orders that it does not
know yet, but it starts no step that goes on alone for them. Workers put an item on a shelf for a partner on the other side if this saves more than `pass` ticks of the way.
One worker never does this. `roles` lists for each worker the names of the steps that this worker
does. The name `serve` stands for the way to the hatch. A worker without a list or with an empty list does everything. -/
structure Staff where
  workers : Nat := 2
  pause : Nat := 0
  look : Nat := 5
  stray : Nat := 0
  double : Nat := 0
  late : Nat := 0
  early : Nat := 60
  ahead : Nat := 0
  pass : Option Nat := some 20
  roles : List (List String) := []
  deriving Repr, DecidableEq, Inhabited

/-- How a worker spends the round, in ticks. `haul` is the time with an item in hand, `walk` the time without one. `stuck` counts the ticks behind a partner. -/
structure Tally where
  work : Nat := 0
  haul : Nat := 0
  walk : Nat := 0
  stuck : Nat := 0
  idle : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- The result of a round. The lists follow the order of the dishes, steps, stations, cells and workers of the workshop. -/
structure Round where
  score : Int := 0
  tips : Nat := 0
  served : Array Nat := #[]
  /-- Expired orders by dish. -/
  missed : Array Nat := #[]
  /-- Dish and ticks from the order to the meal, in the order of the meals. -/
  waits : Array (Nat × Nat) := #[]
  /-- Finished runs of each step, and the runs whose output was ruined. -/
  made : Array Nat := #[]
  ruined : Array Nat := #[]
  falls : Nat := 0
  workers : Array Tally := #[]
  /-- Ticks in which each station is not empty, and ticks in which its step moves on. -/
  full : Array Nat := #[]
  run : Array Nat := #[]
  /-- Ticks that a worker waited for the partner on this cell. -/
  jams : Array Nat := #[]
  /-- With `trace`, the tick, the worker and the next job of each choice. -/
  log : Array (Nat × Nat × String) := #[]
  deriving Repr, DecidableEq, Inhabited

/-- A shelf whose sides are this number of meters apart on foot serves to pass items. -/
def passGap : Nat := 10

/-! ## Tables for fast play -/

private def far_ : Nat := 1000000

private structure Task_ where
  kind : Nat
  inputs : Array (Nat × Nat)
  output : Nat
  work : Nat
  alone : Nat
  spoils : Option Nat
  scrub : Nat
  vessel : Option Nat
  deriving Inhabited

private inductive Place where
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
  private places : Array Place
  private tasks : Array Task_
  /-- The step that makes an item. -/
  private maker : Array (Option Nat)
  private dishes : Array (Nat × Dish)
  /-- Stations with items that return when the item is lost. -/
  private inside : Array (List Nat)
  /-- Ticks to a station from a cell, for each floor. -/
  private far : Array (Array (Array Nat))
  /-- Ticks to a cell from a cell, for each floor. -/
  private pairs : Array (Array (Array Nat))
  /-- Ticks between two stations on one floor. -/
  private direct : Array (Array (Array Nat))
  /-- Ticks between two stations with help from shelves and belts on any floor, and the least number of ways. -/
  private any : Array (Array (Nat × Nat))
  /-- Shelves with a long way or no way from one side to the other. -/
  private passes : Array Bool
  deriving Inhabited

/-- Ticks to the nearest of the goals from each cell of a floor. -/
def Floor.ticks (f : Floor) (w : Workshop) (goals : Array Nat) : Array Nat := Id.run do
  let mut far := goals.foldl (fun (a : Array Nat) g => a.setIfInBounds g 0) (Array.replicate f.links.size far_)
  let mut queue := goals
  let mut i := 0
  while h : i < queue.size do
    let k := queue[i]
    let d := far.getD k far_
    -- All ways go in both directions.
    for (q,diagonal) in f.links.getD k #[] do
      let e := d + w.stride diagonal
      if e < far.getD q 0 then
        far := far.set! q e
        queue := queue.push q
    i := i+1
  return far

private def least (l : Array Nat) (d : Array Nat) : Nat := l.foldl (fun m c => min m (d.getD c far_)) far_

/-- Prepare a workshop for many rounds. -/
def engine (w : Workshop) : Engine := Id.run do
  let items := w.items.toArray
  let item (i : String) : Nat := (items.findIdx? (· == i)).getD 0
  let kinds := ((w.steps.map (·.at_)) ++ w.stations.filterMap (·.use.kind?)).eraseDups.toArray
  let kind (k : String) : Nat := (kinds.findIdx? (· == k)).getD 0
  let places := (w.stations.map fun s => match s.use with
    | .crate i => Place.crate (item i) | .bench k => .bench (kind k) | .shelf k => .shelf (kind k) | .stack i n => .stack (item i) n
    | .hatch => .hatch | .bin => .bin | .belt to t => .belt ((w.stations.findIdx? (·.name == to)).getD 0) t).toArray
  let tasks := (w.steps.map fun s => ({
    kind := kind s.at_, inputs := (s.inputs.map fun (i,n) => (item i,n)).toArray, output := item s.output
    work := s.work, alone := s.alone, spoils := s.spoils, scrub := s.scrub, vessel := s.vessel.map item} : Task_)).toArray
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
  let ever := (Array.range n).map fun a => (Array.range n).map fun b => direct.foldl (fun m d => min m ((d.getD a #[]).getD b far_)) far_
  let mut any := ever.map (·.map fun d => (d,if d < far_ then 1 else far_))
  -- The stations at which an item can wait for the next worker, with the station that the first worker walks to.
  let stops : Array (Nat × Nat × Nat) := (Array.range n).filterMap fun r => match places.getD r .bin with
    | .shelf _ => some (r,r,60) | .belt to t => some (r,to,60+t) | _ => none
  for _ in [0:4] do
    let old := any
    any := (Array.range n).map fun a => (Array.range n).map fun b =>
      stops.foldl (init := (old.getD a #[]).getD b (far_,far_)) fun best (r,out,extra) =>
        let d := (ever.getD a #[]).getD r far_
        let (e,k) := (old.getD out #[]).getD b (far_,far_)
        if d < far_ && e < far_ then (min best.1 (d+extra+e),min best.2 (k+1)) else best
  let passes := (Array.range n).map fun s => (places.getD s .bin matches .shelf _) && direct.zipIdx.any fun (d,k) =>
    let cells := ((w.layout.floors.getD k default).touch.getD s #[]).toList
    d.size = n && cells.any fun c =>
      let way := (w.layout.floors.getD k default).ticks w #[c]
      cells.any fun e => passGap*w.pace ≤ way.getD e far_
  return {shop := w,places,tasks,maker,dishes := (w.dishes.map fun d => (item d.item,d)).toArray
          inside := (Array.range items.size).map (inner · 12),far,pairs := w.layout.floors.map fun f => (Array.range f.links.size).map fun c => f.ticks w #[c]
          direct,any,passes}

namespace Engine
private def way (r : Engine) (floor a b : Nat) : Nat := ((r.direct.getD floor #[]).getD a #[]).getD b far_
private def walk (r : Engine) (floor station cell : Nat) : Nat := ((r.far.getD floor #[]).getD station #[]).getD cell far_
/-- The best cell to take an item from one station for another one, and the ticks of the whole way from a cell. -/
private def pick (r : Engine) (floor cell from_ to : Nat) : Nat × Nat :=
  ((r.shop.layout.floors.getD floor default).touch.getD from_ #[]).foldl (init := (cell,far_)) fun best q =>
    let d := ((r.pairs.getD floor #[]).getD q #[]).getD cell far_ + r.walk floor to q
    if d < best.2 then (q,d) else best
/-- The stacks of all returning items in a batch. -/
private def content (r : Engine) (task : Nat) (have_ : Array Nat) : List Nat :=
  ((r.tasks.getD task default).inputs.toList.zip have_.toList).flatMap fun (i,k) => (List.replicate k (r.inside.getD i.1 [])).flatten
private def ever (r : Engine) (a b : Nat) : Nat × Nat := (r.any.getD a #[]).getD b (far_,far_)

/-- The station to which an item goes next. `dist` gives the ticks to each station now, and `ways` is the least number of ways to the goal. With `pass` a
shelf or a belt can also shorten a way that is open. -/
private def hop (r : Engine) (floor goal ways : Nat) (pass : Option Nat) (dist : Nat → Nat) (free : Nat → Bool) : Option Nat :=
  let whole := dist goal
  if whole < far_ && pass.all (whole ≤ ·) then some goal else
  let best := (List.range r.places.size).foldl (init := (none : Option (Nat × Nat))) fun best s =>
    let out? := match r.places.getD s .bin with | .shelf _ => some (s,60) | .belt to t => some (to,60+t) | _ => none
    match out? with
    | none => best
    | some (out,extra) =>
      if s = goal || out = goal then best else
      let (e,k) := r.ever out goal
      let d := dist s
      if !(d < far_ && e < far_ && free s) then best else
      let rest := r.way floor out goal
      let ok := if whole < far_ then d + rest + (pass.getD 0) < whole else rest < far_ || k < ways
      if ok && best.all (d+extra+e < ·.2) then some (s,d+extra+e) else best
  match best with | some (s,_) => some s | none => if whole < far_ then some goal else none
end Engine

/-! ## State -/

private inductive Phase where
  | fill
  | work (left : Nat)
  | alone (left : Nat)
  | ready (since notice : Nat)
  | ruined (left : Nat)
  deriving Inhabited, BEq

private inductive Slot where
  | empty
  | loose (item : Nat)
  | batch (task : Nat) (have_ : Array Nat) (phase : Phase)
  | stack (count : Nat)
  deriving Inhabited, BEq

/-- `move` brings an item from a station to the next one on the way to its `goal`. -/
private inductive Job where
  | move (from_ to goal item : Nat) (fetched : Bool)
  | work (at_ : Nat)
  /-- Throw the content of a station away. -/
  | clear (from_ bin : Nat) (fetched : Bool)
  | follow (at_ : Nat)
  deriving Inhabited, BEq

private def Job.describe (w : Workshop) : Job → String
  | .move from_ to _ item fetched =>
    let name (s : Nat) := ((w.stations[s]?).map (·.name)).getD "?"
    let item := (w.items[item]?).getD "?"
    if fetched then s!"{item} to {name to}" else s!"{item} from {name from_} to {name to}"
  | .work s => s!"work at {((w.stations[s]?).map (·.name)).getD "?"}"
  | .clear s .. => s!"clear {((w.stations[s]?).map (·.name)).getD "?"}"
  | .follow s => s!"follow to {((w.stations[s]?).map (·.name)).getD "?"}"

private structure Person where
  cell : Nat
  home : Nat
  wait : Nat := 0
  /-- The worker takes or puts an item when `wait` ends. -/
  acts : Bool := false
  held : Option Nat := none
  /-- The worker holds waste. -/
  waste : Bool := false
  job : Option Job := none
  /-- The cell at which the worker takes the item. -/
  spot : Option Nat := none
  /-- Ticks behind a partner. -/
  behind : Nat := 0
  /-- The worker has fallen and comes back when `wait` ends. -/
  gone : Bool := false
  /-- The worker walks in this tick. -/
  walks : Bool := false
  deriving Inhabited

private structure State where
  slots : Array Slot
  /-- Items on each belt with the tick of their arrival. -/
  belts : Array (Array (Nat × Nat))
  people : Array Person
  /-- Open orders: dish, tick of the order. -/
  orders : Array (Nat × Nat) := #[]
  deriving Inhabited

/-! ## Choice of the next jobs -/

private structure Offer where
  job : Job
  prio : Nat
  /-- The step, or the number of steps for the way to the hatch. -/
  role : Nat
  only : Option Nat := none
  /-- Start this step at the goal. -/
  start : Option Nat := none
  deriving Inhabited

private structure Ask where
  /-- Stations whose content has a use, and stations that get something. -/
  taken : Array Bool
  busy : Array Bool
  left : Array Nat
  hands : Array Bool
  belts : Array (Array (Nat × Nat))
  slots : Array Slot
  offers : Array Offer := #[]
  lack : List Nat := []
  shelf : Bool := false
  deriving Inhabited

private def flag (a : Array Bool) (i : Nat) : Bool := a.getD i false

variable (r : Engine) (c : Staff) (now floor : Nat) (st : State)

private def cost (floor a b : Nat) : Nat :=
  let d := r.way floor a b
  if d < far_ then d else 1000 + (r.ever a b).1

private def idleShelf (a : Ask) (s : Nat) : Bool := match r.places[s]? with
  | some (.shelf _) => !flag a.busy s && a.slots.getD s .empty == .empty
  | some (.belt _ ticks) => (a.belts.getD s #[]).size ≤ ticks/20
  | _ => false

/-- A station that has the item now. -/
private def source? (a : Ask) (item dest : Nat) : Option Nat :=
  ((List.range r.places.size).foldl (init := (none : Option (Nat × Nat))) fun best s =>
    let has := match r.places.getD s .bin,a.slots.getD s .empty with
      | .crate i,_ => i == item
      | .stack i _,_ => i == item && 0 < a.left.getD s 0
      | _,.loose i => i == item && !flag a.taken s
      | _,.batch t _ (.ready _ notice) => !flag a.taken s && notice ≤ now + c.early && (r.tasks[t]?).any fun t => t.output == item && t.vessel.isNone
      | _,_ => false
    let d := cost r floor s dest
    if has && s != dest && d < far_ && best.all (d < ·.2) then some (s,d) else best).map (·.1)

/-- Find a way to bring one more `item` to `dest` for an order with the number `prio`. Items, stations and workers that already serve an earlier need are taken.
`role` is the step at `dest`, and `start` starts it there. -/
private def want (item dest prio role : Nat) (start : Option Nat) : (fuel : Nat) → Ask → Ask
  | 0,a => a
  | fuel+1,a => Id.run do
    let pass := if st.people.size < 2 then none else c.pass
    let offer (a : Ask) (o : Offer) : Ask := {a with offers := a.offers.push o}
    -- A worker is on the way with this item.
    if let some j := (List.range st.people.size).find? fun j => !flag a.hands j && match (st.people.getD j default).job with
        | some (.move _ _ g i _) => g == dest && i == item | _ => false then
      return {a with hands := a.hands.set! j true}
    -- A free worker holds it.
    let holds := (List.range st.people.size).filter fun j =>
      let p := st.people.getD j default
      !flag a.hands j && p.job.isNone && p.held == some item && !p.gone
    if let some j := (holds.foldl (init := (none : Option (Nat × Nat))) fun best j =>
        let d := min (r.walk floor dest (st.people.getD j default).cell) (far_-1)
        if best.all (d < ·.2) then some (j,d) else best).map (·.1) then
      let cell := (st.people.getD j default).cell
      let ways := if r.far.any fun f => (f.getD dest #[]).getD cell far_ < far_ then 1 else far_
      match r.hop floor dest ways pass (r.walk floor · cell) (idleShelf r a) with
      | some to =>
        let a := {a with hands := a.hands.set! j true,busy := a.busy.set! to true}
        return offer a {job := .move to to dest item true,prio,role,only := some j,start}
      | none => return {a with hands := a.hands.set! j true}
    if let some s := source? r c now floor a item dest then
      let a := match r.places.getD s .bin with
        | .crate _ => a
        | .stack .. => {a with left := a.left.modify s (· - 1)}
        | _ => {a with taken := a.taken.set! s true}
      match r.hop floor dest (r.ever s dest).2 pass (r.way floor s) (fun t => t != s && idleShelf r a t) with
      | some to =>
        let a := if to = dest then a else {a with busy := a.busy.set! to true}
        return offer a {job := .move s to dest item false,prio,role,start}
      | none => return {a with shelf := a.shelf || r.way floor s dest ≥ far_}
    -- A worker puts it on a shelf, or a belt carries it.
    let puts := (List.range st.people.size).find? fun j => !flag a.hands j && match (st.people.getD j default).job with
      | some (.move _ to g i _) => to == g && i == item && (r.places.getD g .bin matches .shelf _) && !(a.slots.getD g .empty matches .batch ..) | _ => false
    if let some j := puts then return {a with hands := a.hands.set! j true}
    if let some b := (List.range a.belts.size).find? fun b => (a.belts.getD b #[]).any (·.1 == item) then
      return {a with belts := a.belts.modify b fun l => l.eraseIdxIfInBounds ((l.findIdx? (·.1 == item)).getD 0)}
    let some made := r.maker.getD item none | return a
    let some t := r.tasks[made]? | return a
    -- A batch that is on its way.
    let batch := (List.range r.places.size).foldl (init := (none : Option (Nat × Nat))) fun best s =>
      match a.slots.getD s .empty with
      | .batch u have_ phase => if u != made || flag a.taken s || (phase matches .ruined _) then best else
        -- The batch that needs the least comes first.
        let left := match phase with
          | .ready .. => 0 | .alone l => 1+l | .work l => 10000+l | _ => 20000 + 100*((t.inputs.map (·.2)).sum - have_.sum)
        let left := left + min 9000 (cost r floor s dest)/4
        if best.all (left < ·.2) then some (s,left) else best
      | _ => best
    if let some (s,_) := batch then
      let mut a := {a with taken := a.taken.set! s true}
      match a.slots.getD s .empty with
      | .batch _ have_ phase => match phase with
        | .fill =>
          for h : i in [0:t.inputs.size] do
            let (k,n) := t.inputs[i]
            for _ in [0:n - have_.getD i 0] do a := want k s prio made none fuel a
        | .work _ =>
          unless st.people.any (·.job == some (.work s)) do a := offer a {job := .work s,prio,role := made}
        | .alone left => if let some v := t.vessel then if left ≤ c.early then a := want v s prio made none fuel a
        | .ready _ notice => if let some v := t.vessel then if notice ≤ now + c.early then a := want v s prio made none fuel a
        | .ruined _ => pure ()
      | _ => pure ()
      return a
    -- A new batch.
    let choice := (List.range r.places.size).foldl (init := (none : Option (Nat × Nat))) fun best s =>
      let slot := a.slots.getD s .empty
      let (fits,shelf) := match r.places.getD s .bin with | .bench k => (k == t.kind,false) | .shelf k => (k == t.kind,true) | _ => (false,false)
      if !fits || flag a.busy s then best else
      let adopts := match slot with | .loose i => shelf && !flag a.taken s && t.inputs.any (·.1 == i) | _ => false
      if slot != .empty && !adopts then best else
      let parts := t.inputs.foldl (init := cost r floor s dest) fun sum (i,n) => match source? r c now floor a i s with
        | some o => sum + n*min far_ (cost r floor o s) | none => sum
      let total := parts + (if flag r.passes s then 3000 else 0) + (if adopts then 0 else 100)
      if total < far_ && best.all (total < ·.2) then some (s,total) else best
    let some (s,_) := choice | do
      let mut a := {a with lack := if a.lack.contains t.kind then a.lack else t.kind :: a.lack}
      -- All stations of this kind are full. Prepare the inputs, but do not bring them.
      if let some s := (List.range r.places.size).find? fun s => (match r.places.getD s .bin with | .bench k => k == t.kind | _ => false) then
        for (k,n) in t.inputs do
          for _ in [0:n] do
            let before := a.offers
            a := want k s prio made none fuel a
            let fresh := (a.offers.extract before.size a.offers.size).filter fun o => match o.job with
              | .move _ _ goal _ _ => goal != s | _ => true
            a := {a with offers := before ++ fresh}
      return a
    let have_ := match a.slots.getD s .empty with
      | .loose i => t.inputs.map fun (j,_) => if i == j then 1 else 0
      | _ => t.inputs.map fun _ => 0
    let mut a := {a with busy := a.busy.set! s true,taken := a.taken.set! s true}
    if have_.sum != 0 then a := {a with slots := a.slots.set! s (.batch made have_ .fill)}
    for h : i in [0:t.inputs.size] do
      let (k,n) := t.inputs[i]
      for _ in [0:n - have_.getD i 0] do a := want k s prio made (some made) fuel a
    return a

/-- The offers for all open orders. The first orders come first. -/
private def ask : Ask := Id.run do
  let n := r.places.size
  let none_ := Array.replicate n false
  -- A batch without an input that nobody serves any more is no batch.
  let coming (s : Nat) : Bool := st.people.any fun p => match p.job with | some (.move _ _ g _ _) => g == s | _ => false
  let slots := st.slots.zipIdx.map fun (slot,s) => match slot with
    | .batch _ have_ .fill => if have_.sum = 0 && !coming s then .empty else slot
    | _ => slot
  let mut a : Ask := {taken := none_,busy := none_,left := slots.map fun | .stack k => k | _ => 0
                      hands := st.people.map fun _ => false,belts := st.belts,slots}
  for p in st.people do
    match p.job with
    | some (.move from_ to _ _ fetched) =>
      a := {a with busy := a.busy.set! to true}
      if !fetched then
        a := match r.places.getD from_ .bin with
          | .crate _ => a
          | .stack .. => {a with left := a.left.modify from_ (· - 1)}
          | _ => {a with taken := a.taken.set! from_ true}
    | some (.clear from_ _ false) => a := {a with taken := a.taken.set! from_ true,busy := a.busy.set! from_ true}
    | _ => pure ()
  let hatch (item : Nat) : Nat := ((List.range n).foldl (init := (none : Option (Nat × Nat))) fun best s =>
    if r.places.getD s .bin != .hatch then best else
    let d := (List.range n).foldl (fun m o => match a.slots.getD o .empty with
      | .loose i => if i == item then min m (cost r floor o s) else m | _ => m) far_
    if best.all (d < ·.2) then some (s,d) else best).map (·.1) |>.getD 0
  -- The first order that expires comes first.
  let orders := st.orders.map fun (d,t) => (d,t + ((r.dishes[d]?).map (·.2.patience)).getD 0)
  for ((d,_),k) in (orders.qsort fun x y => x.2 < y.2).zipIdx do
    let before := a.offers.size
    let item := ((r.dishes[d]?).map (·.1)).getD 0
    a := want r c now floor st item (hatch item) k r.tasks.size none 12 a
    if c.look ≤ k then a := {a with offers := a.offers.extract 0 before}
  let (lack₀,shelf₀) := (a.lack,a.shelf)
  -- Prepare for orders that can come next, the most frequent dishes first.
  let menu := (r.dishes.zipIdx.toList.flatMap fun ((_,d),i) => (List.range d.weight).map fun k => (k,i)).mergeSort (fun x y => x.1 ≤ y.1) |>.toArray
  if !menu.isEmpty then
    for k in [0:c.ahead] do
      let before := a.offers.size
      let item := ((r.dishes[(menu.getD (k % menu.size) (0,0)).2]?).map (·.1)).getD 0
      a := want r c now floor st item (hatch item) (orders.size+1+k) r.tasks.size none 12 a
      let useful (o : Offer) : Bool := (r.tasks[o.role]?).any (·.alone = 0) && match o.job with
        | .move _ _ _ i _ => (r.inside.getD i []).isEmpty | _ => true
      a := {a with offers := a.offers.extract 0 before ++ (a.offers.extract before a.offers.size).filter useful,lack := [],shelf := false}
  let bin? (s : Nat) : Option Nat := (List.range n).find? fun b => r.places.getD b .bin == .bin && r.way floor s b < far_
  let used (s : Nat) : Bool := st.people.any fun p => match p.job with
    | some (.work b) => b == s | some (.move f t g _ _) => f == s || t == s || g == s | some (.clear f ..) => f == s | _ => false
  for s in [0:n] do
    if let .batch t _ (.ruined _) := a.slots.getD s .empty then
      unless used s do a := {a with offers := a.offers.push {job := .work s,prio := 1,role := t}}
  -- Clear a station that is in the way.
  let mut lack := lack₀
  let mut shelf := shelf₀
  -- First put finished parts on a shelf.
  for s in [0:n] do
    let .bench k := r.places.getD s .bin | continue
    unless lack.contains k do continue
    let .batch t _ (.ready ..) := a.slots.getD s .empty | continue
    let task := r.tasks.getD t default
    if task.vessel.isSome || used s then continue
    if a.offers.any fun o => match o.job with | .move f .. => f == s | _ => false then continue
    let near := (List.range n).foldl (init := (none : Option (Nat × Nat))) fun best q =>
      let d := r.way floor s q
      if (r.places.getD q .bin matches .shelf _) && !flag r.passes q && idleShelf r a q && d < far_ && best.all (d < ·.2) then some (q,d) else best
    if let some (q,_) := near then
      a := {a with offers := a.offers.push {job := .move s q q task.output false,prio := 2,role := r.tasks.size+1},busy := a.busy.set! q true}
      lack := lack.filter (· != k)
  for s in [0:n] do
    let (kind,isShelf) := match r.places.getD s .bin with | .bench k => (some k,false) | .shelf k => (some k,true) | _ => (none,false)
    let some k := kind | continue
    unless lack.contains k || (shelf && isShelf) do continue
    let slot := a.slots.getD s .empty
    if slot == .empty || flag a.taken s || flag a.busy s || used s then continue
    if slot matches .batch _ _ (.work _) || slot matches .batch _ _ (.alone _) || slot matches .batch _ _ (.ruined _) then continue
    if let some b := bin? s then
      a := {a with offers := a.offers.push {job := .clear s b false,prio := 1,role := r.tasks.size+1}}
      lack := lack.filter (· != k)
      if isShelf then shelf := false
  return a

/-! ## Play -/

/-- Put an item into a station. The answer is the new content and the load of the worker, or `none` if the station does not accept it. -/
private def put (slot : Slot) (s item : Nat) : Option (Slot × Option Nat) := do
  let place ← r.places[s]?
  let shelf := place matches .shelf _
  match slot with
  | .empty => if shelf then some (.loose item,none) else none
  | .stack k => match place with | .stack i _ => if i == item then some (.stack (k+1),none) else none | _ => none
  | .batch t have_ phase =>
    let task ← r.tasks[t]?
    match phase with
    | .fill =>
      let i ← task.inputs.findIdx? (·.1 == item)
      let (_,need) ← task.inputs[i]?
      if need ≤ have_.getD i 0 then none
      let have_ := have_.modify i (· + 1)
      if (task.inputs.zipIdx.all fun ((_,n),i) => n ≤ have_.getD i 0) then
        some (.batch t have_ (if 0 < task.work then .work task.work else .alone task.alone),none)
      else some (.batch t have_ .fill,none)
    | .ready .. => if task.vessel == some item then some (.empty,some task.output) else none
    | _ => none
  | .loose _ => none

/-- The first cell of a way to one of the goals that avoids the cells of the partners. -/
private def detour? (cell : Nat) (goal : Array Nat) (blocked : Nat → Bool) (within : Nat) : Option Nat := Id.run do
  let f := r.shop.layout.floors.getD floor default
  let mut far := (Array.replicate f.links.size far_).setIfInBounds cell 0
  let mut first := Array.replicate f.links.size cell
  let mut queue := #[cell]
  let mut i := 0
  while h : i < queue.size do
    let k := queue[i]
    let d := far.getD k far_
    for (q,diagonal) in f.links.getD k #[] do
      let e := d + r.shop.stride diagonal
      if !blocked q && e ≤ within && e < far.getD q 0 then
        far := far.set! q e
        first := first.set! q (if k = cell then q else first.getD k cell)
        queue := queue.push q
    i := i+1
  let best := goal.foldl (init := (far_,cell)) fun best g => let d := far.getD g far_; if d < best.1 then (d,g) else best
  return if best.1 < far_ && best.2 != cell then some (first.getD best.2 cell) else none

/-- Play one round. The same crew and seed give the same round. The orders depend only on the seed and on the pace of the meals. -/
def Engine.play (r : Engine) (c : Staff) (seed : Nat := 0) (trace : Bool := false) : Round := Id.run do
  let w := r.shop
  let n := r.places.size
  let cells := ((w.layout.floors[0]?).map (·.links.size)).getD 0
  let zeros := Array.replicate n 0
  let homes := w.starts.toArray
  let serve := r.tasks.size
  let roles : Array (Option (Array Bool)) := (Array.range c.workers).map fun j => match c.roles[j]? with
    | some (x :: l) => some ((w.steps.map fun s => (x :: l).contains s.name).toArray.push ((x :: l).contains "serve"))
    | _ => none
  let may (j role : Nat) : Bool := ((roles[j]?).join).all fun l => serve < role || flag l role
  let some (_,floor₀,_) := w.layout.spans[0]? | return {}
  if homes.isEmpty then return {}
  let mut out : Round := {
    served := r.dishes.map fun _ => 0,missed := r.dishes.map fun _ => 0,made := r.tasks.map fun _ => 0,ruined := r.tasks.map fun _ => 0
    workers := Array.replicate c.workers {},full := zeros,run := zeros,jams := Array.replicate cells 0}
  let mut st : State := {
    slots := r.places.map fun | .stack _ k => .stack k | _ => .empty
    belts := Array.replicate n #[]
    people := (Array.range c.workers).map fun j => let h := homes.getD (j % homes.size) 0; {cell := h,home := h}}
  let mut dice := Lab.Dice.ofSeed (104729*seed+7)
  let draws := w.draws (w.time/w.stream.every + 200) seed
  let mut drawn := 0
  let mut next := w.stream.every
  let mut returns : Array (Nat × Nat) := #[]
  let mut floor := floor₀
  let mut span := 0
  let mut dirty := true
  for now in [0:w.time] do
    -- The floor changes.
    if let some (at_,f,move) := w.layout.spans[span+1]? then
      if at_ ≤ now then
        span := span+1
        floor := f
        dirty := true
        unless move.isEmpty do
          for j in [0:c.workers] do
            let some p := st.people[j]? | continue
            if p.gone then continue
            match move.getD p.cell none with
            | some q => st := {st with people := st.people.set! j {p with cell := q}}
            | none =>
              -- The worker falls and loses the item.
              if let some i := p.held then for s in r.inside.getD i [] do returns := returns.push (now + w.fall,s)
              out := {out with falls := out.falls+1}
              st := {st with people := st.people.set! j {p with held := none,waste := false,job := none,acts := false,gone := true,wait := w.fall,cell := cells}}
    -- Orders.
    for (d,t) in st.orders do
      if t + ((r.dishes[d]?).map (·.2.patience)).getD 0 ≤ now then
        out := {out with missed := out.missed.modify d (· + 1),score := out.score - w.stream.fine}
        st := {st with orders := st.orders.filter (· != (d,t))}
        dirty := true
    for _ in [0:w.stream.most] do
      if st.orders.size < w.stream.most && (next ≤ now || st.orders.size < w.stream.least) then
        if let some d := draws[drawn]? then
          st := {st with orders := st.orders.push (d,now)}
          drawn := drawn+1
          next := now + w.stream.every
          dirty := true
    if returns.any (·.1 ≤ now) then
      for (t,s) in returns do
        if t ≤ now then st := {st with slots := st.slots.modify s fun | .stack k => .stack (k+1) | x => x}
      returns := returns.filter (now < ·.1)
      dirty := true
    -- Stations.
    for s in [0:n] do
      match st.slots.getD s .empty with
      | .empty | .stack _ => pure ()
      | .batch t have_ phase =>
        out := {out with full := out.full.modify s (· + 1)}
        let some task := r.tasks[t]? | continue
        let set (st : State) (x : Slot) : State := {st with slots := st.slots.set! s x}
        match phase with
        | .alone left =>
          if left ≤ 1 then
            out := {out with made := out.made.modify t (· + 1),run := out.run.modify s (· + left)}
            let (k,d) := if c.late = 0 then (0,dice) else dice.roll (c.late+1)
            dice := d
            st := if task.vessel.isNone && (r.places.getD s .bin matches .shelf _) then set st (.loose task.output)
              else set st (.batch t have_ (.ready now (now+k)))
            dirty := true
          else
            out := {out with run := out.run.modify s (· + 1)}
            st := set st (.batch t have_ (.alone (left-1)))
        | .ready since notice =>
          if notice == now then dirty := true
          if task.spoils.any (since + · ≤ now) then
            for q in r.content t (task.inputs.map fun (i : Nat × Nat) => i.2) do returns := returns.push (now+1,q)
            out := {out with ruined := out.ruined.modify t (· + 1)}
            st := set st (.batch t have_ (.ruined task.scrub))
            dirty := true
        | _ => pure ()
      | .loose _ => out := {out with full := out.full.modify s (· + 1)}
      if let .belt to _ := r.places.getD s .bin then
        if let some (i,t) := (st.belts.getD s #[])[0]? then
          -- A batch at the end can need the item.
          if t ≤ now then
            if let some (x,none) := put r (st.slots.getD to .empty) to i then
              st := {st with slots := st.slots.set! to x,belts := st.belts.modify s (·.eraseIdxIfInBounds 0)}
              dirty := true
    -- New jobs.
    let free (p : Person) : Bool := p.job.isNone && !p.gone && p.wait = 0
    if (dirty || now % 20 = 0) && st.people.any free then
      dirty := false
      let mut a := ask r c now floor st
      st := {st with slots := a.slots}
      let mut offers := a.offers
      let mut open_ := (List.range c.workers).filter fun j => free (st.people.getD j default)
      -- Weak workers sometimes run after a partner.
      if 0 < c.double then
        for j in open_ do
          let p := st.people.getD j default
          if p.held.isNone then
            let (yes,d) := dice.chance c.double
            dice := d
            if yes then
              if let some s := (List.range c.workers).findSome? fun k => if k = j then none else match (st.people.getD k default).job with
                  | some (.move f t _ _ got) => some (if got then t else f) | some (.work s) => some s | _ => none then
                if r.walk floor s p.cell < far_ then
                  st := {st with people := st.people.set! j {p with job := some (.follow s)}}
                  open_ := open_.filter (· != j)
      for _ in [0:c.workers] do
        let mut best : Option (Nat × Nat × Nat) := none
        for j in open_ do
          let p := st.people.getD j default
          for k in [0:offers.size] do
            let some o := offers[k]? | continue
            let ok := match o.only with | some i => i == j | none => p.held.isNone && !p.waste
            if !ok || !may j o.role then continue
            let d := match o.job with
              | .move f t _ _ got => if got then r.walk floor t p.cell else (r.pick floor p.cell f t).2
              | .work s | .follow s | .clear s .. => r.walk floor s p.cell
            if d < far_ && best.all (80*o.prio + d < ·.2.2) then best := some (j,k,80*o.prio+d)
        let some (j,k,_) := best | break
        let p := st.people.getD j default
        let (odd,d) := if c.stray = 0 then (false,dice) else dice.chance c.stray
        dice := d
        let mut k := k
        if odd && p.held.isNone then
          let (i,d) := dice.roll offers.size
          dice := d
          if let some o := offers[i]? then
            let first := match o.job with | .move f .. => f | .work s | .follow s => s | .clear f .. => f
            if o.only.isNone && may j o.role && r.walk floor first p.cell < far_ then k := i
        let some o := offers[k]? | break
        let spot := match o.job with | .move f t _ _ false => some (r.pick floor p.cell f t).1 | _ => none
        st := {st with people := st.people.set! j {p with job := some o.job,spot}}
        if trace then out := {out with log := out.log.push (now,j,o.job.describe w)}
        if let (some t,.move _ _ g _ _) := (o.start,o.job) then
          if st.slots.getD g .empty == .empty then
            st := {st with slots := st.slots.set! g (.batch t (((r.tasks[t]?).map (·.inputs)).getD #[] |>.map fun _ => 0) .fill)}
        offers := offers.eraseIdxIfInBounds k
        open_ := open_.filter (· != j)
      -- Put an item away that nobody needs now.
      for j in open_ do
        let p := st.people.getD j default
        let some i := p.held | continue
        a := {a with slots := st.slots}
        for q in st.people do if let some (.move _ t _ _ _) := q.job then a := {a with busy := a.busy.set! t true}
        -- Shelves between two parts of the floor stay free for the way across.
        let near := (List.range n).foldl (init := (none : Option (Nat × Nat))) fun best s =>
          let own := match r.places.getD s .bin,st.slots.getD s .empty with | .stack x _,.stack _ => x == i | _,_ => false
          let ok := own || ((r.places.getD s .bin matches .shelf _) && idleShelf r a s)
          let d := r.walk floor s p.cell
          let e := d + (if flag r.passes s && (may j r.tasks.size) then 500 else 0)
          if ok && d < far_ && best.all (e < ·.2) then some (s,e) else best
        if let some (s,_) := near then
          st := {st with people := st.people.set! j {p with job := some (.move s s s i true)}}
          a := {a with busy := a.busy.set! s true}
    -- Workers.
    for j in [0:c.workers] do
      let some p := st.people[j]? | continue
      let save (st : State) (p : Person) : State := {st with people := st.people.set! j p}
      let note (out : Round) (f : Tally → Tally) : Round := {out with workers := out.workers.modify j f}
      let load (t : Tally) : Tally := if p.held.isSome || p.waste then {t with haul := t.haul+1} else {t with walk := t.walk+1}
      if 1 < p.wait || (p.wait = 1 && !p.acts && !p.gone) then
        st := save st {p with wait := p.wait-1}
        out := note out fun t => if p.gone then {t with idle := t.idle+1} else if p.walks || p.acts then load t else {t with idle := t.idle+1}
        continue
      if p.gone then
        st := save st {p with gone := false,wait := 0,cell := p.home}
        out := note out fun t => {t with idle := t.idle+1}
        dirty := true
        continue
      let mut p := {p with wait := 0,walks := false}
      let (rest,d) := if c.pause = 0 || !p.acts then (0,dice) else dice.roll (c.pause+1)
      if p.acts then
        -- The hand reaches the station.
        dice := d
        p := {p with acts := false}
        dirty := true
        out := note out load
        match p.job with
        | some (.move from_ to goal item false) =>
          let give : Option Slot := match r.places.getD from_ .bin,st.slots.getD from_ .empty with
            | .crate i,s => if i == item then some s else none
            | .stack i _,.stack k => if i == item && 0 < k then some (.stack (k-1)) else none
            | _,.loose i => if i == item then some .empty else none
            | _,.batch t _ (.ready ..) => if (r.tasks[t]?).any fun t => t.output == item && t.vessel.isNone then some .empty else none
            | _,_ => none
          match give with
          | some s =>
            st := {st with slots := st.slots.set! from_ s}
            p := {p with held := some item,spot := none,job := some (.move from_ to goal item true)}
          | none => p := {p with job := none}
        | some (.move _ to _ item true) =>
          let mut done := false
          match r.places.getD to .bin with
          | .hatch =>
            let first := (st.orders.zipIdx.filter fun ((d,_),_) => (r.dishes[d]?).any (·.1 == item)).foldl (init := (none : Option (Nat × Nat × Nat)))
              fun best ((d,t),i) => if best.all (t < ·.2.1) then some (d,t,i) else best
            if let some (d,t,i) := first then
              let dish := ((r.dishes[d]?).map (·.2)).getD default
              let tip := dish.tip*(dish.patience - (now-t))/(max 1 dish.patience)
              out := {out with score := out.score + dish.price + tip,tips := out.tips+tip,served := out.served.modify d (· + 1),waits := out.waits.push (d,now-t)}
              st := {st with orders := st.orders.eraseIdxIfInBounds i}
              if let some b := dish.returns then
                if let some s := r.places.findIdx? fun | .stack k _ => w.items[k]? == some b | _ => false then returns := returns.push (now+w.back,s)
              p := {p with held := none}
              done := true
          | .bin =>
            for s in r.inside.getD item [] do returns := returns.push (now+1,s)
            p := {p with held := none}
            done := true
          | .belt _ ticks =>
            st := {st with belts := st.belts.modify to (·.push (item,now+ticks))}
            p := {p with held := none}
            done := true
          | _ =>
            if let some (s,load) := put r (st.slots.getD to .empty) to item then
              st := {st with slots := st.slots.set! to s}
              p := {p with held := load}
              done := true
          p := {p with job := none,wait := if done then rest else 0}
        | some (.clear from_ bin false) =>
          let back := match st.slots.getD from_ .empty with
            | .loose i => some (r.inside.getD i [])
            | .batch t _ (.ready ..) => some (r.content t ((r.tasks.getD t default).inputs.map fun (i : Nat × Nat) => i.2))
            | .batch t have_ .fill => some (r.content t have_)
            | _ => none
          match back with
          | some l =>
            for s in l do returns := returns.push (now+1,s)
            st := {st with slots := st.slots.set! from_ .empty}
            p := {p with waste := true,job := some (.clear from_ bin true)}
          | none => p := {p with job := none}
        | some (.clear _ _ true) => p := {p with waste := false,job := none,wait := rest}
        | _ => p := {p with job := none}
        st := save st p
        continue
      let some job := p.job | do
        st := save st p
        out := note out fun t => {t with idle := t.idle+1}
        continue
      let goal := match job with | .move f t _ _ got => if got then t else f | .work s | .follow s => s | .clear f b got => if got then b else f
      -- After a change of the floor the chosen cell can lie outside the reach.
      let touch := (w.layout.floors.getD floor default).touch.getD goal #[]
      let spot := match p.job with
        | some (.move _ _ _ _ false) => p.spot.filter fun q => touch.contains q && ((r.pairs.getD floor #[]).getD q #[]).getD p.cell far_ < far_
        | _ => none
      let way (cell : Nat) : Nat := match spot with | some q => ((r.pairs.getD floor #[]).getD q #[]).getD cell far_ | none => r.walk floor goal cell
      let d := way p.cell
      if d = 0 then
        match job with
        | .work s =>
          match st.slots.getD s .empty with
          | .batch t have_ (.work left) =>
            out := {(note out fun t => {t with work := t.work+1}) with run := out.run.modify s (· + 1)}
            if left ≤ 1 then
              let task := r.tasks.getD t default
              dirty := true
              let (rest,d) := if c.pause = 0 then (0,dice) else dice.roll (c.pause+1)
              dice := d
              p := {p with job := none,wait := rest}
              st := {st with slots := st.slots.set! s (.batch t have_ (.alone task.alone))}
            else st := {st with slots := st.slots.set! s (.batch t have_ (.work (left-1)))}
          | .batch t have_ (.ruined left) =>
            out := note out fun t => {t with work := t.work+1}
            if left ≤ 1 then
              dirty := true
              p := {p with job := none}
              st := {st with slots := st.slots.set! s .empty}
            else st := {st with slots := st.slots.set! s (.batch t have_ (.ruined (left-1)))}
          | _ =>
            out := note out fun t => {t with idle := t.idle+1}
            p := {p with job := none}
            dirty := true
        | .follow _ =>
          out := note out fun t => {t with idle := t.idle+1}
          p := {p with job := none,wait := 10}
          dirty := true
        | .move _ to _ item got =>
          -- Wait with a plate until the food is ready, and with a dish until the shelf is free.
          let early := got && match r.places.getD to .bin with
            | .hatch | .bin | .belt .. => false
            | _ => (put r (st.slots.getD to .empty) to item).isNone && match st.slots.getD to .empty with
              | .batch _ _ (.alone _) => true | _ => false
          if early then out := note out fun t => {t with idle := t.idle+1}
          else
            out := note out load
            p := {p with acts := true,wait := w.grab-1}
        | .clear .. =>
          out := note out load
          p := {p with acts := true,wait := w.grab-1}
        st := save st p
        continue
      if far_ ≤ d then
        -- The floor has changed, and the way is closed.
        p := {p with job := match job with | .clear _ _ true => p.job | _ => none}
        dirty := true
        out := note out fun t => {t with idle := t.idle+1}
        st := save st p
        continue
      let blocked (q : Nat) : Bool := (List.range c.workers).any fun k => k != j && (st.people.getD k default).cell == q
      let links := (w.layout.floors.getD floor default).links.getD p.cell #[]
      let aim := links.foldl (init := (none : Option (Nat × Nat × Nat))) fun best (q,diagonal) =>
        let e := way q + w.stride diagonal
        -- Of two ways with the same length the free one comes first.
        let e := 2*e + if blocked q then 1 else 0
        if best.all (e < ·.2.1) then some (q,e,w.stride diagonal) else best
      let some (q,_,step) := aim | do
        out := note out fun t => {t with idle := t.idle+1}
        st := save st p
        continue
      let mut to := some (q,step)
      if blocked q then
        to := none
        if p.behind % 5 = 0 then
          if let some q := detour? r floor p.cell (match spot with | some q => #[q] | none => touch) blocked (d + 6*w.pace) then
            to := some (q,((links.find? (·.1 == q)).map fun l => w.stride l.2).getD w.pace)
      match to with
      | some (q,step) =>
        p := {p with cell := q,wait := step-1,walks := true,behind := 0}
        out := note out load
        st := save st p
      | none =>
        out := {(note out fun t => {t with stuck := t.stuck+1}) with jams := out.jams.modify q (· + 1)}
        p := {p with behind := p.behind+1}
        if w.squeeze ≤ p.behind then
          -- They change places.
          if let some k := (List.range c.workers).find? fun k => k != j && (st.people.getD k default).cell == q then
            let o := st.people.getD k default
            st := {st with people := st.people.set! k {o with cell := p.cell,wait := o.wait+step}}
            p := {p with cell := q,wait := step-1,walks := true,behind := 0}
        st := save st p
  return out

/-- Play the seeds from `first` on in parallel. -/
def Engine.rounds (r : Engine) (c : Staff) (runs : Nat) (first : Nat := 0) : List Round :=
  Lab.sweep runs fun k => r.play c (first+k)

end Gamelib.Workshop
