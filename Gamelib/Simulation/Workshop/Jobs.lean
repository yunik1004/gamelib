import Gamelib.Simulation.Workshop.Engine

/-! The state of a round, and the jobs that open orders give to the workers. An order asks for its dish, each dish for its parts, and each part for the station that makes it. -/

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

namespace Engine

/-! ## State -/

/-- The state of a batch. `ready` holds the tick of its end and the tick at which the team notices it. -/
inductive Phase where
  | fill
  | work (left : Nat)
  | alone (left : Nat)
  | ready (since notice : Nat)
  | ruined (left : Nat)
  deriving Inhabited, BEq

/-- The content of a station. -/
inductive Slot where
  | empty
  | loose (item : Nat)
  | batch (task : Nat) (have_ : Array Nat) (phase : Phase)
  | stack (count : Nat)
  deriving Inhabited, BEq

/-- `move` brings an item from a station to the next one on the way to its `goal`. -/
inductive Job where
  | move (from_ to goal item : Nat) (fetched : Bool)
  | work (at_ : Nat)
  /-- Throw the content of a station away. -/
  | clear (from_ bin : Nat) (fetched : Bool)
  | follow (at_ : Nat)
  deriving Inhabited, BEq

/-- A job in words, for the log. -/
def Job.describe (w : Workshop) : Job → String
  | .move from_ to _ item fetched =>
    let name (s : Nat) := ((w.stations[s]?).map (·.name)).getD "?"
    let item := (w.items[item]?).getD "?"
    if fetched then s!"{item} to {name to}" else s!"{item} from {name from_} to {name to}"
  | .work s => s!"work at {((w.stations[s]?).map (·.name)).getD "?"}"
  | .clear s .. => s!"clear {((w.stations[s]?).map (·.name)).getD "?"}"
  | .follow s => s!"follow to {((w.stations[s]?).map (·.name)).getD "?"}"

/-- The station to which the worker goes first. -/
def Job.first : Job → Nat | .move f .. | .clear f .. | .work f | .follow f => f

/-- A worker of the round. -/
structure Person where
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
  /-- The cell of that partner. -/
  front : Nat := 0
  /-- The worker has fallen and comes back when `wait` ends. -/
  gone : Bool := false
  /-- The worker walks in this tick. -/
  walks : Bool := false
  deriving Inhabited

/-- Everything that the choice of the jobs reads. -/
structure State where
  slots : Array Slot
  /-- Items on each belt with the tick of their arrival. -/
  belts : Array (Array (Nat × Nat))
  people : Array Person
  /-- Open orders: dish, tick of the order. -/
  orders : Array (Nat × Nat) := #[]
  deriving Inhabited

/-! ## Choice of the next jobs -/

/-- A job that somebody can take. A smaller `prio` is more urgent. -/
structure Offer where
  job : Job
  prio : Nat
  /-- The step, or the number of steps for the way to the hatch. -/
  role : Nat
  only : Option Nat := none
  /-- Start this step at the goal. -/
  start : Option Nat := none
  deriving Inhabited

/-- The offers, and what already serves a need: stations, items in stacks, on belts and in hands. -/
structure Ask where
  /-- Stations whose content has a use, and stations that get something. -/
  taken : Array Bool
  busy : Array Bool
  left : Array Nat
  hands : Array Bool
  belts : Array (Array (Nat × Nat))
  slots : Array Slot
  offers : Array Offer := #[]
  /-- Kinds of benches and shelves without a free station. -/
  lack : List Nat := []
  /-- An item needs a free shelf for its way. -/
  shelf : Bool := false
  deriving Inhabited

def flag (a : Array Bool) (i : Nat) : Bool := a.getD i false

-- Many threads read one engine. A borrowed engine needs no count of its references, and this makes a round faster by a third.
variable (r : @& Engine) (c : @& Staff) (now floor : Nat) (st : @& State)

private def cost (floor a b : Nat) : Nat :=
  let d := r.way floor a b
  if d < noWay then d else 1000 + (r.ever a b).1

def idleShelf (a : Ask) (s : Nat) : Bool := match r.places[s]? with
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
    if has && s != dest && d < noWay && best.all (d < ·.2) then some (s,d) else best).map (·.1)

/-- A worker who is on the way to `dest` with this item. -/
private def carrier? (a : Ask) (item dest : Nat) : Option Nat := (List.range st.people.size).find? fun j => !flag a.hands j && match (st.people.getD j default).job with
  | some (.move _ _ g i _) => g == dest && i == item | _ => false

/-- The nearest free worker who holds this item. -/
private def holder? (a : Ask) (item dest : Nat) : Option Nat :=
  let holds := (List.range st.people.size).filter fun j =>
    let p := st.people.getD j default
    !flag a.hands j && p.job.isNone && p.held == some item && !p.gone
  (holds.foldl (init := (none : Option (Nat × Nat))) fun best j =>
      let d := min (r.walk floor dest (st.people.getD j default).cell) (noWay-1)
      if best.all (d < ·.2) then some (j,d) else best).map (·.1)

/-- A batch of the step `made` that is on its way. The one that needs the least comes first. -/
private def batch? (a : Ask) (made dest : Nat) (t : Task) : Option Nat :=
  ((List.range r.places.size).foldl (init := (none : Option (Nat × Nat))) fun best s =>
    match a.slots.getD s .empty with
    | .batch u have_ phase => if u != made || flag a.taken s || (phase matches .ruined _) then best else
        let left := match phase with
        | .ready .. => 0 | .alone l => 1+l | .work l => 10000+l | _ => 20000 + 100*((t.inputs.map (·.2)).sum - have_.sum)
      let left := left + min 9000 (cost r floor s dest)/4
      if best.all (left < ·.2) then some (s,left) else best
    | _ => best).map (·.1)

/-- The best free station for a new batch: near the goal and near the inputs. -/
private def station? (a : Ask) (dest : Nat) (t : Task) : Option Nat :=
  ((List.range r.places.size).foldl (init := (none : Option (Nat × Nat))) fun best s =>
    let slot := a.slots.getD s .empty
    let (fits,shelf) := match r.places.getD s .bin with | .bench k => (k == t.kind,false) | .shelf k => (k == t.kind,true) | _ => (false,false)
    if !fits || flag a.busy s then best else
    let adopts := match slot with | .loose i => shelf && !flag a.taken s && t.inputs.any (·.1 == i) | _ => false
    if slot != .empty && !adopts then best else
    let parts := t.inputs.foldl (init := cost r floor s dest) fun sum (i,n) => match source? r c now floor a i s with
      | some o => sum + n*min noWay (cost r floor o s) | none => sum
    let total := parts + (if flag r.passes s then 3000 else 0) + (if adopts then 0 else 100)
    if total < noWay && best.all (total < ·.2) then some (s,total) else best).map (·.1)

/-- Find a way to bring one more `item` to `dest` for an order with the number `prio`. Items, stations and workers that already serve an earlier need are taken.
`role` is the step at `dest`, and `start` starts it there. -/
private def want (item dest prio role : Nat) (start : Option Nat) : (fuel : Nat) → Ask → Ask
  | 0,a => a
  | fuel+1,a => Id.run do
    let pass := if st.people.size < 2 then none else c.pass
    let offer (a : Ask) (o : Offer) : Ask := {a with offers := a.offers.push o}
    -- A worker is on the way with this item.
    if let some j := carrier? st a item dest then return {a with hands := a.hands.set! j true}
    -- A free worker holds it.
    if let some j := holder? r floor st a item dest then
      let cell := (st.people.getD j default).cell
      let ways := if r.far.any fun f => (f.getD dest #[]).getD cell noWay < noWay then 1 else noWay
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
      | none => return {a with shelf := a.shelf || r.way floor s dest ≥ noWay}
    -- A worker puts it on a shelf, or a belt carries it.
    let puts := (List.range st.people.size).find? fun j => !flag a.hands j && match (st.people.getD j default).job with
      | some (.move _ to g i _) => to == g && i == item && (r.places.getD g .bin matches .shelf _) && !(a.slots.getD g .empty matches .batch ..) | _ => false
    if let some j := puts then return {a with hands := a.hands.set! j true}
    if let some b := (List.range a.belts.size).find? fun b => (a.belts.getD b #[]).any (·.1 == item) then
      return {a with belts := a.belts.modify b fun l => l.eraseIdxIfInBounds ((l.findIdx? (·.1 == item)).getD 0)}
    let some made := r.maker.getD item none | return a
    let some t := r.tasks[made]? | return a
    if let some s := batch? r floor a made dest t then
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
    let some s := station? r c now floor a dest t | do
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

/-- Add the jobs that make room: scrub a ruined batch, put finished parts on a shelf, and clear a station whose kind is in `lack`. -/
private def room (a : Ask) : Ask := Id.run do
  let n := r.places.size
  let mut a := a
  let bin? (s : Nat) : Option Nat := (List.range n).find? fun b => r.places.getD b .bin == .bin && r.way floor s b < noWay
  let used (s : Nat) : Bool := st.people.any fun p => match p.job with
    | some (.work b) => b == s | some (.move f t g _ _) => f == s || t == s || g == s | some (.clear f ..) => f == s | _ => false
  for s in [0:n] do
    if let .batch t _ (.ruined _) := a.slots.getD s .empty then
      unless used s do a := {a with offers := a.offers.push {job := .work s,prio := 1,role := t}}
  -- A station is in the way. First put finished parts on a shelf, then throw away.
  for s in [0:n] do
    let .bench k := r.places.getD s .bin | continue
    unless a.lack.contains k do continue
    let .batch t _ (.ready ..) := a.slots.getD s .empty | continue
    let task := r.tasks.getD t default
    if task.vessel.isSome || used s then continue
    if a.offers.any fun o => match o.job with | .move f .. => f == s | _ => false then continue
    let near := (List.range n).foldl (init := (none : Option (Nat × Nat))) fun best q =>
      let d := r.way floor s q
      if (r.places.getD q .bin matches .shelf _) && !flag r.passes q && idleShelf r a q && d < noWay && best.all (d < ·.2) then some (q,d) else best
    if let some (q,_) := near then
      a := {a with offers := a.offers.push {job := .move s q q task.output false,prio := 2,role := r.tasks.size+1},busy := a.busy.set! q true,lack := a.lack.filter (· != k)}
  for s in [0:n] do
    let (kind,isShelf) := match r.places.getD s .bin with | .bench k => (some k,false) | .shelf k => (some k,true) | _ => (none,false)
    let some k := kind | continue
    unless a.lack.contains k || (a.shelf && isShelf) do continue
    let slot := a.slots.getD s .empty
    if slot == .empty || flag a.taken s || flag a.busy s || used s then continue
    if slot matches .batch _ _ (.work _) || slot matches .batch _ _ (.alone _) || slot matches .batch _ _ (.ruined _) then continue
    if let some b := bin? s then
      a := {a with offers := a.offers.push {job := .clear s b false,prio := 1,role := r.tasks.size+1},lack := a.lack.filter (· != k),shelf := a.shelf && !isShelf}
  return a

/-- The offers for all open orders. The first orders come first. -/
def ask : Ask := Id.run do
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
      | .loose i => if i == item then min m (cost r floor o s) else m | _ => m) noWay
    if best.all (d < ·.2) then some (s,d) else best).map (·.1) |>.getD 0
  -- The first order that expires comes first.
  let orders := st.orders.map fun (d,t) => (d,t + ((r.dishes[d]?).map (·.2.patience)).getD 0)
  for ((d,_),k) in (orders.qsort fun x y => x.2 < y.2).zipIdx do
    let before := a.offers.size
    let item := ((r.dishes[d]?).map (·.1)).getD 0
    a := want r c now floor st item (hatch item) k r.tasks.size none 12 a
    if c.look ≤ k then a := {a with offers := a.offers.extract 0 before}
  let (lack,shelf) := (a.lack,a.shelf)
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
  return room r floor st {a with lack,shelf}

end Engine
end Gamelib.Workshop
