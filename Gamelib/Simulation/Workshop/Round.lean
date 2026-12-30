import Gamelib.Simulation.Workshop.Jobs
import Gamelib.Verification.Balance.Lab

/-! Play a round of a workshop with workers who follow simple rules. The result is a score that this team reaches, so it is a lower limit for the best
team. It does not predict real players: these workers see the whole floor, never talk and never plan further than the open orders. -/

namespace Gamelib.Workshop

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

namespace Engine

/-! ## State of play -/

/-- A round while it runs. -/
private structure Game where
  st : State
  out : Round
  dice : Lab.Dice
  floor : Nat
  /-- The number of the present span of the layout. -/
  span : Nat := 0
  /-- Orders that the round has taken from its draws, and the tick of the next one. -/
  drawn : Nat := 0
  next : Nat
  /-- Items that come back to their stacks: the tick and the station. -/
  returns : Array (Nat × Nat) := #[]
  /-- Something has changed since the last choice of jobs. -/
  dirty : Bool := true
  deriving Inhabited

namespace Game
@[inline] private def slot (g : Game) (s : Nat) : Slot := g.st.slots.getD s .empty
@[inline] private def person (g : Game) (j : Nat) : Person := g.st.people.getD j default
@[inline] private def fill (g : Game) (s : Nat) (x : Slot) : Game := {g with st := {g.st with slots := g.st.slots.set! s x}}
@[inline] private def save (g : Game) (j : Nat) (p : Person) : Game := {g with st := {g.st with people := g.st.people.set! j p}}
@[inline] private def note (g : Game) (j : Nat) (f : Tally → Tally) : Game := {g with out := {g.out with workers := g.out.workers.modify j f}}
/-- Send items back to their stacks. -/
@[inline] private def giveBack (g : Game) (tick : Nat) (stacks : List Nat) : Game := {g with returns := stacks.foldl (fun l s => l.push (tick,s)) g.returns}
/-- A pause from zero to `most` ticks. A limit of zero draws nothing. -/
@[inline] private def rest (g : Game) (most : Nat) : Nat × Game := if most = 0 then (0,g) else let (n,d) := g.dice.roll (most+1); (n,{g with dice := d})
@[inline] private def idle (g : Game) (j : Nat) : Game := g.note j fun t => {t with idle := t.idle+1}
/-- Count a tick with or without a load. -/
@[inline] private def step (g : Game) (j : Nat) (p : Person) : Game := g.note j fun t => if p.held.isSome || p.waste then {t with haul := t.haul+1} else {t with walk := t.walk+1}
end Game

/-- Put an item into a station. The answer is the new content and the load of the worker, or `none` if the station does not accept it. -/
private def put (r : Engine) (slot : Slot) (s item : Nat) : Option (Slot × Option Nat) := do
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
private def detour? (r : Engine) (floor cell : Nat) (goal : Array Nat) (blocked : Nat → Bool) (within : Nat) : Option Nat := Id.run do
  let f := r.shop.layout.floors.getD floor default
  let mut far := (Array.replicate f.links.size noWay).setIfInBounds cell 0
  let mut first := Array.replicate f.links.size cell
  let mut queue := #[cell]
  let mut i := 0
  while h : i < queue.size do
    let k := queue[i]
    let d := far.getD k noWay
    for (q,diagonal) in f.links.getD k #[] do
      let e := d + r.shop.stride diagonal
      if !blocked q && e ≤ within && e < far.getD q 0 then
        far := far.set! q e
        first := first.set! q (if k = cell then q else first.getD k cell)
        queue := queue.push q
    i := i+1
  let best := goal.foldl (init := (noWay,cell)) fun best g => let d := far.getD g noWay; if d < best.1 then (d,g) else best
  return if best.1 < noWay && best.2 != cell then some (first.getD best.2 cell) else none

/-! ## The steps of a tick -/

-- Borrowed for the speed of many threads, as in `Jobs`.
variable (r : @& Engine) (c : @& Staff) (now : Nat)

/-- The next floor begins. A worker on a moving part goes with it. A worker without a floor falls and loses the item. -/
private def shift (g : Game) : Game := Id.run do
  let w := r.shop
  let some (at_,floor,move) := w.layout.spans[g.span+1]? | return g
  if now < at_ then return g
  let mut g := {g with span := g.span+1,floor,dirty := true}
  if move.isEmpty then return g
  for j in [0:c.workers] do
    let p := g.person j
    if p.gone then continue
    match move.getD p.cell none with
    | some q => g := g.save j {p with cell := q}
    | none =>
      if let some i := p.held then g := g.giveBack (now + w.fall) (r.inside.getD i [])
      g := {g with out := {g.out with falls := g.out.falls+1}}
      -- A fallen worker stands on no cell.
      g := g.save j {p with held := none,waste := false,job := none,acts := false,gone := true,wait := w.fall,cell := ((w.layout.floors[0]?).map (·.links.size)).getD 0}
  return g

/-- Orders expire, new orders come, and items return to their stacks. -/
private def orders (draws : Array Nat) (g : Game) : Game := Id.run do
  let stream := r.shop.stream
  let mut g := g
  for (d,t) in g.st.orders do
    if t + ((r.dishes[d]?).map (·.2.patience)).getD 0 ≤ now then
      g := {g with out := {g.out with missed := g.out.missed.modify d (· + 1),score := g.out.score - stream.fine}
                   st := {g.st with orders := g.st.orders.filter (· != (d,t))},dirty := true}
  for _ in [0:stream.most] do
    if g.st.orders.size < stream.most && (g.next ≤ now || g.st.orders.size < stream.least) then
      if let some d := draws[g.drawn]? then
        g := {g with st := {g.st with orders := g.st.orders.push (d,now)},drawn := g.drawn+1,next := now + stream.every,dirty := true}
  if g.returns.any (·.1 ≤ now) then
    for (t,s) in g.returns do
      if t ≤ now then g := {g with st := {g.st with slots := g.st.slots.modify s fun | .stack k => .stack (k+1) | x => x}}
    g := {g with returns := g.returns.filter (now < ·.1),dirty := true}
  return g

/-- One tick of a station without a hand: a batch cooks or spoils, and a belt gives its first item away. -/
private def station (g : Game) (s : Nat) : Game := Id.run do
  let mut g := g
  let count (f : Round → Round) (g : Game) : Game := {g with out := f g.out}
  match g.slot s with
  | .empty | .stack _ => pure ()
  | .loose _ => g := count (fun out => {out with full := out.full.modify s (· + 1)}) g
  | .batch t have_ phase =>
    g := count (fun out => {out with full := out.full.modify s (· + 1)}) g
    let some task := r.tasks[t]? | return g
    match phase with
    | .alone left =>
      if left ≤ 1 then
        g := count (fun out => {out with made := out.made.modify t (· + 1),run := out.run.modify s (· + left)}) g
        let (late,g') := g.rest c.late
        g := {g'.fill s (if task.vessel.isNone && (r.places.getD s .bin matches .shelf _) then .loose task.output else .batch t have_ (.ready now (now+late))) with dirty := true}
      else
        g := count (fun out => {out with run := out.run.modify s (· + 1)}) (g.fill s (.batch t have_ (.alone (left-1))))
    | .ready since notice =>
      if notice == now then g := {g with dirty := true}
      if task.spoils.any (since + · ≤ now) then
        g := (g.giveBack (now+1) (r.content t (task.inputs.map (·.2)))).fill s (.batch t have_ (.ruined task.scrub))
        g := {g with out := {g.out with ruined := g.out.ruined.modify t (· + 1)},dirty := true}
    | _ => pure ()
  if let .belt to _ := r.places.getD s .bin then
    if let some (i,t) := (g.st.belts.getD s #[])[0]? then
      -- A batch at the end can need the item.
      if t ≤ now then
        if let some (x,none) := put r (g.slot to) to i then
          g := {g.fill to x with dirty := true}
          g := {g with st := {g.st with belts := g.st.belts.modify s (·.eraseIdxIfInBounds 0)}}
  return g

/-- The steps of each worker, and the way to the hatch as the last one. `none` stands for all of them. -/
private abbrev Roles := Array (Option (Array Bool))
/-- Whether a worker takes jobs of a step. Everybody makes room. -/
private def may (roles : Roles) (j role : Nat) : Bool := ((roles[j]?).join).all fun l => r.tasks.size < role || flag l role

/-- Give jobs to all free workers. The best pair of a worker and an offer comes first. One place in the row of the orders counts as much as 80 ticks of a way. -/
private def choose (roles : Roles) (trace : Bool) (g : Game) : Game := Id.run do
  let floor := g.floor
  let mut a := ask r c now floor g.st
  let mut g := {g with dirty := false,st := {g.st with slots := a.slots}}
  let mut offers := a.offers
  let mut open_ := (List.range c.workers).filter fun j => let p := g.person j; p.job.isNone && !p.gone && p.wait = 0
  -- Weak workers sometimes run after a partner.
  if 0 < c.double then
    for j in open_ do
      let p := g.person j
      if p.held.isNone then
        let (yes,d) := g.dice.chance c.double
        g := {g with dice := d}
        if yes then
          if let some s := (List.range c.workers).findSome? fun k => if k = j then none else match (g.person k).job with
              | some (.move f t _ _ got) => some (if got then t else f) | some (.work s) => some s | _ => none then
            if r.walk floor s p.cell < noWay then
              g := g.save j {p with job := some (.follow s)}
              open_ := open_.filter (· != j)
  for _ in [0:c.workers] do
    let mut best : Option (Nat × Nat × Nat) := none
    for j in open_ do
      let p := g.person j
      for k in [0:offers.size] do
        let some o := offers[k]? | continue
        let ok := match o.only with | some i => i == j | none => p.held.isNone && !p.waste
        if !ok || !may r roles j o.role then continue
        let d := match o.job with
          | .move f t _ _ got => if got then r.walk floor t p.cell else (r.pick floor p.cell f t).2
          | .work s | .follow s | .clear s .. => r.walk floor s p.cell
        if d < noWay && best.all (80*o.prio + d < ·.2.2) then best := some (j,k,80*o.prio+d)
    let some (j,k,_) := best | break
    let p := g.person j
    let (odd,d) := if c.stray = 0 then (false,g.dice) else g.dice.chance c.stray
    g := {g with dice := d}
    let mut k := k
    if odd && p.held.isNone then
      let (i,d) := g.dice.roll offers.size
      g := {g with dice := d}
      if let some o := offers[i]? then
        if o.only.isNone && may r roles j o.role && r.walk floor o.job.first p.cell < noWay then k := i
    let some o := offers[k]? | break
    let spot := match o.job with | .move f t _ _ false => some (r.pick floor p.cell f t).1 | _ => none
    g := g.save j {p with job := some o.job,spot}
    if trace then g := {g with out := {g.out with log := g.out.log.push (now,j,o.job.describe r.shop)}}
    if let (some t,.move _ _ to _ _) := (o.start,o.job) then
      if g.slot to == .empty then g := g.fill to (.batch t (((r.tasks[t]?).map (·.inputs)).getD #[] |>.map fun _ => 0) .fill)
    offers := offers.eraseIdxIfInBounds k
    open_ := open_.filter (· != j)
  -- Put an item away that nobody needs now.
  for j in open_ do
    let p := g.person j
    let some i := p.held | continue
    a := {a with slots := g.st.slots}
    for q in g.st.people do if let some (.move _ t _ _ _) := q.job then a := {a with busy := a.busy.set! t true}
    let near := (List.range r.places.size).foldl (init := (none : Option (Nat × Nat))) fun best s =>
      let own := match r.places.getD s .bin,g.slot s with | .stack x _,.stack _ => x == i | _,_ => false
      let ok := own || ((r.places.getD s .bin matches .shelf _) && idleShelf r a s)
      let d := r.walk floor s p.cell
      -- Shelves between two parts of the floor stay free for the way across.
      let e := d + (if flag r.passes s && may r roles j r.tasks.size then 500 else 0)
      if ok && d < noWay && best.all (e < ·.2) then some (s,e) else best
    if let some (s,_) := near then
      g := g.save j {p with job := some (.move s s s i true)}
      a := {a with busy := a.busy.set! s true}
  return g

/-- The oldest order for an item gets it. Without such an order the answer is `none`. -/
private def serve? (g : Game) (item : Nat) : Option Game := do
  let first := (g.st.orders.zipIdx.filter fun ((d,_),_) => (r.dishes[d]?).any (·.1 == item)).foldl (init := (none : Option (Nat × Nat × Nat)))
    fun best ((d,t),i) => if best.all (t < ·.2.1) then some (d,t,i) else best
  let (d,t,i) ← first
  let dish := ((r.dishes[d]?).map (·.2)).getD default
  let tip := dish.tip*(dish.patience - (now-t))/(max 1 dish.patience)
  let g : Game := {g with st := {g.st with orders := g.st.orders.eraseIdxIfInBounds i}
                          out := {g.out with score := g.out.score + dish.price + tip,tips := g.out.tips+tip,served := g.out.served.modify d (· + 1),waits := g.out.waits.push (d,now-t)}}
  return match dish.returns.bind fun b => r.places.findIdx? fun | .stack k _ => r.shop.items[k]? == some b | _ => false with
    | some s => g.giveBack (now+r.shop.back) [s]
    | none => g

/-- The hand of worker `j` reaches the station: take or put an item, or throw it away. The worker then rests, but not after a station that takes nothing. -/
private def hand (g : Game) (j : Nat) (p : Person) : Game := Id.run do
  let (rest,g) := g.rest c.pause
  let g := {g.step j p with dirty := true}
  let p := {p with acts := false}
  match p.job with
  | some (.move from_ to goal item false) =>
    let left : Option Slot := match r.places.getD from_ .bin,g.slot from_ with
      | .crate i,s => if i == item then some s else none
      | .stack i _,.stack k => if i == item && 0 < k then some (.stack (k-1)) else none
      | _,.loose i => if i == item then some .empty else none
      | _,.batch t _ (.ready ..) => if (r.tasks[t]?).any fun t => t.output == item && t.vessel.isNone then some .empty else none
      | _,_ => none
    return match left with
      | some s => (g.fill from_ s).save j {p with held := some item,spot := none,job := some (.move from_ to goal item true)}
      | none => g.save j {p with job := none}
  | some (.move _ to _ item true) =>
    let done : Option (Game × Option Nat) := match r.places.getD to .bin with
      | .hatch => (serve? r now g item).map (·,none)
      | .bin => some (g.giveBack (now+1) (r.inside.getD item []),none)
      | .belt _ ticks => some ({g with st := {g.st with belts := g.st.belts.modify to (·.push (item,now+ticks))}},none)
      | _ => (put r (g.slot to) to item).map fun (s,load) => (g.fill to s,load)
    return match done with
      | some (g,held) => g.save j {p with held,job := none,wait := rest}
      | none => g.save j {p with job := none,wait := 0}
  | some (.clear from_ bin false) =>
    let back := match g.slot from_ with
      | .loose i => some (r.inside.getD i [])
      | .batch t _ (.ready ..) => some (r.content t ((r.tasks.getD t default).inputs.map (·.2)))
      | .batch t have_ .fill => some (r.content t have_)
      | _ => none
    return match back with
      | some l => ((g.giveBack (now+1) l).fill from_ .empty).save j {p with waste := true,job := some (.clear from_ bin true)}
      | none => g.save j {p with job := none}
  | some (.clear _ _ true) => return g.save j {p with waste := false,job := none,wait := rest}
  | _ => return g.save j {p with job := none}

/-- Worker `j` stands at the station of the job: one tick of work, or the start of a grab. -/
private def arrive (g : Game) (j : Nat) (p : Person) (job : Job) : Game := Id.run do
  let work (g : Game) : Game := g.note j fun t => {t with work := t.work+1}
  match job with
  | .work s =>
    match g.slot s with
    | .batch t have_ (.work left) =>
      let g := work {g with out := {g.out with run := g.out.run.modify s (· + 1)}}
      if left ≤ 1 then
        let (rest,g) := g.rest c.pause
        return {(g.fill s (.batch t have_ (.alone (r.tasks.getD t default).alone))).save j {p with job := none,wait := rest} with dirty := true}
      return (g.fill s (.batch t have_ (.work (left-1)))).save j p
    | .batch t have_ (.ruined left) =>
      if left ≤ 1 then return {((work g).fill s .empty).save j {p with job := none} with dirty := true}
      return ((work g).fill s (.batch t have_ (.ruined (left-1)))).save j p
    | _ => return {(g.idle j).save j {p with job := none} with dirty := true}
  | .follow _ => return {(g.idle j).save j {p with job := none,wait := 10} with dirty := true}
  | .move _ to _ item got =>
    -- Wait with a plate until the food is ready, and with a dish until the shelf is free.
    let early := got && match r.places.getD to .bin with
      | .hatch | .bin | .belt .. => false
      | _ => (put r (g.slot to) to item).isNone && match g.slot to with
        | .batch _ _ (.alone _) => true | _ => false
    return if early then (g.idle j).save j p else (g.step j p).save j {p with acts := true,wait := r.shop.grab-1}
  | .clear .. => return (g.step j p).save j {p with acts := true,wait := r.shop.grab-1}

/-- The ticks from a cell to the chosen cell `spot` of a goal, or to its nearest cell. -/
private def wayTo (floor goal : Nat) (spot : Option Nat) (cell : Nat) : Nat := match spot with
  | some q => ((r.pairs.getD floor #[]).getD q #[]).getD cell noWay
  | none => r.walk floor goal cell

/-- Worker `j` walks one cell. A partner in the way costs time, and after a while the two change places.
A partner who waits for a third worker stands in the same queue, so the worker waits four times as long for that partner.
Nobody changes places with a partner who is walking. -/
private def walkOn (g : Game) (j : Nat) (p : Person) (goal : Nat) (spot : Option Nat) : Game := Id.run do
  let w := r.shop
  let blocked (q : Nat) : Bool := (List.range c.workers).any fun k => k != j && (g.person k).cell == q
  let floor := g.floor
  let links := (w.layout.floors.getD floor default).links.getD p.cell #[]
  let aim := links.foldl (init := (none : Option (Nat × Nat × Nat))) fun best (q,diagonal) =>
    let e := wayTo r floor goal spot q + w.stride diagonal
    -- Of two ways with the same length the free one comes first.
    let e := 2*e + if blocked q then 1 else 0
    if best.all (e < ·.2.1) then some (q,e,w.stride diagonal) else best
  let some (q,_,step) := aim | return (g.idle j).save j p
  let to := if !blocked q then some (q,step) else if p.behind % 5 != 0 then none else
    let ends := match spot with | some q => #[q] | none => (w.layout.floors.getD floor default).touch.getD goal #[]
    (detour? r floor p.cell ends blocked (wayTo r floor goal spot p.cell + 6*w.pace)).map fun q => (q,((links.find? (·.1 == q)).map fun l => w.stride l.2).getD w.pace)
  let go (q step : Nat) : Person := {p with cell := q,wait := step-1,walks := true,behind := 0}
  if let some (q,step) := to then return (g.step j p).save j (go q step)
  let g := g.note j fun t => {t with stuck := t.stuck+1}
  let g := {g with out := {g.out with jams := g.out.jams.modify q (· + 1)}}
  let p := {p with behind := p.behind+1,front := q}
  let some k := (List.range c.workers).find? fun k => k != j && (g.person k).cell == q | return g.save j p
  let o := g.person k
  let queue := o.job.isSome && 0 < o.behind && o.front != p.cell
  if o.walks || p.behind < (if queue then 4*w.squeeze else w.squeeze) then return g.save j p
  return (g.save k {o with cell := p.cell,wait := o.wait+step,behind := 0}).save j (go q step)

/-- One tick of worker `j`. -/
private def worker (g : Game) (j : Nat) : Game := Id.run do
  let p := g.person j
  if 1 < p.wait || (p.wait = 1 && !p.acts && !p.gone) then
    let g := if !p.gone && (p.walks || p.acts) then g.step j p else g.idle j
    return g.save j {p with wait := p.wait-1}
  if p.gone then return {(g.idle j).save j {p with gone := false,wait := 0,cell := p.home} with dirty := true}
  let p := {p with wait := 0,walks := false}
  if p.acts then return hand r c now g j p
  let some job := p.job | return (g.idle j).save j p
  let goal := match job with | .move f t _ _ got => if got then t else f | .work s | .follow s => s | .clear f b got => if got then b else f
  let floor := g.floor
  -- After a change of the floor the chosen cell can lie outside the reach.
  let spot := match job with | .move _ _ _ _ false => p.spot.filter fun q => ((r.shop.layout.floors.getD floor default).touch.getD goal #[]).contains q && wayTo r floor goal (some q) p.cell < noWay | _ => none
  let d := wayTo r floor goal spot p.cell
  if d = 0 then return arrive r c g j p job
  if noWay ≤ d then
    -- The floor has changed, and the way is closed.
    return {(g.idle j).save j {p with job := match job with | .clear _ _ true => p.job | _ => none} with dirty := true}
  return walkOn r c g j p goal spot

/-- Play one round. The same crew and seed give the same round. The orders depend only on the seed and on the pace of the meals. -/
def play (r : Engine) (c : Staff) (seed : Nat := 0) (trace : Bool := false) : Round := Id.run do
  let w := r.shop
  let n := r.places.size
  let zeros := Array.replicate n 0
  let homes := w.starts.toArray
  let some (_,floor,_) := w.layout.spans[0]? | return {}
  if homes.isEmpty then return {}
  let roles : Roles := (Array.range c.workers).map fun j => match c.roles[j]? with
    | some (x :: l) => some ((w.steps.map fun s => (x :: l).contains s.name).toArray.push ((x :: l).contains "serve"))
    | _ => none
  let draws := w.draws (w.time/w.stream.every + 200) seed
  let mut g : Game := {
    floor,next := w.stream.every,dice := .ofSeed (104729*seed+7)
    out := {served := r.dishes.map fun _ => 0,missed := r.dishes.map fun _ => 0,made := r.tasks.map fun _ => 0,ruined := r.tasks.map fun _ => 0
            workers := Array.replicate c.workers {},full := zeros,run := zeros,jams := Array.replicate (((w.layout.floors[0]?).map (·.links.size)).getD 0) 0}
    st := {slots := r.places.map fun | .stack _ k => .stack k | _ => .empty
           belts := Array.replicate n #[]
           people := (Array.range c.workers).map fun j => let h := homes.getD (j % homes.size) 0; {cell := h,home := h}}}
  for now in [0:w.time] do
    g := orders r now draws (shift r c now g)
    for s in [0:n] do g := station r c now g s
    if (g.dirty || now % 20 = 0) && g.st.people.any fun p => p.job.isNone && !p.gone && p.wait = 0 then g := choose r c now roles trace g
    for j in [0:c.workers] do g := worker r c now g j
  return g.out

/-- Play the seeds from `first` on in parallel. -/
def rounds (r : Engine) (c : Staff) (runs : Nat) (first : Nat := 0) : List Round :=
  Lab.sweep runs fun k => r.play c (first+k)

end Engine
end Gamelib.Workshop
