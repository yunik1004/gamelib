import Gamelib.World.Rules.PeopleBase

/-! Work and use of places, regular payments, and things that one can buy for ever, such as a technology.

A `Task` is anything that takes time and changes goods and meters: a craft, a meal, a lesson, a visit to a healer, the building of a house, or the run of a machine. All goods of a task change hands
in one deal at its end, so a break costs only time. `dues` covers wages, rent, taxes, tribute, upkeep and interest. `unlocks` covers research, licenses and upgrades: they are goods,
so the price and the license are one deal, and the questions of `Ask.has` find them. `workers` is a computer player for tasks. -/

namespace Gamelib.World.Rules.People

/-- A task needs `seconds` of labor. The stat `skill` of the worker multiplies the speed, and the meter `practice:NAME`, if the worker has it, adds up to the same speed again.
* `place` is a stat of the place where the task happens, within `reach` meters. Without it the task needs no place. At most `seats` work at one place, if it is above zero.
* `takes` and `gives` are goods of the worker, `uses` and `yields` goods of the place. `pays` goes from the place to the worker and `price` from the worker to the place.
* `fills` changes meters of the worker at the end. Somebody who has less than a cost cannot begin.
* With the chance `1 - works` the task fails: it takes goods and time and gives nothing.
* `room` is the number of workers that a place feeds: more of them share its yield, so each one gets slower. Zero means no such limit.
* `daily` is the most successes of one worker in a day of `day` seconds, and zero means no limit. The fact `did:NAME` holds the day and the count.
* `after` are the seconds from the end of the labor to the result, for example for a harvest or a letter. The costs are due at once.
* A thing does a task with `self` without an order, again and again: a machine, a field or a spring. -/
structure Task where
  name : String
  seconds : Float
  who : Ask := Ask.any
  place : String := ""
  reach : Float := 1
  seats : Nat := 0
  takes : Bill := []
  gives : Bill := []
  uses : Bill := []
  yields : Bill := []
  pays : Bill := []
  price : Bill := []
  fills : List (String × Float) := []
  works : Float := 1
  skill : String := "skill"
  self : Bool := false
  room : Nat := 0
  daily : Nat := 0
  day : Float := 86400
  after : Float := 0
  does : World → Id → Option Id → List Change := fun _ _ _ => []

private def Task.today (k : Task) (w : World) : String := toString (w.time/max 1e-9 k.day).floor.toUInt64
/-- How often somebody has done the task today. -/
def Task.did (k : Task) (w : World) (t : Thing) : Nat := match (t.fact? s!"did:{k.name}").map (·.splitOn " ") with
  | some [d,n] => if d == k.today w then n.toNat?.getD 0 else 0
  | _ => 0

/-- The deal at the end of a task. -/
def Task.deal (k : Task) (i : Id) (place : Option Id) (good : Bool := true) : List Gift :=
  gifts (some i) none k.takes ++ gifts (some i) place k.price ++ (match place with | some j => gifts (some j) none k.uses | none => []) ++
  if !good then [] else gifts none (some i) k.gives ++ match place with | some j => gifts none (some j) k.yields ++ gifts (some j) (some i) k.pays | none => []

/-- Somebody can begin the task at this place now. -/
def Task.fits (k : Task) (w : World) (i : Id) (place : Option Id) : Bool := (w.thing? i).any fun t =>
  k.who w i && (k.daily == 0 || k.did w t < k.daily) && (k.place == "" || place.any fun j => 0 < w.stat j k.place && close w i j k.reach) && (deal? w.things (k.deal i place)).isSome &&
  k.fills.all fun (m,x) => 0 ≤ x || -x ≤ t.level m

/-- A task that runs. The position in the memory is the number of the worker. -/
structure Labor where
  task : Nat
  place : Option Id
  left : Float
  deriving Repr, Inhabited

/-- Orders: `do` begins the task `what` at `target`, and `stop` ends it. The fact `doing` names a task that somebody began by an order, so others can see it. Events: `done`, `failed` and `broken`
for a break. -/
def tasks (l : List Task) : Rule (Array (Option Labor)) := .keep "tasks" (fun _ => #[]) fun w s => Id.run do
  let all := l.toArray
  let mut s := if s.size < w.things.size then s ++ .replicate (w.things.size - s.size) none else s
  let mut out := #[]
  let mut dice := w.dice "tasks"
  let free (s : Array (Option Labor)) (k : Nat) (place : Option Id) : Bool :=
    let n := ((all[k]?).map (·.seats)).getD 0
    n == 0 || s.countP (fun x => x.any fun x => x.task == k && x.place == place) < n
  let begin_ (i : Id) (k : Nat) (x : Task) (place : Option Id)
      : Labor × Array Change := (⟨k,place,x.seconds⟩,if (w.thing? i).any (·.fact? "doing" == some x.name) then #[] else #[.learn i "doing" x.name])
  for o in w.orders do
    if o.verb == "stop" && ((s.getD o.who none)).isSome then
      s := s.set! o.who none
      out := out.push (.learn o.who "doing" "")
    if o.verb != "do" || (s.getD o.who none).isSome then continue
    let some k := all.findIdx? (·.name == o.what) | continue
    let some x := all[k]? | continue
    if x.fits w o.who o.target && free s k o.target then
      let (j,c) := begin_ o.who k x o.target
      s := s.set! o.who (some j)
      out := out ++ c
    else out := out.push (.event {kind := "unable",who := some o.who,whom := o.target,what := x.name})
  if all.any (·.self) then
    for h : i in [0:w.things.size] do
      if w.things[i].gone || (s.getD i none).isSome then continue
      for h : k in [0:all.size] do
        if all[k].self && (s.getD i none).isNone && all[k].fits w i none then
          s := s.set! i (some (begin_ i k all[k] none).1)
  for i in [0:s.size] do
    let some j := s.getD i none | continue
    let some x := all[j.task]? | continue
    let some t := w.thing? i | s := s.set! i none; continue
    if x.place != "" && !j.place.any (close w i · (x.reach + 0.5)) || j.place.any fun p => (w.thing? p).isNone then
      s := s.set! i none
      out := out ++ #[.learn i "doing" "",.event {kind := "broken",who := some i,whom := j.place,what := x.name}]
      continue
    let skilled := match t.meter? s!"practice:{x.name}" with | some m => 1 + m.value/max 1e-9 m.most | none => 1
    let used := if x.room == 0 then 0 else s.countP fun y => y.any fun y => y.task == j.task && y.place == j.place
    let left := j.left - w.tick*w.pace i*(if x.room < used then x.room.real/used.real else 1)*(if 0 < w.stat i "act" 1 then 1 else 0)*w.stat i x.skill 1*skilled
    if 0 < left then
      s := s.set! i (some {j with left})
      continue
    s := s.set! i none
    let (good,d) := odds dice x.works
    dice := d
    if !x.self then out := out.push (.learn i "doing" "")
    let deal := x.deal i j.place good
    if (deal? w.things deal).isNone then
      out := out.push (.event {kind := "failed",who := some i,whom := j.place,what := x.name})
      continue
    let costs : Array Change := (x.fills.filter (·.2 < 0)).toArray.map (fun (m,v) => .fill i m v) ++ #[.fill i s!"practice:{x.name}" x.seconds] ++
      if good && 0 < x.daily then #[.learn i s!"did:{x.name}" s!"{x.today w} {x.did w t + 1}"] else #[]
    let results : Array Change := (if good then (x.fills.filter (0 < ·.2)).toArray.map (fun (m,v) => .fill i m v) ++ (x.does w i j.place).toArray else #[]).push
      (.event {kind := if good then "done" else "failed",who := some i,whom := j.place,at_ := t.at_,what := x.name})
    out := out.push (if x.after ≤ 0 then .pay deal (costs ++ results) else
      let price := x.deal i j.place false
      .pay price (costs ++ (#[Change.deal (deal.drop price.length)] ++ results).map (Change.later x.after ·)))
  return (out,s)

/-! ## Payments -/

/-- Who pays or gets: the thing itself, the one who stands for its side, the thing of a tie (for example `boss`), or nobody. Nobody makes new goods and takes goods out of the world. -/
inductive Party where | self | state | to (axis : String) | nobody deriving Repr, BEq, Inhabited

/-- A payment after each `every` seconds for each thing of `who`. `bill` is fixed, and `per` multiplies it by the count of a good, for example for people who eat.
`part` lists a good, a free amount and the share of the rest that the payer gives. If the payer has too little, nothing moves, an event `unpaid` comes, and `fails` follows. -/
structure Due where
  name : String
  every : Float
  who : Ask
  payer : Party := .self
  payee : Party := .nobody
  bill : Bill := []
  per : Option String := none
  part : List (String × Nat × Float) := []
  fails : World → Id → List Change := fun _ _ => []

def dues (l : List Due) : Rule Unit := .of "dues" fun w => Id.run do
  let now := l.filter fun d => due w d.every
  if now.isEmpty then return #[]
  let mut out := #[]
  -- What is left after the payments before, so nobody spends a coin twice.
  let mut purse := w.things
  for d in now do
    for h : i in [0:w.things.size] do
      let t := w.things[i]
      if t.gone || !d.who w i then continue
      let side (p : Party) : Option (Option Id) := match p with
        | .self => some (some i) | .nobody => some none | .state => ((w.head? t.side).filter (· != i)).map some | .to axis => (tied? t axis).map some
      let (some a,some b) := (side d.payer,side d.payee) | continue
      let parts : Bill := d.part.map fun (g,free,x) => (g,match a.bind (purse[·]?) with | some p => ((p.count g - free).real*x).floor.toUInt64.toNat | none => 0)
      let deal := gifts a b d.bill (match d.per with | some g => t.count g | none => 1) ++ gifts a b parts
      if deal.isEmpty then continue
      match deal? purse deal with
      | some p => purse := p; out := out.push (.deal deal)
      | none => out := out.push (.event {kind := "unpaid",who := some i,whom := a,at_ := t.at_,what := d.name}) ++ (d.fails w i).toArray
  return out

/-! ## Things for ever -/

/-- A license, a technology, an office or an upgrade. The order `acquire` with the name in `what` buys it, for `target` if somebody decides for that group. The buyer then holds the good `name`.
With `only` above zero, the world has room for no more of them, as for a wonder. A town buys a building in this way too, and the leader of its state can give the order.
`price` gets the number that the buyer already has. `needs` asks about the buyer. The goods come after `seconds`. -/
structure Unlock where
  name : String
  price : World → Id → Nat → Bill := fun _ _ _ => []
  needs : Ask := Ask.any
  most : Nat := 1
  only : Nat := 0
  grants : Bill := []
  seconds : Float := 0
  does : World → Id → List Change := fun _ _ => []

/-- A price that grows by a share with each unit that the buyer has. -/
def Unlock.rising (good : String) (base : Nat) (share : Float) : World → Id → Nat → Bill := fun _ _ n => [(good,(base.real*(1+share).pow n.real).floor.toUInt64.toNat)]
/-- The price of a technology: `size` more for each member of the group behind the first, and `taught` less for each thing without a body that knows the good and has no war, but at least two
fifths. -/
def Unlock.learned (good name : String) (base : Nat) (size taught : Float) : World → Id → Nat → Bill := fun w i _ =>
  let known := w.heads.foldl (fun n j => if j != i && (w.thing? j).any (0 < ·.count name) && !w.hostile i j then n+1 else n) 0
  [(good,(base.real*max 0.4 (1 + size*((members w i).size - 1).real - taught*(known : Nat).real)).floor.toUInt64.toNat)]
/-- The buyer can have one more now, whatever it costs. -/
def Unlock.open_ (u : Unlock) (w : World) (i : Id) : Bool := u.needs w i && (w.thing? i).any (·.count u.name < u.most) &&
  (u.only == 0 || w.things.foldl (fun n t => if t.gone then n else n + t.count u.name) 0 < u.only)

def unlocks (l : List Unlock) : Rule Unit := .of "unlocks" fun w => Id.run do
  let mut out := #[]
  let mut purse := w.things
  let mut sold : List String := []
  for o in w.orders do
    if o.verb != "acquire" then continue
    let i := o.target.getD o.who
    let some u := l.find? (·.name == o.what) | continue
    let some t := w.thing? i | continue
    let pay := gifts (some i) none (u.price w i (t.count u.name))
    let get := gifts none (some i) ((u.name,1) :: u.grants)
    if !decides w o.who i || !u.open_ w i || 0 < u.only && sold.contains u.name then
      out := out.push (.event {kind := "unable",who := some o.who,whom := some i,what := u.name})
      continue
    match deal? purse (pay ++ get) with
    | none => out := out.push (.event {kind := "unable",who := some o.who,whom := some i,what := u.name})
    | some p =>
      purse := p
      sold := u.name :: sold
      let more := #[.event {kind := "acquired",who := some i,what := u.name}] ++ (u.does w i).toArray
      out := out.push (if 0 < u.seconds then .pay pay (more.push (.later u.seconds (.deal get))) else .pay (pay ++ get) more)
  return out

/-- A computer buyer: a thing with the stat `buyer` gives the order `acquire` each `every` seconds for the license with the best worth for its price. It keeps the part `saves` of each good. It
knows only its own goods and the list. -/
def buyers (l : List Unlock) (worth : World → Id → String → Float := fun _ _ _ => 1) (every : Float := 10) (saves : Float := 0.2) : Rule Unit :=
    .of "buyers" fun w => if !due w every then #[] else
  w.things.zipIdx.filterMap fun (t,i) => if t.gone || t.base "buyer" ≤ 0 then none else
    let best := l.foldl (init := (none : Option (Float × String))) fun b u =>
      let price := u.price w i (t.count u.name)
      let v := worth w i u.name/max 1 (price.foldl (fun s (_,n) => s + n.real) 0)
      if 0 < v && u.open_ w i && price.all (fun (g,n) => n.real ≤ (1 - saves)*(t.count g).real) && b.all (·.1 < v) then some (v,u.name) else b
    best.map fun (_,n) => .order {who := i,verb := "acquire",what := n}

/-! ## A computer worker -/

/-- How much a worker wants a task: a need below the part `seek` of its meter comes first, an empty one at most. Then the worth of the goods for each second counts. -/
def Task.want (k : Task) (t : Thing) (worth : String → Float) (seek : Float) : Float :=
  let need := k.fills.foldl (init := 0) fun s (m,x) => match t.meter? m with
    | some v => let part := (v.value - v.least)/max 1e-9 (v.most - v.least); if 0 < x && part < seek then max s (1000*(1 - part/seek) + 1) else s
    | none => s
  let value (b : Bill) := b.foldl (fun s (g,n) => s + worth g*n.real) 0
  need + (value k.gives + value k.pays - value k.takes - value k.price)/max 1 k.seconds

/-- A thing with the stat `worker` looks for the best task each `every` seconds while it does nothing. It knows all places and prices, and it misjudges a task by up to the part `blur`.
Between equal tasks it takes the nearer place: each meter costs `far`. -/
def workers (l : List Task) (worth : String → Float := fun _ => 1) (every : Float := 1) (seek : Float := 0.5) (blur : Float := 0.1) (far : Float := 0.001) :
    Rule (Array (Option (Nat × Option Id))) :=
  .keep "workers" (fun _ => #[]) fun w s => Id.run do
  let mut out := #[]
  let mut s := if s.size < w.things.size then s ++ .replicate (w.things.size - s.size) none else s
  let mut dice := w.dice "workers"
  let look := due w every
  let all := l.toArray
  let places := all.map fun k => if k.place == "" then #[none] else w.things.zipIdx.filterMap fun (t,j) => if !t.gone && 0 < t.base k.place then some (some j) else none
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.base "worker" ≤ 0 || (t.fact? "doing").any (· != "") then continue
    if look then
      let mut best : Option (Float × Nat × Option Id) := none
      for h : k in [0:all.size] do
        let x := all[k]
        if x.self || !x.who w i then continue
        let (r,d) := luck dice
        dice := d
        let v := x.want t worth seek*(1 + blur*(2*r-1))
        if v ≤ 0 then continue
        for j in places.getD k #[] do
          let way := match j.bind w.thing? with | some u => if u.parts.isEmpty || t.parts.isEmpty then 0 else (u.at_ - t.at_).length | none => 0
          if best.all (·.1 < v - far*way) && x.fits {w with things := match j with | some j => w.things.modify j ({· with parts := #[]}) | none => w.things} i j then best := some (v - far*way,k,j)
      s := s.set! i (best.map (·.2))
    let some (k,j) := s.getD i none | continue
    let some x := all[k]? | continue
    match j.bind fun j => (w.thing? j).bind fun u => if close w i j (x.reach*0.8) then none else approach w i u.at_ 0 (some j) with
    | some o => out := out.push (.order o)
    | none =>
      out := out.push (.order {who := i,verb := "do",what := x.name,target := j})
      s := s.set! i none
  return (out,s)

end Gamelib.World.Rules.People
