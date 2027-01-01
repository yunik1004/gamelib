import Gamelib.Simulation.Contraption.Check
import Gamelib.Verification.Balance.Lab

/-! Computer builders and questions about the missions of a game. A builder starts from a draft, changes it, starts the machine and keeps what comes nearer to the goal, as a person does. -/

namespace Gamelib.Contraption
open Lab (Dice)

/-- Something that a builder can change: the parts, and the numbers of the plan, such as the time of a command. -/
structure Draft where
  parts : List Placed
  numbers : List Float := []
  deriving Repr, BEq, Inhabited

/-- A mission with a shop, with the meaning of the numbers and with the draft that the player finds. -/
structure Bench where
  shop : Shop
  mission : Mission
  plan : List Float → Plan := fun _ => {}
  /-- The least and the greatest value of each number. -/
  ranges : List (Float × Float) := []
  first : Draft
  watch : Watch := {}
  deriving Inhabited

namespace Bench
variable (b : Bench)

/-- The faults of a draft in this mission. -/
def faults (d : Draft) : List Fault := b.mission.faults b.shop d.parts
/-- The cost of a draft. -/
def cost (d : Draft) : Nat := b.shop.costOf d.parts
/-- Start a draft. A draft with faults does not start. -/
def run (d : Draft) (o : Watch := b.watch) : Report := if (b.faults d).isEmpty then b.mission.run b.shop {parts := d.parts,plan := b.plan d.numbers} o else default
/-- Whether a draft wins. -/
def wins (d : Draft) : Bool := (b.run d).won

end Bench

/-! ## Builders -/

/-- How a person builds. The numbers are guesses until you watch real players. -/
structure Builder where
  name : String
  /-- The greatest number of starts. -/
  starts : Nat
  /-- The share in percent of changes that answer the last failure: a stronger part where a joint broke, or a tank for an empty engine. The other changes are chances. -/
  reads : Nat := 0
  /-- The chance in percent to keep a change that made the machine worse. -/
  keeps : Nat := 0
  /-- The most changes before one start. -/
  bold : Nat := 2
  /-- The share in percent of the other changes that turn a number of the plan and not a part. -/
  tunes : Nat := 40
  /-- Go back to the first draft, or to the last one of `helps`, after this number of starts without progress. Zero means never. -/
  resets : Nat := 0
  deriving Repr, Inhabited

/-- The way of one builder through one mission. `starts` counts the starts until the first success or until the builder stops. -/
structure Search where
  won : Bool
  starts : Nat
  draft : Draft
  /-- The best measure after each start. -/
  course : List Float := []
  deriving Repr, Inhabited

namespace Bench
variable (b : Bench)

private def pick {A : Type} [Inhabited A] (l : List A) (d : Dice) : A × Dice := let (n,d) := d.roll l.length; (l.getD n default,d)

/-- Change one number by up to a quarter of its range. -/
private def tune (x : Draft) (d : Dice) : Draft × Dice :=
  let (i,d) := d.roll b.ranges.length
  let (r,d) := d.roll 2001
  let (low,high) := b.ranges.getD i (0,0)
  ({x with numbers := x.numbers.mapIdx fun k v => if k = i then between low high (v+(high-low)*(r.real-1000)/4000) else v},d)

/-- The key of a new part: that of another part of its kind, or one. A part without a command has none. -/
private def keyFor (x : Draft) (k : Kind) : Nat := if k.motor.isSome || k.engine.isSome || k.frees.isSome then ((x.parts.find? (·.kind == k.name)).map (·.key)).getD 1 else 0

/-- Push a part between part `i` and all parts above it, or on its top if nothing is there. -/
private def insert (x : Draft) (i : Nat) (name : String) : Draft :=
  let p := x.parts.getD i default
  let top := p.y+(((b.shop.kind? p.kind).getD default).sizeAt p.turn).2
  let k := (b.shop.kind? name).getD default
  {x with parts := (x.parts.map fun q => if top ≤ q.y then {q with y := q.y+k.tall} else q) ++ [{kind := name,x := p.x,y := top,key := keyFor x k}]}

/-- Change one part: add it beside another one or between two others, remove, move, turn or replace it. The cargo stays. -/
private def rebuild (x : Draft) (d : Dice) : Draft × Dice :=
  let open_ := b.mission.opens.map (·.1)
  let (what,d) := d.roll 100
  let (i,d) := d.roll x.parts.length
  let p := x.parts.getD i default
  let mine := p.kind == b.mission.cargo
  let put (q : Placed) : Draft := {x with parts := x.parts.set i q}
  if what < 25 then
    let (name,d) := pick open_ d
    let (side,d) := pick Side.all d
    let (turn,d) := d.roll 8
    let (slide,d) := d.roll 4
    let turn := if turn < 4 then 0 else turn%4
    let (w,h) := ((b.shop.kind? p.kind).getD default).sizeAt p.turn
    let k := (b.shop.kind? name).getD default
    let (v,g) := k.sizeAt turn
    let s : Int := slide
    let (px,py) : Int × Int := match side with | .right => (p.x+w,p.y+s-1) | .up => (p.x+s-1,p.y+h) | .left => (p.x-v,p.y+s-1) | .down => (p.x+s-1,p.y-g)
    ({x with parts := x.parts ++ [{kind := name,x := px,y := py,turn,key := keyFor x k}]},d)
  else if what < 40 then let (name,d) := pick open_ d; (b.insert x i name,d)
  else if what < 55 then (if mine then x else {x with parts := x.parts.eraseIdx i},d)
  else if what < 75 then
    let (s,d) := pick Side.all d
    (put {p with x := p.x+s.step.1,y := p.y+s.step.2},d)
  else if what < 92 then
    let same := open_.filter fun n => n != p.kind && ((b.shop.kind? n).map fun k => (k.wide,k.tall)) == ((b.shop.kind? p.kind).map fun k => (k.wide,k.tall))
    let (n,d) := pick same d
    (if mine || same.isEmpty then x else put {p with kind := n,key := keyFor x ((b.shop.kind? n).getD default)},d)
  else let (t,d) := d.roll 4; (put {p with turn := t},d)

/-- Answer the last failure: a stronger part of the same size where a joint broke, or one more tank for an engine or a motor that ran dry. Another failure gives a change by chance. -/
private def mend (x : Draft) (r : Report) (d : Dice) : Draft × Dice :=
  let open_ := b.mission.opens.filterMap fun (n,_) => b.shop.kind? n
  match r.events.findSome? fun (_,e) => match e with | .broke i j => some (i,j) | _ => none with
  | some (i,j) =>
    let (side,d) := d.roll 2
    let i := if side = 0 then i else j
    let p := x.parts.getD i default
    let k := (b.shop.kind? p.kind).getD default
    let better := open_.filter fun q => q.wide = k.wide && q.tall = k.tall && k.strength < q.strength && q.round == k.round
    let (q,d) := pick better d
    if better.isEmpty || p.kind == b.mission.cargo then b.rebuild x d else ({x with parts := x.parts.set i {p with kind := q.name}},d)
  | none =>
    let tanks := open_.filter (·.tank.isSome)
    if r.view.dry.isEmpty || tanks.isEmpty then b.rebuild x d else
    let (i,d) := d.roll x.parts.length
    let (t,d) := pick tanks d
    (b.insert x i t.name,d)

/-- Change a draft until it has no fault and is not the same one. The change does not count as a start. After 200 tries the draft stays. -/
def change (w : Builder) (x : Draft) (r : Report) (d : Dice) : Draft × Dice := Id.run do
  let mut d := d
  for _ in [0:200] do
    let (more,d1) := d.roll (max 1 w.bold)
    d := d1
    let mut y := x
    for _ in [0:more+1] do
      let (tunes,d1) := d.chance w.tunes
      let (reads,d2) := d1.chance w.reads
      let (z,d3) := if reads then b.mend y r d2 else if tunes && !b.ranges.isEmpty then b.tune y d2 else b.rebuild y d2
      y := z
      d := d3
    if y != x && (b.faults y).isEmpty then return (y,d)
  return (x,d)

/-- Let a builder work from the first draft of the mission, or from another one. `helps` holds drafts that the game shows after a number of failed starts, such as a hint with the places of the
parts. The builder starts the shown draft as it is and works on from there. Real players can also refuse a hint. -/
def search (w : Builder) (seed : Nat) (from_ : Draft := b.first) (helps : List (Nat × Draft) := []) : Search := Id.run do
  let mut d := Dice.ofSeed seed
  let mut x := from_
  let mut r := b.run x
  let mut course := [r.near]
  if r.won then return {won := true,starts := 1,draft := x,course}
  let mut base := (x,r)
  let mut stuck := 0
  let mut best := (x,r.near)
  for n in [1:w.starts] do
    let shown := helps.lookup n
    let (y,d1) := match shown with | some y => (y,d) | none => b.change w x r d
    let (keep,d2) := d1.chance w.keeps
    d := d2
    let s := b.run y
    if best.2 < s.near then best := (y,s.near)
    course := best.2 :: course
    if s.won then return {won := true,starts := n+1,draft := y,course := course.reverse}
    stuck := if r.near < s.near then 0 else stuck+1
    if r.near ≤ s.near || keep || shown.isSome then
      x := y
      r := s
    if shown.isSome then base := (y,s)
    if w.resets != 0 && w.resets ≤ stuck then
      x := base.1
      r := base.2
      stuck := 0
  return {won := false,starts := w.starts,draft := best.1,course := course.reverse}

/-- Many builders of one kind. Each seed is one person. -/
def many (w : Builder) (count : Nat) (first : Nat := 0) (tasks : Nat := 8) : List Search := Lab.sweep count (fun k => b.search w (first+k)) tasks

/-! ## Questions about a mission and a machine -/

/-- The parts that a machine does not need: it also wins without the part, or with a cheaper open kind of the same size in its place (`some kind`). -/
def spare (x : Draft) : List (Nat × Option String) :=
  (List.range x.parts.length).filterMap fun i =>
    let p := x.parts.getD i default
    if p.kind == b.mission.cargo then none
    else if b.wins {x with parts := x.parts.eraseIdx i} then some (i,none)
    else match b.shop.kind? p.kind with
      | none => none
      | some k =>
        let others := (b.mission.opens.filterMap fun (n,_) => b.shop.kind? n).filter fun q => q.name != k.name && q.wide = k.wide && q.tall = k.tall && q.cost < k.cost
        (others.find? fun q => b.wins {x with parts := x.parts.set i {p with kind := q.name}}).map fun q => (i,some q.name)

/-- The kinds that a winning machine really needs. A machine that does not win needs nothing. -/
def needs (x : Draft) : List String :=
  if !b.wins x then [] else
  let free := (b.spare x).map (·.1)
  ((x.parts.zipIdx.filter fun (p,i) => p.kind != b.mission.cargo && !free.contains i).map (·.1.kind)).eraseDups

/-- Take spare parts away until the machine needs each one. The order of the parts decides which ones go first. -/
def lean (x : Draft) : Draft := Id.run do
  let mut x := x
  for _ in [0:x.parts.length] do
    match (List.range x.parts.length).find? fun i => (x.parts.getD i default).kind != b.mission.cargo && b.wins {x with parts := x.parts.eraseIdx i} with
    | some i => x := {x with parts := x.parts.eraseIdx i}
    | none => break
  return x

/-- Compare a start with starts of shorter ticks. The answer holds the greatest change of the measure of the mission, and whether each start has the same result. -/
def steady (x : Draft) (parts : List Nat := [2]) : Float × Bool :=
  let r := b.run x
  let l := parts.map fun n => b.run x {b.watch with tick := b.watch.tick/n.real}
  (l.foldl (fun m s => max m (s.near-r.near).abs) 0,l.all (·.won == r.won))

/-- The machine wins with every number of its plan moved by this share of its range, up and down. The answer lists the numbers that fail. A person cannot press a key at an exact time. -/
def touchy (x : Draft) (share : Float) : List Nat :=
  (List.range x.numbers.length).filter fun i => [share,-share].any fun s =>
    let (low,high) := b.ranges.getD i (0,0)
    !b.wins {x with numbers := x.numbers.mapIdx fun k v => if k = i then between low high (v+s*(high-low)) else v}

/-- The share of small changes of the parts that a machine survives: each part except the cargo moved by one cell to each side, if the build has no fault then. The answer holds the wins and the
tries. -/
def neighbors (x : Draft) : Nat × Nat :=
  let l := (List.range x.parts.length).flatMap fun i => let p := x.parts.getD i default
    if p.kind == b.mission.cargo then [] else Side.all.map fun s => {x with parts := x.parts.set i {p with x := p.x+s.step.1,y := p.y+s.step.2}}
  let l := l.filter fun y => (b.faults y).isEmpty
  (l.countP b.wins,l.length)

end Bench

/-- The missions that one machine wins, for each machine. A mission takes the machine without a look at its budget and its open kinds, so the answer shows whether one idea answers all questions.
Each
mission runs the machine with the plan of its own mission and with its own cargo. -/
def everywhere (benches : List Bench) (drafts : List Draft) : List (List Bool) :=
  Lab.parallel (benches.zip drafts) fun (own,x) => benches.map fun b =>
    let parts := x.parts.map fun p => if p.kind == own.mission.cargo then {p with kind := b.mission.cargo} else p
    let kinds := ((parts.map (·.kind)).filter (· != b.mission.cargo)).eraseDups
    let q := {b.mission with opens := kinds.map (·,parts.length),budget := 1000000,weight := none,room := (1000,1000)}
    (b.shop.costOf parts ≤ 1000000 && (q.faults b.shop parts).isEmpty) && (q.run b.shop {parts,plan := own.plan x.numbers} b.watch).won

/-- The kinds that no machine needs. `solved` pairs each bench with its winning machines. -/
def worthless (shop : Shop) (solved : List (Bench × List Draft)) : List String :=
  let used := (Lab.parallel (solved.flatMap fun (b,l) => l.map (b,·)) fun (b,x) => b.needs x).flatten
  let cargo := solved.map (·.1.mission.cargo)
  (shop.kinds.map (·.name)).filter fun n => !used.contains n && !cargo.contains n

/-- The energy that a machine gains from nothing, as a share of the work of its engines and motors or of one kilojoule if they do less. A sound machine has zero or less, apart from a small error
of the tick. -/
def Report.gain (r : Report) : Float := r.surplus/max 1000 r.work

end Gamelib.Contraption
