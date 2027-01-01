import Gamelib.Verification.Balance.Lab
import Gamelib.World.Rules.MatterJoints

/-! Machines from parts on a grid, missions for them, and computer builders. A builder starts from a draft, changes it, starts the machine in the real world and keeps what comes nearer to the goal,
as a
person does. This file has no rule.

A mission gives the rules, the land, the goal and the limits, so it serves cars, towers, bridges, rockets and catapults. The machine consists of ordinary things with the ties of `joints`.

Limits: parts fill whole cells and turn by quarters. Two parts that touch hang together. All answers come from runs, so they hold for these drafts and this length of a tick. -/

namespace Gamelib.World.Matter
open Blockout (Vec Frame)
open Lab (Dice)

/-- Numbers of cells along the three axes. -/
abbrev Cells3 := Int × Int × Int

/-- A kind of part. `thing` is the body around its center, and `size` its box in cells. `joint` is the kind of joint to its neighbors, and a part with another joint than the one of the shop owns it,
for
example a wheel its axle. `strong` orders parts of one size, so a builder can take a stronger one. -/
structure PartKind where
  name : String
  thing : Thing
  size : Cells3 := (1,1,1)
  cost : Nat := 1
  joint : String := ""
  strong : Float := 0
  deriving Inhabited

/-- A part at the lowest cell of its box, after quarter turns around the third axis and then around the second one. -/
structure Placed where
  kind : String
  at_ : Cells3
  turn : Nat := 0
  tip : Nat := 0
  deriving Repr, BEq, Inhabited

/-- All parts of a game. `cell` is the edge of a cell in meters, and `joint` the joint between two ordinary parts. -/
structure Shop where
  kinds : List PartKind
  cell : Float := 1
  joint : String := "weld"
  deriving Inhabited

/-- Something that a builder can change: the parts, and the numbers of the plan, such as the time of a start. -/
structure Draft where
  parts : List Placed
  numbers : List Float := []
  deriving Repr, BEq, Inhabited

namespace Shop
variable (s : Shop)

def kind? (n : String) : Option PartKind := s.kinds.find? (·.name == n)
def costOf (l : List Placed) : Nat := (l.map fun p => ((s.kind? p.kind).map (·.cost)).getD 0).sum
def massOf (l : List Placed) : Float := l.foldl (fun m p => m + ((s.kind? p.kind).map (·.thing.mass)).getD 0) 0
/-- The size of a part after its turns. -/
def sizeOf (p : Placed) : Cells3 :=
  let (x,y,z) := ((s.kind? p.kind).map (·.size)).getD (1,1,1)
  let (x,y) := if p.turn % 2 = 1 then (y,x) else (x,y)
  if p.tip % 2 = 1 then (z,y,x) else (x,y,z)
/-- Two parts share a cell. -/
def overlap (a b : Placed) : Bool :=
  let (u,v) := (s.sizeOf a,s.sizeOf b)
  a.at_.1 < b.at_.1+v.1 && b.at_.1 < a.at_.1+u.1 && a.at_.2.1 < b.at_.2.1+v.2.1 && b.at_.2.1 < a.at_.2.1+u.2.1 && a.at_.2.2 < b.at_.2.2+v.2.2 && b.at_.2.2 < a.at_.2.2+u.2.2
/-- Two parts share a side of a cell. -/
def touch (a b : Placed) : Bool := !s.overlap a b && ([(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)] : List Cells3).any fun d =>
  s.overlap {a with at_ := (a.at_.1+d.1,a.at_.2.1+d.2.1,a.at_.2.2+d.2.2)} b

/-- The things of a machine. Part `k` gets the number `first + k`. `corner` is the place of the cell zero. -/
def build (first : Id) (corner : Vec) (parts : List Placed) : Array Thing :=
  let all := parts.toArray
  all.mapIdx fun k p =>
    let c := (s.kind? p.kind).getD default
    let (x,y,z) := s.sizeOf p
    let middle : Vec := ⟨Float.ofInt (2*p.at_.1+x)/2,Float.ofInt (2*p.at_.2.1+y)/2,Float.ofInt (2*p.at_.2.2+z)/2⟩
    let turned (v : Vec) : Vec := Frame.spin ⟨0,1,0⟩ (90*p.tip.real) (Frame.spin ⟨0,0,1⟩ (90*p.turn.real) v)
    let f := c.thing.frame
    let ties := (List.range all.size).flatMap fun m =>
      let q := all.getD m default
      if m = k || !s.touch p q then [] else
      let d := (s.kind? q.kind).getD default
      -- The part with its own joint owns it, or else the later one.
      let mine := if (c.joint == "") == (d.joint == "") then m < k else c.joint != ""
      if mine then [(first+m,if c.joint == "" then s.joint else c.joint,1),(first+m,"through",1)] else []
    {c.thing with
      name := s!"{p.kind} {k}"
      frame := {at_ := corner + middle.scale s.cell,ex := turned f.ex,ey := turned f.ey,ez := turned f.ez}
      ties := c.thing.ties ++ ties}
end Shop

/-- A mission. `rules` gets the numbers of the plan and gives all rules, `joints` among them. `core` is the part that the goal asks for, for example the cargo.
* `start` is the world without the machine, and `at_` the place of the cell zero.
* `opens` lists the parts of the shop with their greatest number. `budget`, `weight` in kilograms and `room` in cells limit the machine.
* `goal` must hold for `holds` seconds, within `seconds`. `near` tells how near a world is to the goal, where one means that it is reached. `fails` ends the run.
* `ranges` holds the least and the greatest value of each number of the plan. -/
structure Mission (σ : Type) where
  shop : Shop
  core : String
  rules : List Float → Rule σ
  start : World
  at_ : Vec := {}
  opens : List (String × Nat)
  budget : Nat := 1000000
  weight : Option Float := none
  room : Cells3 := (12,12,12)
  seconds : Float := 20
  holds : Float := 0
  goal : World → Id → Bool
  near : World → Id → Float
  fails : World → Id → Bool := fun _ _ => false
  ranges : List (Float × Float) := []
  first : Draft

/-- A reason why a draft cannot start. Numbers are places in its list of parts. -/
inductive Fault where
  | unknown (kind : String)
  | closed (kind : String)
  | tooMany (kind : String)
  /-- It needs exactly one core. -/
  | core
  | outside (part : Nat)
  | overlap (a b : Nat)
  /-- Nothing joins the part to the core. -/
  | loose (part : Nat)
  | tooDear (cost : Nat)
  | tooHeavy
  deriving Repr, BEq

/-- The result of one start. `near` is the nearest state to the goal. `broke` holds the pairs of parts that lost their joint, and `dry` the meters that became empty, each with its part. -/
structure Report where
  won : Bool
  near : Float
  seconds : Float
  broke : List (Nat × Nat) := []
  dry : List (Nat × String) := []
  last : World
  deriving Inhabited

/-- How a person builds. The numbers are guesses until you watch real players. `starts` is the greatest number of starts.
`reads` is the part in percent of changes that answer the last failure: a stronger
part where a joint broke, or one more part with the meter that ran empty. `keeps` is the chance in percent to keep a worse machine.
`bold` is the greatest number of changes before a start, and `tunes` the
part in percent of them that turn a number of the plan. After `resets` starts without progress it goes back to the first draft, and zero means never. -/
structure Builder where
  starts : Nat
  reads : Nat := 0
  keeps : Nat := 0
  bold : Nat := 2
  tunes : Nat := 40
  resets : Nat := 0
  deriving Repr, Inhabited

/-- The way of one builder. `starts` counts the starts until the first success or until the end, and `course` is the best measure after each start. -/
structure Trials where
  won : Bool
  starts : Nat
  draft : Draft
  course : List Float := []
  deriving Repr, Inhabited

namespace Mission
variable {σ : Type} (q : Mission σ)

/-- All reasons why the mission refuses a draft. -/
def faults (d : Draft) : List Fault := Id.run do
  let s := q.shop
  let l := d.parts.toArray
  let mut out := #[]
  for n in (d.parts.map (·.kind)).eraseDups do
    if (s.kind? n).isNone then out := out.push (.unknown n)
    else if n != q.core then match q.opens.lookup n with
      | none => out := out.push (.closed n)
      | some most => if most < d.parts.countP (·.kind == n) then out := out.push (.tooMany n)
  if d.parts.countP (·.kind == q.core) != 1 then out := out.push .core
  let pairs := (List.range l.size).flatMap fun a => (List.range a).map fun b => (b,a)
  for h : i in [0:l.size] do
    let p := l[i]
    let (x,y,z) := s.sizeOf p
    if p.at_.1 < 0 || p.at_.2.1 < 0 || p.at_.2.2 < 0 || q.room.1 < p.at_.1+x || q.room.2.1 < p.at_.2.1+y || q.room.2.2 < p.at_.2.2+z then out := out.push (.outside i)
  for (a,b) in pairs do if s.overlap (l.getD a default) (l.getD b default) then out := out.push (.overlap a b)
  let ways := pairs.filter fun (a,b) => s.touch (l.getD a default) (l.getD b default)
  let mut joined := ((l.findIdx? (·.kind == q.core)).toList : List Nat)
  for _ in [0:l.size] do
    let old := joined
    joined := (old ++ ways.flatMap fun (a,b) => if old.contains a then [b] else if old.contains b then [a] else []).eraseDups
    if joined.length = old.length then break
  for i in [0:l.size] do if !joined.contains i then out := out.push (.loose i)
  if q.budget < s.costOf d.parts then out := out.push (.tooDear (s.costOf d.parts))
  if q.weight.any (· < s.massOf d.parts) then out := out.push .tooHeavy
  return out.toList

/-- Start a draft without a look at its faults. `finer` divides the length of a tick. -/
def play (d : Draft) (finer : Nat := 1) : Report := Id.run do
  let first := q.start.things.size
  let rules := q.rules d.numbers
  let mut w := ready {q.start with things := q.start.things ++ q.shop.build first q.at_ d.parts,tick := q.start.tick/finer.real}
  let mut s := rules.start w
  let core := first + (d.parts.findIdx? (·.kind == q.core)).getD 0
  let n := d.parts.length
  let mine (i : Option Id) : Option Nat := i.bind fun i => if first ≤ i && i < first+n then some (i-first) else none
  let mut out : Report := {won := false,near := 0,seconds := 0,last := w}
  let mut since : Option Float := none
  for _ in [0:w.ticks q.seconds] do
    (w,s) := step rules w s
    for e in w.events do
      if e.kind == "broke" then if let (some a,some b) := (mine e.who,mine e.whom) then out := {out with broke := out.broke ++ [(a,b)]}
      if e.kind == "empty" then if let some a := mine e.who then if !out.dry.contains (a,e.what) then out := {out with dry := out.dry ++ [(a,e.what)]}
    if (w.thing? core).isNone || q.fails w core then break
    if q.goal w core then
      let t := since.getD w.time
      since := some t
      if q.holds ≤ w.time - t + 1e-6 then return {out with won := true,near := 1,seconds := w.time,last := w}
    else since := none
    out := {out with near := max out.near (min 0.999 (q.near w core))}
  return {out with seconds := w.time,last := w}

/-- Start a draft. One with faults does not start. -/
def run (d : Draft) : Report := if (q.faults d).isEmpty then q.play d else {won := false,near := 0,seconds := 0,last := q.start}
def wins (d : Draft) : Bool := (q.run d).won

private def pick [Inhabited A] (l : List A) (d : Dice) : A × Dice := let (n,d) := d.roll (max 1 l.length); (l.getD n default,d)
private def ways : List Cells3 := [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
private def moved (p : Placed) (d : Cells3) : Placed := {p with at_ := (p.at_.1+d.1,p.at_.2.1+d.2.1,p.at_.2.2+d.2.2)}
private def like (n m : String) : Bool := ((q.shop.kind? n).map (·.size)) == (q.shop.kind? m).map (·.size)

/-- Put a part of this kind beside another one. -/
private def beside (x : Draft) (i : Nat) (name : String) (d : Dice) : Draft × Dice :=
  let p := x.parts.getD i default
  let (side,d) := pick ways d
  let (u,v) := (q.shop.sizeOf p,q.shop.sizeOf {kind := name,at_ := (0,0,0)})
  let shift (s a b : Int) : Int := if 0 < s then a else if s < 0 then -b else 0
  ({x with parts := x.parts ++ [moved {kind := name,at_ := p.at_} (shift side.1 u.1 v.1,shift side.2.1 u.2.1 v.2.1,shift side.2.2 u.2.2 v.2.2)]},d)

/-- Change one part: add, remove, move, replace or turn it. The core stays what it is. -/
private def rebuild (x : Draft) (d : Dice) : Draft × Dice :=
  let (what,d) := d.roll 100
  let (i,d) := d.roll x.parts.length
  let p := x.parts.getD i default
  let core := p.kind == q.core
  if what < 40 then let (name,d) := pick (q.opens.map (·.1)) d; q.beside x i name d
  else if what < 55 then (if core then x else {x with parts := x.parts.eraseIdx i},d)
  else if what < 75 then let (s,d) := pick ways d; ({x with parts := x.parts.set i (moved p s)},d)
  else if what < 90 then
    let same := (q.opens.map (·.1)).filter fun n => n != p.kind && q.like n p.kind
    let (n,d) := pick same d
    (if core || same.isEmpty then x else {x with parts := x.parts.set i {p with kind := n}},d)
  else
    let (t,d) := d.roll 4
    let (u,d) := d.roll 2
    ({x with parts := x.parts.set i (if u = 0 then {p with turn := t} else {p with tip := t})},d)

/-- Answer the last failure. -/
private def mend (x : Draft) (r : Report) (d : Dice) : Draft × Dice :=
  match r.broke,r.dry with
  | (a,b) :: _,_ =>
    let (side,d) := d.roll 2
    let i := if side = 0 then a else b
    let p := x.parts.getD i default
    let strong (n : String) : Float := ((q.shop.kind? n).map (·.strong)).getD 0
    let better := (q.opens.map (·.1)).filter fun n => q.like n p.kind && strong p.kind < strong n
    let (n,d) := pick better d
    if better.isEmpty || p.kind == q.core then q.rebuild x d else ({x with parts := x.parts.set i {p with kind := n}},d)
  | [],(i,meter) :: _ =>
    let tanks := (q.opens.map (·.1)).filter fun n => (q.shop.kind? n).any fun k => (k.thing.meter? meter).isSome
    let (n,d) := pick tanks d
    if tanks.isEmpty then q.rebuild x d else q.beside x i n d
  | [],[] => q.rebuild x d

private def put (x : Draft) (i : Nat) (f : Float → Float) : Draft :=
  let (low,high) := q.ranges.getD i (0,0)
  {x with numbers := x.numbers.mapIdx fun k v => if k = i then max low (min high (f v)) else v}

/-- Change a draft until it has no fault and is not the same one. After 200 tries the draft stays. -/
def change (b : Builder) (x : Draft) (r : Report) (d : Dice) : Draft × Dice := Id.run do
  let mut d := d
  for _ in [0:200] do
    let (more,d1) := d.roll (max 1 b.bold)
    d := d1
    let mut y := x
    for _ in [0:more+1] do
      let (a,d1) := d.roll 100
      let (c,d2) := d1.roll 100
      d := d2
      let (z,d3) := if a < b.reads then q.mend y r d else if c < b.tunes && !q.ranges.isEmpty then
          let (i,d) := d.roll q.ranges.length
          let (u,d) := d.roll 2001
          let (low,high) := q.ranges.getD i (0,0)
          (q.put y i (· + (high-low)*(u.real-1000)/4000),d) else q.rebuild y d
      y := z
      d := d3
    if y != x && (q.faults y).isEmpty then return (y,d)
  return (x,d)

/-- Let a builder work from a draft. `helps` holds drafts that the game shows after a number of starts, such as a hint. The builder starts a shown draft as it is and works on from there. -/
def search (b : Builder) (seed : Nat) (from_ : Draft := q.first) (helps : List (Nat × Draft) := []) : Trials := Id.run do
  let mut d := Dice.ofSeed seed
  let mut x := from_
  let mut r := q.run x
  let mut course := [r.near]
  if r.won then return {won := true,starts := 1,draft := x,course}
  let mut base := (x,r)
  let mut stuck := 0
  let mut best := (x,r.near)
  for n in [1:b.starts] do
    let shown := helps.lookup n
    let (y,d1) := match shown with | some y => (y,d) | none => q.change b x r d
    let (keep,d2) := d1.roll 100
    d := d2
    let s := q.run y
    if best.2 < s.near then best := (y,s.near)
    course := best.2 :: course
    if s.won then return {won := true,starts := n+1,draft := y,course := course.reverse}
    stuck := if r.near < s.near then 0 else stuck+1
    if r.near ≤ s.near || keep < b.keeps || shown.isSome then
      x := y
      r := s
    if shown.isSome then base := (y,s)
    if b.resets != 0 && b.resets ≤ stuck then
      x := base.1
      r := base.2
      stuck := 0
  return {won := false,starts := b.starts,draft := best.1,course := course.reverse}

/-- Many builders of one kind. Each seed is one person. -/
def many (b : Builder) (count : Nat) (first : Nat := 0) (tasks : Nat := 8) : List Trials := Lab.sweep count (fun k => q.search b (first+k)) tasks

/-! ## Questions about a mission and a machine -/

private def drop (x : Draft) (i : Nat) : Draft := {x with parts := x.parts.eraseIdx i}
private def others (x : Draft) : List Nat := (List.range x.parts.length).filter fun i => (x.parts.getD i default).kind != q.core

/-- Parts that a machine does not need: it also wins without the part, or with a cheaper open kind of the same size in its place. -/
def spare (x : Draft) : List (Nat × Option String) := (q.others x).filterMap fun i =>
  let p := x.parts.getD i default
  let cost (n : String) : Nat := ((q.shop.kind? n).map (·.cost)).getD 0
  if q.wins (drop x i) then some (i,none) else
    ((q.opens.map (·.1)).find? fun n => q.like n p.kind && cost n < cost p.kind && q.wins {x with parts := x.parts.set i {p with kind := n}}).map fun n => (i,some n)

/-- The kinds that a winning machine really needs. -/
def needs (x : Draft) : List String := if !q.wins x then [] else
  (((q.others x).filter fun i => !q.wins (drop x i)).map fun i => (x.parts.getD i default).kind).eraseDups

/-- Take parts away until the machine needs each one. -/
def lean (x : Draft) : Draft := Id.run do
  let mut x := x
  for _ in [0:x.parts.length] do
    let y := x
    match (q.others y).find? fun i => q.wins (drop y i) with
    | some i => x := drop x i
    | none => break
  return x

/-- Compare a start with one of half as long ticks: the change of `near`, and whether both have the same result. -/
def steady (x : Draft) : Float × Bool := let (a,b) := (q.play x,q.play x 2); ((a.near-b.near).abs,a.won == b.won)

/-- The numbers of the plan that must be exact: the machine fails if one of them moves by this part of its range, up or down. -/
def touchy (x : Draft) (part : Float) : List Nat := (List.range x.numbers.length).filter fun i =>
  let (low,high) := q.ranges.getD i (0,0)
  [part,-part].any fun s => !q.wins (q.put x i (· + s*(high-low)))

/-- The wins and the number of small changes: each part except the core moved by one cell to each side, as far as the draft has no fault then. -/
def neighbors (x : Draft) : Nat × Nat :=
  let l := (q.others x).flatMap fun i => ways.map fun s => {x with parts := x.parts.set i (moved (x.parts.getD i default) s)}
  let l := l.filter fun y => (q.faults y).isEmpty
  (l.countP q.wins,l.length)

end Mission

/-- The missions that each machine wins, without a look at budgets and open kinds. So the answer shows whether one idea solves all missions. Each machine gets the core of the other mission. -/
def everywhere {σ : Type} (l : List (Mission σ)) (drafts : List Draft) : List (List Bool) := (l.zip drafts).map fun (own,x) => l.map fun q =>
  (q.play {parts := x.parts.map fun p => if p.kind == own.core then {p with kind := q.core} else p,numbers := x.numbers}).won

/-- The kinds of a shop that no winning machine needs. -/
def worthless {σ : Type} (shop : Shop) (solved : List (Mission σ × List Draft)) : List String :=
  let used := solved.flatMap fun (q,l) => l.flatMap q.needs
  (shop.kinds.map (·.name)).filter fun n => !used.contains n && !solved.any fun (q,_) => q.core == n

/-- Mistakes of a mission before anybody builds. -/
def Mission.issues {σ : Type} (q : Mission σ) : List String :=
  ((q.core :: q.opens.map (·.1)).filter fun n => (q.shop.kind? n).isNone).map (s!"the shop has no part {·}") ++
  (if (q.shop.kind? q.core).any fun k => q.budget < k.cost then ["the budget does not pay for the core"] else []) ++
  (if q.first.numbers.length != q.ranges.length then ["the first plan needs one number for each range"] else []) ++
  (if q.faults q.first == [] then [] else ["the first draft has faults"])

end Gamelib.World.Matter
