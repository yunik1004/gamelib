import Gamelib.Time.Almanac
import Gamelib.World.Rules.PeopleBase

/-! Days, seasons and weather, the plans of people for a day, what holds for some time, and what happens by chance.

`calendar` writes the date into the thing with the stat `day`, the seconds of a day. Its meter `hour` is the time of day, and its facts are `day`, `weekday`, `season`, `date`, `year`, `sky`,
`phase` and the
named conditions of the caller with `yes` or `no`. One weather belongs to a whole day. `routines` is a computer player that reads the clock and its own ties. It goes straight and around corners. -/

namespace Gamelib.World.Rules.People
open Blockout (Vec)

/-- `start` is the hour at the time zero. `phases` lists parts of the day with their first hour, in rising order. `week` names the weekdays.
`named` gives a name to a condition, for example to a feast or to the hours of a shop. -/
structure Calendar where
  start : Float := 0
  almanac : Almanac String := {seasons := [{name := "year",days := 365}]}
  phases : List (String × Float) := []
  week : List String := []
  named : List (String × Almanac.When String) := []

/-- The part of the day at an hour. Before the first one, the last one of the day before goes on. -/
def Calendar.phase (c : Calendar) (h : Float) : String :=
  (c.phases.foldl (fun p (n,from_) => if from_ ≤ h then n else p) ((c.phases.getLast?.map (·.1)).getD ""))

/-- The memory is the minute of the last entry and the weather of its day. -/
def calendar (c : Calendar) : Rule (Option (Nat × Option String)) := .keep "calendar" (fun _ => none) fun w s => Id.run do
  let some i := calendar? w | return (#[],s)
  let some t := w.thing? i | return (#[],s)
  let now := w.time/t.base "day" + c.start/24
  let minute := (now*1440 + 1e-6).floor.toUInt64.toNat
  if s.any (·.1 == minute) then return (#[],s)
  let (day,m) := (minute/1440,minute%1440)
  let sky := match s with
    | some (old,sky) => if old/1440 == day then sky else (c.almanac.roll day (w.dice "calendar")).1
    | none => (c.almanac.roll day (w.dice "calendar")).1
  let weekday := c.almanac.weekday day
  let facts : List (String × String) := [("day",toString day),("weekday",c.week.getD weekday (toString weekday)),("season",c.almanac.seasonName day),("date",toString (c.almanac.date day)),
    ("year",toString (c.almanac.year day)),("sky",sky.getD ""),("phase",c.phase (m.real/60))] ++ c.named.map fun (n,x) => (n,if x.at_ c.almanac day sky m then "yes" else "no")
  let mut out : Array Change := #[.meter i "hour" (some ⟨m.real/60,24,0⟩)]
  for (k,v) in facts do
    if t.fact? k != some v then out := out ++ #[.learn i k v,.event {kind := "calendar",who := some i,what := s!"{k}={v}"}]
  return (out,some (minute,sky))

/-! ## Plans of a day -/

/-- Where somebody wants to be: at a place, at the thing of an own tie (for example `home`), or at the nearest thing with a stat. -/
inductive Spot where
  | at_ (p : Vec)
  | to (axis : String)
  | near (stat : String)
  | here
  deriving Repr, Inhabited

def Spot.find (w : World) (i : Id) (t : Thing) : Spot → Option (Vec × Option Id)
  | .at_ p => some (p,none)
  | .here => some (t.at_,none)
  | .to axis => (tied? t axis).bind fun j => (w.thing? j).map fun u => (u.at_,some j)
  | .near stat => (w.things.zipIdx.foldl (init := (none : Option (Float × Vec × Id))) fun b (u,j) =>
      if u.gone || j == i || u.base stat ≤ 0 then b else let d := (u.at_ - t.at_).length; if b.all (d < ·.1) then some (d,u.at_,j) else b).map fun (_,p,j) => (p,some j)

/-- One entry of a plan: when it holds, where to be, and the orders to give there. The orders get the number of the thing at the place. -/
structure Visit where
  when_ : Ask
  spot : Spot := .here
  reach : Float := 1
  does : World → Id → Option Id → List Order := fun _ _ _ => []

/-- Things with the stat `routine` follow the first entry of the plan that holds now. Put several plans side by side under different names, with a number of the stat for each kind of plan. -/
def routines (name : String) (number : Float) (plan : List Visit) : Rule Unit := .each s!"routines {name}" (fun t => t.base "routine" == number) fun w i t =>
  match plan.find? fun v => v.when_ w i with
  | none => #[]
  | some v => match v.spot.find w i t with
    | none => #[]
    | some (p,j) =>
      let size := ((j.bind w.thing?).map (·.reach)).getD 0
      match if v.spot matches .here then none else approach w i p (v.reach + size) j with
      | some o => #[.order o]
      | none => (v.does w i j).toArray.map (.order ·)

/-! ## What holds for a while, and chance -/

/-- While `holds` is true, the stats change: a name, a factor and a sum for each. With `whole` the question goes to the thing that stands for the side, so a nation can help all its people. -/
structure Sway where
  holds : Ask
  marks : List (String × Float × Float)
  whole : Bool := false

/-- Weather, skills, laws of a land, rulers and tired people change stats in this way. -/
def sways (name : String) (l : List Sway) : Rule Unit := .of s!"sways {name}" fun w => Id.run do
  let mut out := #[]
  for s in l do
    let states : Array String := if s.whole then w.heads.filterMap fun i => if s.holds w i then (w.thing? i).map (·.name) else none else #[]
    if s.whole && states.isEmpty then continue
    for h : i in [0:w.things.size] do
      let t := w.things[i]
      if t.gone then continue
      if if s.whole then t.side != "" && states.contains t.side else s.holds w i then
        for (stat,times,plus) in s.marks do out := out.push (.mark {who := i,stat,times,plus})
  return out

/-- Something that can happen to a thing. It needs `who`. Then it comes with the chance `daily` for each day, or at once without a number. After it, the same thing is safe for `gap` seconds,
and it happens at most `most` times. `part` multiplies the chance for one thing now, for example for a town with a good watch. An event `omen` comes `warn` seconds before it. -/
structure Fate where
  name : String
  who : Ask
  daily : Option Float := none
  part : World → Id → Float := fun _ _ => 1
  gap : Float := 0
  most : Nat := 1000000000
  warn : Float := 0
  does : World → Id → List Change

/-- The memory holds the last time and the number of each fate for each thing. `every` is the time between two looks in seconds. -/
def fates (name : String) (day every : Float) (l : List Fate) : Rule (List (String × Id × Float × Nat)) := .keep s!"fates {name}" (fun _ => []) fun w s => Id.run do
  if !due w every then return (#[],s)
  let mut s := s
  let mut out := #[]
  let mut dice := w.dice s!"fates {name}"
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone then continue
    for f in l do
      if !f.who w i then continue
      let old := s.find? fun (n,j,_) => j == i && n == f.name
      if old.any fun (_,_,at_,n) => f.most ≤ n || w.time < at_ + f.gap then continue
      let (yes,d) := odds dice ((f.daily.map fun p => 1 - (1 - min 1 p).pow (every/day)).getD 1*f.part w i)
      dice := d
      if !yes then continue
      s := (f.name,i,w.time + f.warn,((old.map (·.2.2.2)).getD 0) + 1) :: s.filter fun (n,j,_) => !(j == i && n == f.name)
      if 0 < f.warn then out := out.push (.event {kind := "omen",who := some i,at_ := t.at_,what := f.name,amount := f.warn})
      for c in Change.event {kind := "fate",who := some i,at_ := t.at_,what := f.name} :: f.does w i do out := out.push (.later f.warn c)
  return (out,s)

end Gamelib.World.Rules.People
