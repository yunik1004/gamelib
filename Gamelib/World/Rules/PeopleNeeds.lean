import Gamelib.World.Rules.PeopleBase

/-! What people, animals and crews need, how they feel, and illness. Needs and moods are meters, so a household, a town or a ship can have them as well.

A need is full when all is well, and it falls with time. Tasks and goods fill it again. What the place of a body does to a meter,
such as cold air or water around the head, is the subject of rules about surroundings and not of this one. The mood goes toward a goal that the needs set, so a blow or a feast counts for some time
only.
An illness is a meter `ill:NAME` that holds the days that are left. -/

namespace Gamelib.World.Rules.People

/-- The meter falls by `falls` in a day. The stat `falls:METER` multiplies it for one thing, and `rate` for the moment, for example in winter. An empty need takes `harm` from the meter `from_` in a
day. Harm to `health` is a hit of the kind of the meter, so the stat `immune:METER` stops it. -/
structure Need where
  meter : String
  falls : Float
  harm : Float := 0
  from_ : String := "health"
  rate : World → Id → Float := fun _ _ => 1

/-- `day` is the length of a day and `every` the time between two steps, both in seconds. An event `harm` names the need that hurts. -/
def lacks (day every : Float) (l : List Need) : Rule Unit := .of "lacks" fun w => if !due w every then #[] else Id.run do
  let part := every/day
  let mut out := #[]
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.meters.isEmpty then continue
    for n in l do
      let some m := t.meter? n.meter | continue
      if m.value ≤ m.least then
        if 0 < n.harm then out := out ++ #[if n.from_ == "health" then .hit {target := i,amount := n.harm*part,kind := n.meter,at_ := t.at_} else .fill i n.from_ (-n.harm*part),
          .event {kind := "harm",who := some i,at_ := t.at_,amount := n.harm*part,what := n.meter}]
      let x := n.falls*part*w.stat i s!"falls:{n.meter}" 1*n.rate w i
      if 0 < x then out := out.push (.fill i n.meter (-x))
  return out

/-- The goal of a mood is `base` plus the weight of each need, from minus the whole weight for an empty one to the whole weight for a full one, plus `more`. The mood moves by at most `drift` in a
day. -/
structure Mood where
  who : Ask := Ask.any
  base : Float := 50
  weights : List (String × Float) := []
  more : World → Id → Float := fun _ _ => 0
  drift : Float := 100

def Mood.goal (m : Mood) (w : World) (i : Id) (t : Thing) : Float :=
  m.weights.foldl (init := m.base + m.more w i) fun s (n,k) => match t.meter? n with
    | some x => s + k*(2*(x.value - x.least)/max 1e-9 (x.most - x.least) - 1)
    | none => s

/-- Change the meter `mood` of all things of `who` that have it. -/
def moods (day every : Float) (m : Mood) : Rule Unit := .of "moods" fun w => if !due w every then #[] else
  let most := m.drift*every/day
  w.things.zipIdx.filterMap fun (t,i) => if t.gone then none else ((t.meter? "mood").filter fun _ => m.who w i).bind fun x =>
    let way := max (-most) (min most (max x.least (min x.most (m.goal w i t)) - x.value))
    if way.abs < 1e-9 then none else some (.fill i "mood" way)

/-- An illness lasts `days` and takes `harm` health in a day. It goes to each thing with the meter `health` within `reach` meters with the chance `spreads` for each day and each ill thing.
While it lasts, `marks` change stats. An empty need `from_` can start it with the chance `sickens` in a day. With `once`, the good `cured:NAME` protects after it. -/
structure Ail where
  name : String
  days : Float
  harm : Float := 0
  spreads : Float := 0
  reach : Float := 2
  marks : List (String × Float × Float) := []
  from_ : String := ""
  sickens : Float := 0
  once : Bool := false

def Ail.meter (a : Ail) : String := s!"ill:{a.name}"
/-- Make somebody ill. -/
def Ail.start (a : Ail) (i : Id) : Change := .meter i a.meter (some ⟨a.days,a.days,0⟩)

def ills (day every : Float) (l : List Ail) : Rule Unit := .of "ills" fun w => Id.run do
  let now := due w every
  let part := every/day
  let mut out := #[]
  let mut dice := w.dice "ills"
  for a in l do
    let name := a.meter
    let sick := w.things.zipIdx.filterMap fun (t,i) => if t.gone then none else (t.meter? name).map fun m => (i,t,m.value)
    for (i,_,left) in sick do
      for (stat,times,plus) in a.marks do out := out.push (.mark {who := i,stat,times,plus})
      if !now then continue
      if 0 < a.harm then out := out ++ #[.fill i "health" (-a.harm*part),.event {kind := "harm",who := some i,amount := a.harm*part,what := name}]
      if left ≤ part then
        out := out ++ #[.meter i name none,.event {kind := "cured",who := some i,what := a.name}]
        if a.once then out := out.push (.deal [⟨none,some i,s!"cured:{a.name}",1⟩])
      else out := out.push (.fill i name (-part))
    if !now || (sick.isEmpty && a.sickens ≤ 0) then continue
    for h : j in [0:w.things.size] do
      let t := w.things[j]
      if t.gone || (t.meter? "health").isNone || (t.meter? name).isSome || 0 < t.count s!"cured:{a.name}" then continue
      let near := sick.countP fun (_,u,_) => (u.at_ - t.at_).length ≤ a.reach + u.reach + t.reach
      let weak := 0 < a.sickens && (t.meter? a.from_).any fun m => m.value ≤ m.least
      if near == 0 && !weak then continue
      let safe : Float := (1 - min 1 a.spreads).pow (near.real*part)*(if weak then (1 - min 1 a.sickens).pow part else 1)
      let (yes,d) := odds dice (1 - safe)
      dice := d
      if yes then out := out ++ #[a.start j,.event {kind := "ill",who := some j,at_ := t.at_,what := a.name}]
  return out

end Gamelib.World.Rules.People
