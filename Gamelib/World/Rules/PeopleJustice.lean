import Gamelib.World.Rules.PeopleBase

/-! Reports about others, a judge with little time, and punishment.

The judge never knows everything. The caller says who is guilty, for example by a fact that a rule about evidence writes, and the judge finds this with a chance. So false reports can hit an innocent
one, and the record of each reporter makes their next report lighter or not. -/

namespace Gamelib.World.Rules.People

/-- A case opens when `needs` reporters, of whom each counts once, name the same one within `window` seconds. At most `most` cases open in a time of `day` seconds, and the others wait. The judge finds
a guilty one with the chance `finds`, and punishes an innocent one with the chance `errs`. The punishment bars somebody for `bars` seconds, and then `does` follows.
A reporter counts while the wrong reports are at most twice the right ones plus one. -/
structure Justice where
  needs : Nat := 2
  window : Float := 600
  most : Nat := 1000000
  day : Float := 86400
  finds : Float := 0.9
  errs : Float := 0.05
  bars : Float := 600
  guilty : World → Id → Bool
  does : World → Id → List Change := fun _ _ => []

/-- The open reports (who, whom, when, and the reason), the record of each reporter (right and wrong), and the times of the cases. -/
structure Docket where
  reports : List (Id × Id × Float × String) := []
  record : List (Id × Nat × Nat) := []
  cases : List Float := []
  deriving Inhabited

def Docket.trusts (d : Docket) (i : Id) : Bool := match d.record.find? (·.1 == i) with | some (_,right,wrong) => wrong ≤ 2*right + 1 | none => true

/-- The order `report` names `target`, with a reason in `what`. Somebody with the meter `barred`, the seconds that are left, has the stat `act` 0, so nothing on purpose is possible. Events:
`reported`, and at the end of a case `punished` or `cleared`, with the accused as `whom`, and `freed`. -/
def justice (c : Justice) : Rule Docket := .keep "justice" (fun _ => {}) fun w s => Id.run do
  let mut out := #[]
  let mut s := if s.reports.isEmpty && s.cases.isEmpty then s else
    {s with reports := s.reports.filter fun (_,_,t,_) => w.time < t + c.window,cases := s.cases.filter fun t => w.time < t + c.day}
  for o in w.orders do
    if o.verb != "report" then continue
    let some j := o.target | continue
    if j == o.who || (w.thing? j).isNone || s.reports.any (fun (a,b,_) => a == o.who && b == j) then continue
    s := {s with reports := (o.who,j,w.time,o.what) :: s.reports}
    out := out.push (.event {kind := "reported",who := some o.who,whom := some j,what := o.what})
  let mut dice := w.dice "justice"
  for j in (s.reports.map (·.2.1)).eraseDups.reverse do
    let all := s.reports.filter (·.2.1 == j)
    let heard := all.filter fun (i,_) => s.trusts i
    if heard.length < max 1 c.needs || c.most ≤ s.cases.length || (w.thing? j).isNone then continue
    let (hit,d) := odds dice (if c.guilty w j then c.finds else c.errs)
    dice := d
    let add (l : List (Id × Nat × Nat)) (i : Id) :=
      let (a,b) := ((l.find? (·.1 == i)).map (·.2)).getD (0,0)
      (i,if hit then a+1 else a,if hit then b else b+1) :: l.filter (·.1 != i)
    s := {reports := s.reports.filter (·.2.1 != j),cases := w.time :: s.cases,record := (all.map (·.1)).foldl add s.record}
    let reason := ((heard.getLast?).map (·.2.2.2)).getD ""
    out := if hit then out ++ #[.meter j "barred" (some ⟨c.bars,c.bars,0⟩),.event {kind := "punished",whom := some j,what := reason,amount := c.bars}] ++ (c.does w j).toArray
      else out.push (.event {kind := "cleared",whom := some j,what := reason})
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone then continue
    if let some m := t.meter? "barred" then
      out := if m.value ≤ w.tick then out ++ #[.meter i "barred" none,.event {kind := "freed",who := some i}] else out ++ #[.fill i "barred" (-w.tick),.mark {who := i,stat := "act",times := 0}]
  return (out,s)

/-- Computer reporters have the stat `reporter`, a chance. They report the one who did an event of `kinds` to them. Each `every` seconds somebody with the stat `spite`, a chance in a day of `day`
seconds, reports the one with the least liking below `hate`, guilty or not. Friends, with a liking above `friend`, join the report of another one with the chance `mob`. -/
structure Accuser where
  kinds : List String
  every : Float := 60
  day : Float := 86400
  hate : Float := -20
  friend : Float := 50
  mob : Float := 0

def accusers (c : Accuser) : Rule Unit := .of "accusers" fun w => Id.run do
  let mut out := #[]
  let mut dice := w.dice "accusers"
  let say (i j : Id) (why : String) : Change := .order {who := i,verb := "report",target := some j,what := why}
  for e in w.events do
    let (some a,some b) := (e.who,e.whom) | continue
    if c.kinds.contains e.kind then
      if (w.thing? b).any (0 < ·.base "reporter") then
        let (yes,d) := odds dice (w.stat b "reporter")
        dice := d
        if yes && a != b then out := out.push (say b a e.kind)
    else if e.kind == "reported" && 0 < c.mob then
      for h : i in [0:w.things.size] do
        let t := w.things[i]
        if t.gone || i == a || i == b || t.base "reporter" ≤ 0 || t.tie a "liking" < c.friend then continue
        let (yes,d) := odds dice c.mob
        dice := d
        if yes then out := out.push (say i b e.what)
  if due w c.every then
    for h : i in [0:w.things.size] do
      let t := w.things[i]
      if t.gone || t.base "spite" ≤ 0 then continue
      let worst := t.ties.foldl (init := (none : Option (Id × Float))) fun b (j,a,x) => if a == "liking" && x < c.hate && (w.thing? j).isSome && b.all (x < ·.2) then some (j,x) else b
      let (yes,d) := odds dice (1 - (1 - min 1 (w.stat i "spite")).pow (c.every/c.day))
      dice := d
      if let (true,some (j,_)) := (yes,worst) then out := out.push (say i j "spite")
  return out

end Gamelib.World.Rules.People
