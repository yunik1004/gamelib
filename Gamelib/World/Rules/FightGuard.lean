import Gamelib.World.Rules.FightTool

/-! Three ways to meet an attack: a guard that is held, a parry with a short window, and a dodge with a safe time. Each way is a rule of its own, and a game takes the ones that it needs.

The rules only set marks: `guard`, `parry` and `immune`. The law of hits reads them for every harm that has an `origin`, whichever rule does it. What a defender gets for it comes from the
events `guarded`, `parried` and `evaded`.

Limits: harm without an origin, such as a fire around the body, goes through a guard. -/

namespace Gamelib.World.Rules.Fight
open Blockout (Vec)

private def ask (who : Id) (whom : Option Id) (l : List (String × Float)) : Array Change :=
  l.toArray.map fun (n,s) => .event {kind := "inflict",who := some who,whom,what := n,amount := s}

private def pay (w : World) (i : Id) (cost : List (String × Float)) : Option (Array Change) :=
  if cost.any fun (m,x) => (w.thing? i).all (·.level m < x) then none else some (cost.toArray.map fun (m,x) => .fill i m (-x))

/-- A guard. `part` of each hit from the front stops. Who guards walks with the factor `walk`. Each stopped point of harm takes `price` from the meter `meter`, and when it is empty the guard gives way
until the meter has `least` again. `needs` is a stat such as `shield`. The text of the order names the kind of guard. -/
structure Guard where
  part : Float := 0.8
  walk : Float := 0.3
  meter : String := ""
  price : Float := 1
  least : Float := 1
  needs : Option String := none
  deriving Repr, BEq, Inhabited

/-- The order `guard` holds the guard for one tick and turns to `aim`. -/
def guards (g : Guard := {}) : Rule (Array Id) := .keep "guards" (fun _ => #[]) fun w broken => Id.run do
  let mut out := #[]
  let level (i : Id) : Float := ((w.thing? i).map (·.level g.meter)).getD 0
  let has (i : Id) : Bool := g.meter != "" && (w.thing? i).any fun t => (t.meter? g.meter).isSome
  let broken := (broken.filter fun i => level i < g.least) ++ w.events.filterMap fun e => if e.kind == "empty" && e.what == g.meter then e.who else none
  for o in w.orders do
    if o.verb != "guard" || !able w o.who || busy w o.who || broken.contains o.who || !(g.needs.all fun n => 0 < w.stat o.who n) then continue
    out := out ++ #[.mark {who := o.who,stat := "guard",plus := g.part},.mark {who := o.who,stat := "walk",times := g.walk}]
    if o.what != "" then out := out.push (.mark {who := o.who,stat := s!"guard:{o.what}",plus := 1})
    out := out ++ turned w o.who o.aim
  for e in w.events do
    if e.kind == "guarded" then if let some i := e.whom then if has i then out := out.push (.fill i g.meter (-(e.amount*g.price)))
  return (out,broken)

/-- A parry. It is open from `first` to `last` seconds after its start and takes `time` seconds. Success gives meters and effects to the defender and effects to an attacker within `reach`
meters, and the defender is free at once. -/
structure Parry where
  first : Float := 0
  last : Float := 0.15
  time : Float := 0.5
  reach : Float := 3
  cost : List (String × Float) := []
  gains : List (String × Float) := []
  own : List (String × Float) := []
  gives : List (String × Float) := []
  needs : Option String := none
  deriving Repr, BEq, Inhabited

/-- The order `parry` turns back blows from the front for a short time. -/
def parries (p : Parry := {}) : Rule (Array (Id × Float)) := .keep "parries" (fun _ => #[]) fun w l => Id.run do
  let mut out := #[]
  let mut l := l
  for e in w.events do
    if e.kind != "parried" then continue
    let some i := e.whom | continue
    l := l.filter (·.1 != i)
    for (m,x) in p.gains do out := out.push (.fill i m x)
    out := out ++ ask i (some i) p.own
    if let some (a,d) := e.who.bind fun k => (w.thing? k).bind fun a => (w.thing? i).map fun d => (a,d) then
      if (a.at_ - d.at_).length ≤ p.reach + a.reach + d.reach then out := out ++ ask i e.who p.gives
  for o in w.orders do
    if o.verb != "parry" || l.any (·.1 == o.who) || !able w o.who || busy w o.who || !(p.needs.all fun n => 0 < w.stat o.who n) then continue
    if let some c := pay w o.who p.cost then
      l := l.push (o.who,0)
      out := out ++ c
      out := out ++ turned w o.who o.aim
  let mut going := #[]
  for (i,age) in l do
    if (w.thing? i).isNone || w.stat i "act" 1 ≤ 0 || p.time ≤ age then continue
    out := out ++ #[.mark {who := i,stat := "busy",plus := 1},.mark {who := i,stat := "walk",times := 0}]
    if p.first ≤ age && age < p.last then out := out.push (.mark {who := i,stat := "parry",plus := 1})
    going := going.push (i,age + w.tick*w.pace i)
  return (out,going)

/-- A dodge moves the body `way` meters in `time` seconds. Nothing hits it from `first` to `last`. It has `charges`, and each one comes back `rest` seconds after its use. An attack that
misses it before the age `late` gives meters and effects to the defender, and effects to all enemies within `reach` meters, for example a slow time. `air` allows a dodge without a support.
-/
structure Dodge where
  way : Float := 3
  time : Float := 0.3
  first : Float := 0
  last : Float := 0.25
  charges : Nat := 1
  rest : Float := 0.5
  air : Bool := false
  cost : List (String × Float) := []
  late : Float := 0
  gains : List (String × Float) := []
  own : List (String × Float) := []
  gives : List (String × Float) := []
  reach : Float := 10
  needs : Option String := none
  deriving Repr, BEq, Inhabited

/-- Who dodges with which age and direction, and when the charges come back. -/
structure Dodges where
  going : Array (Id × Float × Vec) := #[]
  spent : Array (Id × Float) := #[]
  deriving Repr, Inhabited

/-- The order `dodge` moves the body along the aim, with a time in which blows and shots miss it. -/
def dodges (d : Dodge := {}) : Rule Dodges := .keep "dodges" (fun _ => {}) fun w s => Id.run do
  let mut out := #[]
  let mut going := s.going
  let mut spent := s.spent.filter (w.time < ·.2)
  for e in w.events do
    if e.kind != "evaded" then continue
    let some i := e.whom | continue
    -- One dodge has at most one reward: the age jumps over the window.
    let some k := going.findIdx? fun (j,age,_) => j == i && age < d.late | continue
    going := going.modify k fun (j,age,v) => (j,max age d.late,v)
    out := out.push (.event {kind := "saved",who := some i,whom := e.who,at_ := e.at_})
    for (m,x) in d.gains do out := out.push (.fill i m x)
    out := out ++ ask i (some i) d.own
    if !d.gives.isEmpty then
      for (j,t) in w.all do if w.hostile i j && (t.at_ - e.at_).length ≤ d.reach then out := out ++ ask i (some j) d.gives
  for o in w.orders do
    let i := o.who
    if o.verb != "dodge" || going.any (·.1 == i) || d.charges ≤ spent.countP (·.1 == i) || !able w i || busy w i || !(d.needs.all fun n => 0 < w.stat i n) then continue
    let some t := w.thing? i | continue
    if t.support.isNone && !d.air || t.on.isSome then continue
    if let some c := pay w i d.cost then
      let up := over w t
      let way := (level up o.aim).unitOr (-t.frame.ex)
      let ground : Vec := (t.support.map (·.velocity)).getD {}
      going := going.push (i,0,way)
      spent := spent.push (i,w.time + d.time + d.rest)
      out := out ++ c ++ #[.event {kind := "dodge",who := some i,at_ := t.at_},.kick i (way.scale (d.way/d.time) + level up (ground - t.velocity))]
  let mut next := #[]
  for (i,age,way) in going do
    let some t := w.thing? i | continue
    if d.time ≤ age then
      out := out.push (.kick i (-(way.scale (max 0 (way.dot (t.velocity - ((t.support.map (·.velocity)).getD {})))*0.8))))
      continue
    out := out ++ #[.mark {who := i,stat := "busy",plus := 1},.mark {who := i,stat := "haste",times := 0}]
    if d.first ≤ age && age < d.last then out := out.push (.mark {who := i,stat := "immune",plus := 1})
    next := next.push (i,age + w.tick*w.pace i,way)
  return (out,{going := next,spent})

end Gamelib.World.Rules.Fight
