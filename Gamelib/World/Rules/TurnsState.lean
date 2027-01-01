import Gamelib.World.Rules.TurnsText

/-! States and reactions as data: poison, a stance, a form, a stage of attack, a passive trait, a trap on the table or a ready shot.

A state is a meter of its bearer with the same name. Its value is the number of turns, stacks or stages that are left, and a state at 0 does nothing. So each rule can give and take a state by an
ordinary change, and a thing without the meter is safe from a plain `fill`. What the state does is data here. A state can lie on a person, a ship, the head of a side or the ground of a place.

Times and factors are numbers of a text, so a stage of attack is a state whose factor reads its own level. States do not know each other. -/

namespace Gamelib.World.Rules.Turns
open Text
open Lab (Dice)

/-- What a meter means as a state. In all texts `this`, `it` and the target are the bearer, and `user` is the thing that gave the state, or the bearer.
* `stats`: changes of stats while the state lasts, as factor and as summand.
* `on`: the event that counts the state, such as `turn`, `turned` or `round`. `second` counts the time of the bearer. Empty means that it does not count.
* `falls`: how much each count takes away. `pulse` happens at each count, and `ends` when the state has reached 0.
* `group`: of two states of a group, only the one with the greater value stays.
* `tags`: words for the event `cleanse`, for example `bad`. It takes all states with the word `what` from the thing `whom`, and an empty word stands for all states. Send it with `Act.event`.
  A thing with the stat `free:TAG` above 0 loses each state with this tag before it works.
* `bound`: the state ends when the thing that gave it is out of play. -/
structure State where
  name : String
  stats : List (String × Num × Num) := []
  on : String := "turned"
  falls : Num := 1
  pulse : List Act := []
  ends : List Act := []
  group : String := ""
  tags : List String := []
  bound : Bool := false
  deriving Inhabited

/-- Whose event starts a reaction: the one who did it, the one to whom it was done, or anybody's. -/
inductive Role where | who | whom | any deriving Repr, BEq, DecidableEq, Inhabited

/-- Something that happens by itself after an event.
* `on`: the kind of the event, for example `hit`, `used`, `turn`, `moved`, `empty` or `arrived`. `tick` stands for each tick without an event.
* `bearer`: which things have the reaction. `it` is the bearer. `if_` is a condition about the event.
* The stat `blank` of the bearer above 0 stops its reactions, but not those with `firm`. The stat `blank:NAME` stops the reactions with this name.
* In the text, `this` is the bearer and `user` is the bearer too, or the owner if the bearer is a card in a zone. The target is the other thing of the event. A reaction to a hit that hits back
  can go on for ever. Give its hit a kind of its own and ask for it with `Test.says`. -/
structure Reaction where
  name : String := ""
  on : String
  does : List Act
  role : Role := .who
  bearer : Test := .yes
  if_ : Test := .yes
  firm : Bool := false
  deriving Inhabited

/-- Stats that grow with a level. `good` names the level, as a good such as in `grades`, or as a stat. Each row lists some levels with the value of a stat there. Between two of them the value lies
on a straight line, and outside of them it stays. The name `most:METER` stands for the greatest value of a meter. -/
structure Growth where
  of : Test := .yes
  good : String := "level"
  rows : List (String × List (Float × Float))
  deriving Inhabited

/-- The value at a level. The levels of the list go up. -/
def Growth.at_ : List (Float × Float) → Float → Float
  | [],_ => 0
  | [(_,y)],_ => y
  | (a,y) :: (b,z) :: l,x => if x ≤ a then y else if x < b then y + (z-y)*(x-a)/(b-a) else Growth.at_ ((b,z) :: l) x

/-- Set the stats of each level. At the first level that the rule sees, the values of the table come in place of the own ones. Later only the difference between two levels comes on top, so a change
by a text or by equipment stays. The stat `grown:GOOD` remembers the level. A thing that is a copy waits until it is itself again. -/
def growth (l : List Growth) : Rule Unit := .of "growth" fun w => Id.run do
  let mut out : Array Change := #[]
  for (t,i) in w.things.zipIdx do
    if t.gone || (t.fact? "own").any (· != "") then continue
    for g in l do
      let now := (t.count g.good).real + t.base g.good
      let old := t.base s!"grown:{g.good}"
      if now == old || now ≤ 0 || !g.of.ok w {user := i} then continue
      out := out.push (.stat i s!"grown:{g.good}" (some now))
      for (k,row) in g.rows do
        let x := Growth.at_ row now
        let more := x - Growth.at_ row old
        if k.startsWith "most:" then
          let m := (k.drop 5).toString
          match t.meter? m with
          | some o => out := out.push (.meter i m (some (if old == 0 then ⟨x,x,o.least⟩ else
              let most := max o.least (o.most + more)
              ⟨max o.least (min most (o.value + if 0 < o.value then more else 0)),most,o.least⟩)))
          | none => out := out.push (.meter i m (some ⟨x,x,0⟩))
        else out := out.push (.stat i k (some (if old == 0 then x else t.base k + more)))
  return out

/-- States work as long as their meter is not empty. -/
def states (l : List State) : Rule Unit := .of "states" fun w => Id.run do
  let mut out : Array Change := #[]
  let mut dice := w.dice "states"
  let counted := w.events.filter fun e => l.any (·.on == e.kind)
  for (t,i) in w.things.zipIdx do
    if t.gone || t.meters.isEmpty then continue
    for s in l do
      let some m := t.meter? s.name | continue
      let user := ((t.ties.find? fun (_,a,x) => a == s.name && 0 < x).map (·.1)).getD i
      let c : Ctx := {user,this := i,name := s.name,targets := [i],it := i,at_ := t.at_,given := m.value}
      if m.value == 0 then
        if !s.ends.isEmpty then
          if let some e := w.events.find? fun e => e.kind == "empty" && e.who == some i && e.what == s.name then
            let (x,d) := perform w {c with event := some e} s.ends dice
            dice := d
            out := out ++ x
        continue
      let cleansed := w.events.any fun e => e.kind == "cleanse" && e.whom == some i && (e.what == "" || s.tags.contains e.what)
      let free := s.tags.any fun g => 0 < w.stat i s!"free:{g}"
      if cleansed || free || s.bound && (w.thing? user).all (!inPlay ·) then
        out := out.push (.meter i s.name none)
        continue
      if s.group != "" && l.any fun r => r.group == s.group && r.name != s.name && (m.value < t.level r.name || m.value == t.level r.name && r.name < s.name) then
        out := out.push (.fill i s.name (-m.value))
        continue
      for (k,times,plus) in s.stats do
        let times := ((times.get w {c with mean := true}).run default).1
        let plus := ((plus.get w {c with mean := true}).run default).1
        if times != 1 || plus != 0 then out := out.push (.mark {who := i,stat := k,times,plus})
      let falls := ((s.falls.get w {c with mean := true}).run default).1
      let dt := w.tick*w.pace i
      if s.on == "second" && falls != 0 then out := out.push (.fill i s.name (-falls*dt))
      -- A count for each full second of the world that passes.
      let n : Nat := if s.on == "second" then (if (w.time + 1e-9).floor != (w.time + dt + 1e-9).floor then 1 else 0)
        else if counted.isEmpty then 0 else counted.countP fun e => e.kind == s.on && (e.who == some i || e.who.any fun x => 0 < ((w.thing? x).map (·.tie i "seat")).getD 0 || 0 < t.tie x "seat")
      for _ in [0:n] do
        let (x,d) := perform w c s.pulse dice
        dice := d
        out := out ++ x
        if s.on != "second" && falls != 0 then
          -- A stage below 0 rises back to 0.
          out := out.push (.fill i s.name (if 0 < m.value then -min falls m.value else min falls (-m.value)))
  return out

/-- Reactions to events. -/
def reactions (l : List Reaction) : Rule Unit := .of "reactions" fun w => Id.run do
  let mut out : Array Change := #[]
  let mut dice := w.dice "reactions"
  let ticks := if l.any (·.on == "tick") then #[{kind := "tick"}] else #[]
  for e in w.events ++ ticks do
    for r in l do
      if r.on != e.kind then continue
      let all : Array Id := match r.role with
        | .who => e.who.toArray
        | .whom => e.whom.toArray
        | .any => Array.range w.things.size
      for i in all do
        let some t := w.thing? i | continue
        let user := if (t.fact? "zone").isSome && t.parts.isEmpty then (ownerOf t).getD i else i
        let other := if r.role == .who || e.whom == some i then (if e.whom == some i && r.role != .who then e.who else e.whom) else e.who
        if !r.firm && 0 < w.stat i "blank" || r.name != "" && 0 < w.stat i s!"blank:{r.name}" then continue
        let c : Ctx := {user,this := i,name := if r.name == "" then r.on else r.name,targets := other.toList,event := some e,given := e.amount,at_ := e.at_,it := i}
        if !r.bearer.ok w c || !r.if_.ok w c then continue
        let (x,d) := perform w c r.does dice
        dice := d
        out := out ++ x
  return out

end Gamelib.World.Rules.Turns
