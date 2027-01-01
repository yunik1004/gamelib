import Gamelib.World.Rules.FightTool

/-! Waves, births and spoils: who comes, when, and what stays behind. A wave is a list of groups of any things, and nothing else in the rules knows that a thing came with a wave.

Limits: an entry is not tested for free ground. Pieces of a thing belong to its wave. -/

namespace Gamelib.World.Rules.Fight
open Blockout (Vec)

/-- Where the things of a group appear. Lengths are meters. -/
inductive Entrance where
  /-- At these places, one after the other. -/
  | places (l : List Vec)
  /-- In the areas of this kind, at a random place on their floor. -/
  | inside (area : String)
  /-- On a circle around the nearest living thing of this side, at a random angle. -/
  | around (side : String) (distance : Float)
  deriving Repr, Inhabited

/-- `count` copies of `thing`, `after` seconds after the start of the wave and then each `every` seconds `pack` copies. No copy comes while `cap` things of this group live. `scatter` moves
each one by up to so many meters. -/
structure Group where
  thing : Thing
  count : Nat := 1
  entry : Entrance
  after : Float := 0
  every : Float := 1
  pack : Nat := 1
  cap : Nat := 1000000
  scatter : Float := 0
  deriving Repr, Inhabited

/-- A wave starts `pause` seconds after its turn has come: all groups before it have sent everybody, and at most `left` of them live. With `time` it comes at the latest so many seconds after the
one before. -/
structure Raid where
  groups : List Group
  pause : Float := 3
  left : Nat := 0
  time : Option Float := none
  /-- Goods for the thing that stands for a side, after the wave: the side, the good and the number. `early` pays for each second by which an order brings the wave earlier. -/
  pays : List (String × String × Nat) := []
  early : List (String × String × Float) := []
  deriving Repr, Inhabited

private def income (w : World) (l : List (String × String × Nat)) : Array Change :=
  l.toArray.filterMap fun (side,g,n) => if n == 0 then none else (w.head? side).map fun i => .deal [⟨none,some i,g,n⟩]

/-- The state of the waves. `sent` counts for each group of the running wave. -/
structure Waves where
  wave : Nat := 0
  /-- The time at which the wave starts, if it is known. -/
  starts : Option Float := none
  running : Bool := false
  sent : Array Nat := #[]
  last : Float := 0
  ended : Bool := false
  deriving Repr, Inhabited

/-- The same thing with its meters full at `health` times their size, and its blows `power` times as strong. -/
def _root_.Gamelib.World.Thing.grown (t : Thing) (health power : Float) : Thing :=
  {t with meters := t.meters.map fun (n,m) => (n,{m with value := m.value*health,most := m.most*health}),stats := ("power",t.base "power" 1*power) :: t.stats.filter (·.1 != "power")}

private def spot (w : World) (g : Group) (k : Nat) (d : Lab.Dice) : Option Vec × Lab.Dice := Id.run do
  let (a,d) := d.roll 10001
  let (b,d) := d.roll 10001
  let u : Float := a.real/10000
  let v : Float := b.real/10000
  let jitter : Vec := ⟨(2*u-1)*g.scatter,(2*v-1)*g.scatter,0⟩
  match g.entry with
  | .places l => return (if l.isEmpty then none else l[k % l.length]?.map (· + jitter),d)
  | .inside kind =>
    let l := w.areas.filter (·.kind == kind)
    let (n,d) := d.roll (max 1 l.size)
    return (l[n]?.map fun a => a.at_ + ⟨(u-0.5)*a.size.x,(v-0.5)*a.size.y,g.thing.reach + g.thing.legs - a.size.z/2⟩,d)
  | .around side far =>
    let all := w.all.filter fun (_,t) => t.side == side && !t.parts.isEmpty
    let (n,d) := d.roll (max 1 all.size)
    return (all[n]?.map fun (_,t) => t.at_ + (Vec.heading (360*u)).scale far,d)

/-- The waves from a function, so a list `(l[·]?)` and an endless row work alike. Each thing that comes has the fact `wave` with the numbers of its wave and its group. The order `call` lets
the next wave come at once. The events `wave` and `cleared` tell about the start and the end of each one. The state of the rule is not needed by others. -/
def waves (list : Nat → Option Raid) (name : String := "waves") : Rule Waves := .keep name (fun _ => {}) fun w s => Id.run do
  if s.ended then return (#[],s)
  let some v := list s.wave | return (#[],{s with ended := true})
  let key (k : Nat) (g : Nat) : String := s!"{name} {k} {g}"
  let alive := w.things.filterMap fun t => if t.gone then none else (t.fact? "wave").filter (·.startsWith name)
  let mut s := s
  let mut out := #[]
  if !s.running then
    let start := match s.starts with
      | some t => t
      | none => w.time + v.pause
    s := {s with starts := some start}
    let called := w.orders.any (·.verb == "call")
    if start ≤ w.time + 1e-9 || called then
      if called && w.time < start then out := out ++ income w (v.early.map fun (a,g,x) => (a,g,(x*(start - w.time)).toUInt64.toNat))
      out := out.push (.event {kind := "wave",amount := s.wave.real,what := name})
      s := {s with running := true,sent := (v.groups.map fun _ => 0).toArray,last := w.time}
    else return (out,s)
  let mut d := w.dice name
  let mut k := 0
  let age := w.time - s.last
  for g in v.groups do
    let n := s.sent.getD k 0
    if n < g.count && g.after + (n/max 1 g.pack : Nat).real*g.every ≤ age + 1e-9 then
      let live := alive.countP (· == key s.wave k)
      let pack := min (min (max 1 g.pack) (g.count - n)) (g.cap - live)
      for i in [0:pack] do
        let (p,e) := spot w g (n+i) d
        d := e
        if let some p := p then
          let t := g.thing
          out := out.push (.spawn {t with name := s!"{t.name} {s.wave+1}.{k+1}.{n+i+1}",frame := {t.frame with at_ := p},facts := ("wave",key s.wave k) :: t.facts})
      s := {s with sent := s.sent.modify k (· + pack)}
    k := k+1
  let all := (v.groups.zipIdx.all fun (g,k) => g.count ≤ s.sent.getD k 0) && out.all fun c => !(c matches .spawn _)
  let next := list (s.wave+1)
  let ready := all && alive.size ≤ (next.map (·.left)).getD 0
  let late := all && (next.bind (·.time)).any (· ≤ age)
  if ready || late then
    out := out.push (.event {kind := "cleared",amount := s.wave.real,what := name}) ++ income w v.pays
    s := {wave := s.wave+1,ended := next.isNone}
  return (out,s)

/-- What a thing of a kind leaves when its meter is empty. `births` come out of it. `goods` go to the killer with a chance from 0 to 1, or lie on the ground as a thing with the stat `pile`.
`heals` fills meters of the killer. An empty `kind` stands for all things. -/
structure Spoil where
  kind : String := ""
  births : List (Thing × Nat) := []
  goods : List (String × Nat × Float) := []
  lies : Bool := false
  heals : List (String × Float) := []
  deriving Repr, Inhabited

/-- Who did the last harm to a thing in the last tick. -/
def killer? (w : World) (i : Id) : Option Id := (w.hits.toList.reverse.find? fun h => h.target == i && 0 < h.amount).bind (·.source)

/-- Each stat `bounty:GOOD` of a victim goes to the killer. The event `slain` tells who it was. The last enemy
who struck or threw the victim in `credit` seconds counts, so a push into a fire, a storm or a wall is a kill too. -/
def spoils (list : List Spoil := []) (meter : String := "health") (credit : Float := 3) : Rule (Array (Id × Id × Float)) := .keep "spoils" (fun _ => #[]) fun w last => Id.run do
  let mut out := #[]
  let mut last := last.filter (w.time < ·.2.2)
  for e in w.events do
    if e.kind == "hit" || e.kind == "thrown" then
      if let some (i,j) := e.whom.bind fun i => e.who.map (i,·) then if w.hostile i j then last := (last.filter (·.1 != i)).push (i,j,w.time + credit)
  let mut d := w.dice "spoils"
  for e in w.events do
    if e.kind != "empty" || e.what != meter then continue
    let some i := e.who | continue
    let some t := w.thing? i | continue
    let who := ((last.find? (·.1 == i)).map (·.2.1)).orElse fun _ => killer? w i
    let taker := who.filter fun k => (w.thing? k).isSome
    if let some k := who then out := out.push (.event {kind := "slain",who := some k,whom := some i,at_ := t.at_,what := t.kind})
    for (s,n) in t.stats do
      if s.startsWith "bounty:" then if let some k := taker then
        out := out.push (.deal [⟨none,some k,(s.drop 7).toString,n.toUInt64.toNat⟩])
    for p in list do
      if p.kind != "" && p.kind != t.kind then continue
      for (u,n) in p.births do
        for k in [0:n] do
          let side := (Vec.heading (360*k.real/n.real)).scale (if n ≤ 1 then 0 else t.reach + u.reach)
          let facts := u.facts ++ t.facts.filter (·.1 == "wave")
          out := out.push (.spawn {u with name := s!"{u.name} of {t.name} {k+1}",side := if u.side == "" then t.side else u.side,frame := {u.frame with at_ := t.at_ + side},facts})
      let mut lot := []
      for (g,n,c) in p.goods do
        let (yes,e) := Fight.chance c d
        d := e
        if yes then lot := (g,n) :: lot
      if let some k := taker then for (m,x) in p.heals do out := out.push (.fill k m x)
      if lot.isEmpty then continue
      if p.lies then
        let box : Part := {shape := .box ⟨0.3,0.3,0.2⟩}
        out := out.push (.spawn {name := s!"spoils of {t.name}",kind := "pile",solid := true,mass := 1,parts := #[box],frame := {at_ := t.at_},goods := lot,stats := [("pile",1)]})
      else if let some k := taker then out := out.push (.deal (lot.map fun (g,n) => ⟨none,some k,g,n⟩))
  return (out,last)

/-- A thing with the stat `returns` comes back at its first place so many seconds after it has left the world, with full meters and all that it held. It gets a new number, so ties to it end. The
stat `returns:GOOD` adds seconds for each unit of a good, for example for its level. Event: `returned`. -/
def comebacks : Rule Unit := .of "comebacks" fun w => w.events.flatMap fun e => match (if e.kind == "gone" then e.who.bind (w.things[·]?) else none) with
  | none => #[]
  | some t => if t.base "returns" ≤ 0 then #[] else
    let more := t.stats.foldl (fun s (k,x) => if k.startsWith "returns:" then s + x*(t.count (k.drop 8).toString).real else s) 0
    let new : Thing := {t with gone := false,frame := t.start,velocity := {},spin := {},on := none,support := none,meters := t.meters.map fun (n,m) => (n,{m with value := m.most})}
    #[.later (t.base "returns" + more) (.spawn new),.later (t.base "returns" + more) (.event {kind := "returned",at_ := t.start.at_,what := t.name})]

end Gamelib.World.Rules.Fight
