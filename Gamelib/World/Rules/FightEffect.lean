import Gamelib.World.Rules.FightTool

/-! Effects with a time, as one rule for all games: a burn, a chill, a stun, a sleep, a curse, a blessing, a broken guard. An effect is data: factors for stats, and harm or help in regular pulses.

Anybody can ask for an effect by the event `inflict`. Hits of a kind, areas of a kind and an empty meter can give one too. The event `cure` ends one. The mark `has:NAME` tells everybody the
number of stacks. A new one of the same name adds a stack and starts the time again, but not the clock of the pulses.

Limits: effects run on the time of the world and not on the `pace` of the body, because an effect can stop this pace. A mark counts one tick after the effect came. -/

namespace Gamelib.World.Rules.Fight
open Blockout (Vec)

/-- An effect. Times are seconds, and a `time` of zero lasts until a cure. `most` is the greatest number of stacks. -/
structure Effect where
  name : String
  time : Float := 1
  most : Nat := 1
  /-- Changes of stats for each stack: the stat, the factor and the number that is added. -/
  mods : List (String × Float × Float) := []
  /-- Each `every` seconds each stack does `harm` of a `kind` and fills meters. The first time is `every` seconds after the start. -/
  every : Float := 1
  harm : Float := 0
  kind : String := ""
  fills : List (String × Float) := []
  /-- What a new effect gives at once, for example points of a shield. -/
  first : List (String × Float) := []
  /-- A firm body does not get it. -/
  soft : Bool := false
  /-- Hits of these kinds, areas of these kinds and the end of this meter give it. -/
  hits : List String := []
  areas : List String := []
  empty : Option String := none
  /-- Hits of these kinds end it, and `*` stands for all hits that did harm. -/
  broken : List String := []
  /-- It ends when the body has a support, at the earliest after this number of seconds. -/
  lands : Option Float := none
  /-- The effect that follows its end, and the effects that it takes away at its start. -/
  next : Option String := none
  /-- Kinds of shots that leave from the body when the time is over, but not after a cure: a bomb, a death mark. The body is their sender, so
  such a shot needs `friendly` to hurt its side. -/
  sends : List String := []
  /-- Meters around the body in which its end is dangerous. Others see this place as a threat. -/
  warns : Float := 0
  cures : List String := []
  deriving Repr, BEq, Inhabited

/-- The marks of somebody who can do nothing. A push still moves the body, because its legs do not brake. -/
def helpless : List (String × Float × Float) := [("act",0,0),("walk",0,0),("jump",0,0),("swim",0,0),("climb",0,0),("haste",0.1,0)]

/-- An effect on a thing. `by_` gave the last stack. -/
structure Running where
  whom : Id
  effect : Effect
  stacks : Nat := 1
  left : Float
  age : Float := 0
  by_ : Option Id := none
  deriving Repr, Inhabited

/-- The factor and the number that `n` stacks give to a stat. -/
private def piled (n : Nat) (times plus : Float) : Float × Float := (n.fold (fun _ _ k => k*times) 1,n.real*plus)

private structure Gift where
  whom : Id
  name : String
  by_ : Option Id
  time : Float := 0

/-- All reasons in this tick to give an effect. -/
private def reasons (effects : List Effect) (w : World) : Array Gift := Id.run do
  let mut out := #[]
  for e in w.events do
    if e.kind == "inflict" then
      if let some i := e.whom then out := out.push ⟨i,e.what,e.who,e.amount⟩
    else if e.kind == "empty" then
      if let some i := e.who then for f in effects do if f.empty == some e.what then out := out.push ⟨i,f.name,none,0⟩
  for h in w.hits do
    if h.kind != "" && 0 < h.amount then for f in effects do if f.hits.contains h.kind then out := out.push ⟨h.target,f.name,h.source,0⟩
  for f in effects do
    if f.areas.isEmpty then continue
    for a in w.areas do
      if f.areas.contains a.kind then
        for (i,t) in w.all do
          if !t.parts.isEmpty && (a.holds w.gravity w.time t.at_ || a.holds w.gravity w.time t.foot) then out := out.push ⟨i,f.name,none,0⟩
  return out

/-- Add a stack for each reason. -/
private def give (effects : List Effect) (w : World) (l : Array Running) (g : Gift) : Array Change × Array Running := Id.run do
  let some e := effects.find? (·.name == g.name) | return (#[],l)
  let some _ := w.thing? g.whom | return (#[],l)
  let part := w.stat g.whom s!"resist:{e.name}" 1
  if part ≤ 0 || e.soft && Fight.firm w g.whom then return (#[],l)
  let time := (if 0 < g.time then g.time else if e.time ≤ 0 then 1e18 else e.time)*part
  let here (r : Running) : Bool := r.whom == g.whom && r.effect.name == e.name
  let l := if e.cures.isEmpty then l else l.filter fun r => r.whom != g.whom || !e.cures.contains r.effect.name
  match l.findIdx? here with
  | some k => return (#[],l.modify k fun r => {r with stacks := min (max 1 e.most) (r.stacks+1),left := max r.left time,by_ := g.by_})
  | none => return ((e.first.toArray.map fun (m,x) => .fill g.whom m x).push (.event {kind := "effect",who := g.by_,whom := some g.whom,what := e.name}),
      l.push {whom := g.whom,effect := e,left := time,by_ := g.by_})

/-- The effect ends in this tick before its time. -/
private def stopped (w : World) (r : Running) : Bool :=
  (w.thing? r.whom).isNone || (w.events.any fun e => e.kind == "cure" && e.whom == some r.whom && e.what == r.effect.name) ||
  (!r.effect.broken.isEmpty && w.hits.any fun h => h.target == r.whom && 0 < h.amount && r.effect.broken.any fun k => k == "*" || k == h.kind) ||
  r.effect.lands.any fun s => s ≤ r.age && (w.thing? r.whom).any (·.support.isSome)

/-- All effects with a time. They begin by the event `inflict`, by a hit, in an area or with an empty meter. `floors`
lists stats with the least factor that all effects together can give, for example a slow. A factor of zero still counts. -/
def effects (list : List Effect) (floors : List (String × Float) := []) : Rule (Array Running) := .keep "effects" (fun _ => #[]) fun w l => Id.run do
  let mut out : Array Change := #[]
  let mut l := l
  for g in reasons list w do
    let (c,m) := give list w l g
    out := out ++ c
    l := m
  -- Burning ground is a threat that everybody sees.
  for e in list do
    if 0 < e.harm && !e.areas.isEmpty then
      for a in w.areas do
        if e.areas.contains a.kind then out := out.push (.threat {at_ := a.at_,radius := max a.size.x a.size.y/2,kind := e.name,amount := e.harm})
  let mut going := #[]
  for r in l do
    let e := r.effect
    -- A hit gives an effect and can break an older one in the same tick, but not the new one.
    if (0 < r.age && stopped w r) || r.left ≤ 1e-9 then
      if r.left ≤ 1e-9 then
        if let some t := w.thing? r.whom then for s in e.sends do out := out.push (.order {who := r.whom,verb := "launch",what := s,aim := t.frame.ex,target := some r.whom,amount := 1})
      if let some n := e.next then if (w.thing? r.whom).isSome then out := out.push (.event {kind := "inflict",who := r.by_,whom := some r.whom,what := n})
      continue
    out := out.push (.mark {who := r.whom,stat := s!"has:{e.name}",plus := r.stacks.real})
    for (s,times,plus) in e.mods do
      let (k,p) := piled r.stacks times plus
      out := out.push (.mark {who := r.whom,stat := s,times := k,plus := p})
    if 0 < e.warns then
      if let some t := w.thing? r.whom then out := out.push (.threat {at_ := t.at_,velocity := t.velocity,radius := e.warns,due := r.left,source := r.by_,kind := e.name})
    let age := r.age + w.tick
    if (r.age/e.every + 1e-6).floor < (age/e.every + 1e-6).floor then
      if e.harm != 0 then out := out.push (.hit {source := r.by_,target := r.whom,amount := e.harm*r.stacks.real,kind := e.kind,at_ := ((w.thing? r.whom).map (·.at_)).getD {}})
      for (m,x) in e.fills do out := out.push (.fill r.whom m (x*r.stacks.real))
    going := going.push {r with age,left := r.left - w.tick}
  for (stat,least) in floors do
    for i in (going.map (·.whom)).toList.eraseDups do
      let k := going.foldl (fun k r => if r.whom != i then k else r.effect.mods.foldl (fun k (s,times,_) => if s == stat then k*(piled r.stacks times 0).1 else k) k) 1
      if 0 < k && k < least then out := out.push (.mark {who := i,stat,times := least/k})
  return (out,going)

end Gamelib.World.Rules.Fight
