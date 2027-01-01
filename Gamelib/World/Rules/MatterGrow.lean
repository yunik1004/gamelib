import Gamelib.World.Rules.MatterGoods

/-! Plants and animals that grow, need care, give a harvest again and again, and spread. -/

namespace Gamelib.World.Matter
open Blockout (Vec Frame)

/-- One kind that grows. The fact `grows` of a thing names its kind, and its meter `growth` counts seconds of good growth up to its harvest.
* `needs` lists meters with the least level and with what one second of growth takes from them, for example `wet` or `light`.
Growth stops while one is too low, and after `patience` seconds without growth the thing dies. Zero means never.
* `eats` lists goods that the thing takes from its own bag when a meter has room for it or is too low for the growth: the good, the meter and the amount. So somebody feeds it with the order `give`.
* `seconds` leads to the first harvest `gives`, and `again` to each next one. Without `again` the harvest ends the thing. `most` limits the number of harvests.
* `bonus` is the part of the harvest that a full meter `mood` adds. Care fills this meter.
* `when_` is a fact of the thing with the stat `day` and the values that allow growth, for example `season`. With `dies` the thing dies at another value.
* `stages` gives bodies for parts of the growth, in rising order. `spreads` is the mean time in seconds after which a ripe thing makes a young one, up to `far` meters away, if fewer than `crowd` of
its kind are there. With
`pair` another ripe one must be there. -/
structure Grower where
  name : String
  seconds : Float
  needs : List (String × Float × Float) := []
  eats : List (String × String × Float) := []
  patience : Float := 0
  gives : List (String × Nat) := []
  again : Option Float := none
  most : Nat := 0
  bonus : Float := 0
  when_ : Option (String × List String) := none
  dies : Bool := false
  stages : List (Float × Array Part) := []
  spreads : Float := 0
  far : Float := 3
  crowd : Nat := 6
  pair : Bool := false
  deriving Repr, Inhabited

def ripe (t : Thing) : Bool := (t.meter? "growth").any fun m => m.most - 1e-6 ≤ m.value

/-- The order `reap` takes the harvest of `target`, and `work` at `target` is care: it fills the meter `mood` by `care` in a second.
The event `ripe` tells that a harvest is ready, and `reaped` who took it.
The harvest goes into the bag as far as it fits, and nobody can reap with a full bag. Without care `mood` falls by `forgets` in a second. -/
def grow (kinds : List Grower) (goods : List Good := []) (reach : Float := 1) (care : Float := 0.1) (forgets : Float := 0) : Rule Unit := .of "grow" fun w => Id.run do
  let mut out : Array Change := #[]
  let clock := w.things.find? fun t => !t.gone && 0 < t.base "day"
  let mut taken : List Id := []
  for o in acts w do
    if o.verb != "reap" && o.verb != "work" then continue
    let (some i,some t) := (o.target,w.thing? o.who) | continue
    let some u := w.thing? i | continue
    let some g := kinds.find? fun g => u.fact? "grows" == some g.name | continue
    if !reaches w o.who i reach then continue
    let mood := match u.meter? "mood" with | some m => (m.value - m.least)/max 1e-9 (m.most - m.least) | none => 0
    if o.verb == "work" then out := out.push (.fill i "mood" (care*w.tick*w.pace o.who)) else
    if !ripe u || taken.contains i then continue
    let gifts := g.gives.filterMap fun (x,n) => let n := min (whole (n.real*(1 + g.bonus*mood) + 1e-6)) (fits goods w o.who x); if 0 < n then some (Gift.mk none (some o.who) x n) else none
    if gifts.isEmpty && !g.gives.isEmpty then
      out := out.push (.event {kind := "refused",who := some o.who,whom := some i,at_ := t.at_,what := "reap"})
      continue
    taken := i :: taken
    let count := u.level "harvests" + 1
    let on := g.again.filter fun _ => g.most = 0 || count < g.most.real
    let rest : Array Change := match on with
      | some s => #[.meter i "growth" (some ⟨0,s,0⟩),.meter i "harvests" (some ⟨count,1e9,0⟩)]
      | none => #[.remove i]
    out := out ++ #[.deal gifts,.event {kind := "reaped",who := some o.who,whom := some i,at_ := u.at_,what := g.name}] ++ rest
  let mut dice := w.dice "grow"
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.facts.isEmpty || taken.contains i then continue
    let some name := t.fact? "grows" | continue
    let some g := kinds.find? (·.name == name) | continue
    let some m := t.meter? "growth" | do
      out := out.push (.meter i "growth" (some ⟨0,max 1e-3 g.seconds,0⟩))
      continue
    let dt := w.tick*w.pace i
    for (good,meter,x) in g.eats do
      if let some n := t.meter? meter then
        if 0 < t.count good && (n.value + x ≤ n.most || n.value ≤ n.least || g.needs.any fun (k,least,_) => k == meter && n.value < least)
            then out := out.push (.pay [⟨some i,none,good,1⟩] #[.fill i meter x])
    let season := match g.when_,clock with
      | some (f,l),some c => l.contains ((c.fact? f).getD "")
      | _,_ => true
    let die : Array Change := #[.event {kind := "withered",who := some i,at_ := t.at_,what := g.name},.remove i]
    if g.dies && !season then
      out := out ++ die
      continue
    let good := season && g.needs.all fun (k,least,_) => match t.meter? k with | some n => least ≤ n.value && n.least < n.value + 1e-12 | none => false
    if forgets != 0 then out := out.push (.fill i "mood" (-forgets*dt))
    if !good then
      if 0 < g.patience then
        let dry := (t.meter? "dry").getD ⟨0,g.patience,0⟩
        if g.patience ≤ dry.value + dt then out := out ++ die else out := out.push (.meter i "dry" (some {dry with value := dry.value + dt}))
      continue
    if 0 < t.level "dry" then out := out.push (.meter i "dry" none)
    for (k,_,x) in g.needs do if x != 0 then out := out.push (.fill i k (-x*dt))
    if !ripe t then
      out := out.push (.fill i "growth" dt)
      if m.most ≤ m.value + dt + 1e-6 then out := out.push (.event {kind := "ripe",who := some i,at_ := t.at_,what := g.name})
      if t.level "harvests" == 0 then
        if let some (_,body) := g.stages.find? fun (x,_) => m.value < x*m.most && x*m.most ≤ m.value + dt then out := out.push (.parts i body)
    else if 0 < g.spreads then
      let (x,d) := dice.roll 1000000
      let (a,d) := d.roll 360
      let (b,d) := d.roll 1000
      dice := d
      if g.spreads*x.real < 1e6*dt then
        let near := w.things.zipIdx.filter fun (u,j) => j != i && !u.gone && u.fact? "grows" == some name && (u.at_ - t.at_).length ≤ g.far
        let young := t.parts
        let parts := ((g.stages.head?).map (·.2)).getD young
        let child : Thing := Thing.ready {t with parts}
        let up := w.up t.at_
        let way := (upright {} a.real up).ex.scale (g.far*(0.3 + 0.7*b.real/1000))
        let p := t.at_ + way
        -- The young one needs ground and room.
        if near.size < g.crowd && (!g.pair || near.any fun (u,_) => ripe u) then
          if let some s := w.ray (p + up.scale (edge t up + 0.5)) (-up) 5 then
            let q := s.at_ + up.scale (edge child (-up) + t.legs + 0.01)
            if (w.near q (child.reach*0.9) fun j _ => j != s.id).isEmpty && (w.thing? s.id).all fun u => (u.fact? "grows").isNone then
              out := out.push (.spawn {child with
                frame := {t.frame with at_ := q}
                velocity := {}
                goods := []
                ties := []
                meters := t.meters.filterMap fun (k,m) => if k == "growth" then some (k,⟨0,g.seconds,0⟩) else if k == "harvests" || k == "dry" then none else some (k,m)})
  return out

end Gamelib.World.Matter
