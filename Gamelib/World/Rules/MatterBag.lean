import Gamelib.World.Rules.MatterGoods

/-! Goods that lie about, bags that run over, stores, and goods that somebody wears. -/

namespace Gamelib.World.Matter
open Blockout (Vec Frame)

/-- Loose goods, all in one rule.
* The order `take` takes what fits of a thing with the stat `pile`. A thing with the stat `collect` takes goods within so many meters without an order, for example a hopper. An empty pile goes away.
* The order `drop` with a good in `what` and a number in `amount` makes a pile.
* If a bag holds more than its stats `slots`, `room`, `cargo` and `most:GOOD` allow, the rest falls out.
* The part `spill` of the goods stays behind as a pile if a thing leaves the world. -/
def piles (goods : List Good := []) (reach : Float := 0.8) : Rule Unit := .of "piles" fun w => Id.run do
  let mut out : Array Change := #[]
  let mut lost : List (Id × String × Nat) := []
  -- Before the body if there is room, or else above it. The goods lie there only if the holder really had them.
  let fall (i : Id) (t : Thing) (g : String) (n : Nat) : Change :=
    let far := edge t t.frame.ex + 0.3
    let p := if (w.ray t.at_ t.frame.ex (far+0.2) (· == i)).isNone then t.at_ + t.frame.ex.scale far else t.at_ + (w.up t.at_).scale (edge t (w.up t.at_) + 0.15)
    .pay [⟨some i,none,g,n⟩] #[.spawn (pileOf [(g,n)] p t.velocity),.event {kind := "dropped",who := some i,at_ := p,what := g,amount := n.real}]
  let lie := w.things.zipIdx.filter fun (t,_) => !t.gone && 0 < t.base "pile"
  let mut claimed : List Id := []
  let grab (i j : Id) (u : Thing) : Array Change := Id.run do
    let some t := w.thing? i | return #[]
    let b := bagOf w i t
    let mut have_ := t.goods
    let mut gifts := #[]
    for (g,n) in u.goods do
      let k := min n (b.fits goods have_ g)
      if 0 < k then
        gifts := gifts.push (Change.deal [⟨some j,some i,g,k⟩])
        have_ := (g,k + ((have_.find? (·.1 == g)).map (·.2)).getD 0) :: have_.filter (·.1 != g)
    return if gifts.isEmpty then gifts else gifts.push (.event {kind := "taken",who := some i,whom := some j,at_ := u.at_,what := ((u.goods.head?).map (·.1)).getD ""})
  for o in acts w do
    if o.verb == "take" then
      let some j := o.target | continue
      let some (u,_) := lie.find? (·.2 == j) | continue
      if !claimed.contains j && reaches w o.who j reach then
        claimed := j :: claimed
        out := out ++ grab o.who j u
    else if o.verb == "drop" && o.what != "" then
      let some t := w.thing? o.who | continue
      let n := min (whole o.amount) (t.count o.what)
      if 0 < n && !lost.any fun (i,g,_) => i == o.who && g == o.what then
        lost := (o.who,o.what,n) :: lost
        out := out.push (fall o.who t o.what n)
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone then continue
    if 0 < t.base "pile" then
      if t.goods.isEmpty then out := out.push (.remove i)
      continue
    if 0 < t.base "collect" then
      let far := w.stat i "collect"
      for (u,j) in lie do
        if !claimed.contains j && (u.at_ - t.at_).length ≤ far + t.reach + u.reach && away t u.at_ ≤ far + u.reach then
          claimed := j :: claimed
          out := out ++ grab i j u
    if t.goods.isEmpty then continue
    let b := bagOf w i t
    if b.free then continue
    let mut kept : List (String × Nat) := []
    for (g,n) in t.goods do
      let n := n - (lost.foldl (fun m (j,x,k) => if j == i && x == g then m + k else m) 0)
      let k := min n (b.fits goods kept g)
      kept := kept ++ [(g,k)]
      if k < n then out := out.push (fall i t g (n-k))
  for e in w.events do
    if e.kind != "gone" then continue
    let some t := e.who.bind (w.things[·]?) | continue
    let part := t.base "spill"
    let rest := t.goods.filterMap fun (g,n) => let k := whole (n.real*min 1 part + 1e-6); if 0 < k then some (g,k) else none
    if 0 < part && !rest.isEmpty then out := out ++ #[.spawn (pileOf rest t.at_ t.velocity),.event {kind := "spilled",who := e.who,at_ := t.at_}]
  return out

/-- The order `fetch` takes `amount` units of `what` out of `target`, which needs the stat `store`: a chest, a shop floor or a ship. A thing with a text in the fact `lock` stays closed.
To bring goods in, somebody can use the order `give` of a rule for trade. -/
def store (goods : List Good := []) (reach : Float := 0.8) : Rule Unit := .of "store" fun w => (acts w).flatMap fun o => Id.run do
  if o.verb != "fetch" then return #[]
  let (some j,some t) := (o.target,w.thing? o.who) | return #[]
  let some u := w.thing? j | return #[]
  let n := min (min (whole o.amount) (u.count o.what)) (fits goods w o.who o.what)
  if n = 0 || w.stat j "store" ≤ 0 || ((u.fact? "lock").getD "") != "" || !reaches w o.who j reach then
    return #[.event {kind := "refused",who := some o.who,whom := some j,at_ := t.at_,what := o.what}]
  return #[.deal [⟨some j,some o.who,o.what,n⟩]]

/-- Wear clothes and hold tools. The order `wear` puts on the good `what` at its slot, and `doff` takes it off. The fact `worn:SLOT` tells everybody what it is.
A worn good changes the stats of the wearer. A good with `uses` breaks after so many of its events, and the meter `uses:GOOD` counts down. -/
def wear (goods : List Good) : Rule Unit := .of "wear" fun w => Id.run do
  let mut out : Array Change := #[]
  for o in acts w do
    if o.verb != "wear" && o.verb != "doff" then continue
    let some t := w.thing? o.who | continue
    let g := goodOf goods o.what
    if g.slot == "" then continue
    let key := s!"worn:{g.slot}"
    if o.verb == "wear" && 0 < t.count g.name then out := out.push (.learn o.who key g.name)
    if o.verb == "doff" && t.fact? key == some g.name then out := out.push (.learn o.who key "")
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.facts.isEmpty then continue
    for (k,v) in t.facts do
      if v == "" || !k.startsWith "worn:" then continue
      if t.count v = 0 then
        out := out.push (.learn i k "")
        continue
      let g := goodOf goods v
      for (stat,times,plus) in g.gives do out := out.push (.mark {who := i,stat,times,plus})
      if g.uses = 0 then continue
      let meter := s!"uses:{v}"
      let used := (w.events.filter fun e => e.who == some i && g.tires.contains e.kind).size
      let left := ((t.meter? meter).map (·.value)).getD g.uses.real
      if used = 0 then continue
      if left ≤ used.real then
        out := out ++ #[.deal [⟨some i,none,v,1⟩],.meter i meter none,.event {kind := "broke",who := some i,at_ := t.at_,what := v}]
      else out := out.push (.meter i meter (some ⟨left - used.real,g.uses.real,0⟩))
  return out

end Gamelib.World.Matter
