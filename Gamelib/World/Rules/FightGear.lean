import Gamelib.World.Rules.FightTool

/-! Lasting changes: gear, upgrades, auras, meters that fill again, and health from harm. An upgrade is a good, and its rank is the number of it, so gear and upgrades are one and the same
thing. Everything becomes marks on stats, and no other rule needs to know where a number comes from.

Limits: gear has no slots and no weight, and a mark is the same for all kinds of harm unless the stat names a kind. -/

namespace Gamelib.World.Rules.Fight

/-- Each unit of a good multiplies a stat by `times` and adds `plus`, up to `most` units. `needs` is a stat or an effect such as `has:rage` that must be above zero. -/
structure Perk where
  good : String
  stat : String
  times : Float := 1
  plus : Float := 0
  most : Nat := 1000000
  needs : Option String := none
  deriving Repr, BEq, Inhabited

/-- The marks of all goods that somebody has. -/
def perks (list : List Perk) : Rule Unit := .each "perks" (!·.goods.isEmpty) fun w i t => Id.run do
  let mut out := #[]
  for p in list do
    let n := min p.most (t.count p.good)
    if n == 0 || p.needs.any fun s => w.stat i s ≤ 0 then continue
    out := out.push (.mark {who := i,stat := p.stat,times := n.fold (fun _ _ k => k*p.times) 1,plus := n.real*p.plus})
  return out

/-- A stat that follows a meter: its factor is `full` at the full meter, `empty` at the empty one, and lies between them in a line. So a hurt body can get weaker, angrier, or lighter for pushes. -/
structure Follow where
  meter : String := "health"
  stat : String
  empty : Float
  full : Float := 1
  deriving Repr, BEq, Inhabited

/-- The marks of all meters that stats follow. -/
def follows (list : List Follow) : Rule Unit := .each "follows" (!·.meters.isEmpty) fun _ i t => (list.filterMap fun f => (t.meter? f.meter).map fun m =>
  let part := (m.value - m.least)/max 1e-9 (m.most - m.least)
  Change.mark {who := i,stat := f.stat,times := f.empty + (f.full - f.empty)*part}).toArray

/-- An upgrade that somebody can buy up to `most` times by the order `upgrade`. The price of the next one grows by the factor `grows`. `needs` lists goods with their least number, and with
one of `closes` it is not open. `weight` is the chance in an offer. -/
structure Upgrade where
  good : String
  most : Nat := 1
  price : List (String × Nat) := []
  grows : Float := 1
  needs : List (String × Nat) := []
  closes : List String := []
  weight : Nat := 1
  deriving Repr, BEq, Inhabited

/-- The price of the next rank, rounded up. -/
def Upgrade.cost (u : Upgrade) (rank : Nat) : List (String × Nat) := u.price.map fun (g,n) => (g,(rank.fold (fun _ _ k => k*u.grows) n.real).ceil.toUInt64.toNat)
/-- It can be taken now, apart from the price. -/
def Upgrade.ready (u : Upgrade) (t : Thing) : Bool := t.count u.good < u.most && u.needs.all (fun (g,n) => n ≤ t.count g) && !u.closes.any fun g => 0 < t.count g

/-- Buy the needs of an upgrade first, in any order that works. The list holds the ranks. -/
private def earned (l : List Upgrade) : Nat → List (String × Nat) → String → Nat → Option (List (String × Nat))
  | 0,_,_,_ => none
  | n+1,have_,good,rank =>
    let count (h : List (String × Nat)) (g : String) : Nat := ((h.find? (·.1 == g)).map (·.2)).getD 0
    if rank ≤ count have_ good then some have_ else do
      let u ← l.find? (·.good == good)
      guard (rank ≤ u.most && 0 < u.weight)
      let h ← u.needs.foldlM (fun h (g,k) => earned l n h g k) have_
      guard (!u.closes.any fun g => 0 < count h g)
      some ((good,rank) :: h.filter (·.1 != good))

/-- Upgrades for which the search finds no order of purchases that gives their highest rank, for example because a need closes them. Somebody starts with the goods `have_`. Prices do not count. -/
def closedUpgrades (l : List Upgrade) (have_ : List (String × Nat) := []) : List String :=
  (l.filter fun u => (earned l (2*l.length+2) have_ u.good u.most).isNone).map (·.good)

/-- Draw `n` different upgrades by their weights. -/
private def sample (l : List Upgrade) (n : Nat) (d : Lab.Dice) : List Upgrade × Lab.Dice := match n with
  | 0 => ([],d)
  | n+1 =>
    let sum := (l.map (·.weight)).sum
    if sum == 0 then ([],d) else
    let (k,d) := d.roll sum
    let (_,found) := l.foldl (init := (k,(none : Option Upgrade))) fun (k,x) u => if x.isSome then (k,x) else if k < u.weight then (0,some u) else (k-u.weight,none)
    match found with
    | none => ([],d)
    | some u => let (rest,d) := sample (l.filter (·.good != u.good)) n d; (u :: rest,d)

/-- Without `choices` everything that is open can be bought. With a number, somebody with the fact `offer` can take only what it lists, as `name, name`. A new offer comes at the start and
after each purchase, and the event `choices` tells about it. The stat `picks` of a thing says that it takes part in offers.
With a `target` of the own side the upgrade goes to this thing, and who gives the order pays. -/
def upgrades (list : List Upgrade) (choices : Option Nat := none) : Rule Unit := .of "upgrades" fun w => Id.run do
  let mut out := #[]
  let mut d := w.dice "upgrades"
  for o in w.orders do
    if o.verb != "upgrade" then continue
    -- Somebody can also pay for a thing of the own side, such as a tower.
    let whom := (o.target.filter fun j => (w.thing? j).any fun u => u.side != "" && (w.thing? o.who).any (·.side == u.side)).getD o.who
    let some t := w.thing? whom | continue
    let some u := list.find? (·.good == o.what) | continue
    let offered := choices.isNone || (((t.fact? "offer").getD "").splitOn ", ").contains u.good
    if !offered || !u.ready t then out := out.push (.event {kind := "refused",who := some o.who,what := u.good}) else
    out := out.push (.deal (⟨none,some whom,u.good,1⟩ :: (u.cost (t.count u.good)).map fun (g,n) => ⟨some o.who,none,g,n⟩))
  if let some n := choices then
    for (i,t) in w.all do
      if w.stat i "picks" ≤ 0 then continue
      if (t.fact? "offer").isSome && !w.events.any fun e => e.kind == "dealt" && (e.whom == some i) && list.any (·.good == e.what) then continue
      let (l,e) := sample (list.filter (·.ready t)) n d
      d := e
      out := out ++ #[.learn i "offer" (", ".intercalate (l.map (·.good))),.event {kind := "choices",whom := some i,what := "upgrades",amount := l.length.real}]
  return out

/-- The order `salvage` takes apart a `target` of the own side within `reach` meters. The one who does it gets the part `part` of what it has cost: the goods of its stats `worth:GOOD`, and the
prices of its upgrades in `list`. Event: `salvaged`. -/
def salvage (part : Float := 0.6) (list : List Upgrade := []) (reach : Float := 1e9) : Rule Unit := .of "salvage" fun w => Id.run do
  let mut out := #[]
  let mut done : List Id := []
  for o in w.orders do
    if o.verb != "salvage" || w.stat o.who "act" 1 ≤ 0 then continue
    let some i := o.target | continue
    let (some t,some u) := (w.thing? o.who,w.thing? i) | continue
    if done.contains i || i == o.who || t.side == "" || t.side != u.side || reach + t.reach + u.reach < (t.at_ - u.at_).length then continue
    let own := u.stats.filterMap fun (k,n) => if k.startsWith "worth:" then some ((k.drop 6).toString,n.toUInt64.toNat) else none
    let spent := own ++ list.flatMap fun x => (List.range (u.count x.good)).flatMap x.cost
    let all : String → Nat := fun g => spent.foldl (fun n (k,m) => if k == g then n + m else n) 0
    if spent.isEmpty then continue
    done := i :: done
    let goods := (spent.map (·.1)).eraseDups.map fun g => (g,((all g).real*part + 1e-6).floor.toUInt64.toNat)
    out := out ++ #[.deal ((goods.filter (0 < ·.2)).map fun (g,n) => ⟨none,some o.who,g,n⟩),.remove i,.event {kind := "salvaged",who := some o.who,whom := some i,at_ := u.at_,what := u.kind}]
  return out

/-- Who holds enough of the good `good` gets the good `level` and the `gifts` for it, and pays what the level costs. `need` tells the price of the next level. Event: `level`. -/
def grades (need : Nat → Nat) (gifts : List (String × Nat) := []) (good : String := "xp") (level : String := "level") : Rule Unit := .each "grades" (fun t => 0 < t.count good) fun _ i t =>
  let n := need (t.count level)
  if n == 0 || t.count good < n then #[] else
  #[.pay (⟨some i,none,good,n⟩ :: ⟨none,some i,level,1⟩ :: gifts.map fun (g,k) => ⟨none,some i,g,k⟩) #[.event {kind := "level",who := some i,at_ := t.at_,what := level,amount :=
      (t.count level + 1).real}]]

/-- A thing with the stat `source` changes a stat of everybody within `reach` meters: of its friends, or of its enemies with `foes`. Several sources do not add up: the one with the strongest effect
counts. -/
structure Aura where
  source : String
  reach : Float
  stat : String
  times : Float := 1
  plus : Float := 0
  foes : Bool := false
  self : Bool := false
  deriving Repr, BEq, Inhabited

/-- The marks of all sources on the bodies near them. Of several sources of one entry, only one counts. -/
def auras (list : List Aura) : Rule Unit := .of "auras" fun w => Id.run do
  let mut out := #[]
  for a in list do
    let sources := w.all.filter fun (i,t) => 0 < t.base a.source && 0 < w.stat i "act" 1
    if sources.isEmpty then continue
    for (i,t) in w.all do
      if sources.any fun (j,u) => (if i == j then a.self else if a.foes then w.hostile j i else u.side == t.side && u.side != "") && (u.at_ - t.at_).length ≤ a.reach + t.reach then
        out := out.push (i,a)
  let mut marks := #[]
  for (i,a) in out do
    -- Of several auras for one stat the one with the greatest change counts.
    let size (a : Aura) : Float := (a.times-1).abs*100 + a.plus.abs
    let better := out.any fun (j,b) => j == i && b.stat == a.stat && b != a && (size a < size b || size a == size b && a.source < b.source)
    if !better then marks := marks.push (.mark {who := i,stat := a.stat,times := a.times,plus := a.plus})
  return marks

/-- A meter gets `gain` in a second, or its part `part` of the whole, but only `wait` seconds after the last harm. With `empty` it waits only for the time after it was empty, as a broken poise. The
stat `regrow:METER` is a further factor. -/
structure Regrow where
  meter : String
  gain : Float := 0
  part : Float := 0
  wait : Float := 0
  empty : Bool := false
  /-- It happens only on a support, or only while this stat is above zero. -/
  needs : Option String := none
  deriving Repr, BEq, Inhabited

/-- The memory holds the time of the last harm, or of the last empty meter, by the number of the entry. -/
def regrow (list : List Regrow) : Rule (Array (Id × Nat × Float)) := .keep "regrow" (fun _ => #[]) fun w l => Id.run do
  let list := list.zipIdx
  let mut out := #[]
  let mut l := l
  for (r,k) in list do
    if r.wait ≤ 0 then continue
    l := l.filter fun (_,n,t) => n != k || w.time < t + r.wait
    let again := if r.empty then w.events.filterMap fun e => if e.kind == "empty" && e.what == r.meter then e.who else none
      else w.hits.filterMap fun h => if 0 < h.amount then some h.target else none
    for i in again do l := (l.filter fun (j,n,_) => j != i || n != k).push (i,k,w.time)
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.meters.isEmpty then continue
    for (r,k) in list do
      let some m := t.meter? r.meter | continue
      if m.most ≤ m.value || l.any (fun (j,n,_) => j == i && n == k) || r.needs.any fun s => w.stat i s ≤ 0 then continue
      out := out.push (.fill i r.meter ((r.gain + r.part*m.most)*w.stat i s!"regrow:{r.meter}" 1*w.tick*w.pace i))
  return (out,l)

/-- Who has the stat `leech` gets this part of all harm that it does as health, and for each kill the stat `feast`. -/
def leech (meter : String := "health") : Rule Unit := .of "leech" fun w => Id.run do
  let mut out := #[]
  for h in w.hits do
    let some i := h.source | continue
    if i == h.target || h.amount ≤ 0 then continue
    let part := w.stat i "leech"
    if part != 0 then out := out.push (.fill i meter (h.amount*part))
    if w.events.any fun e => e.kind == "empty" && e.what == meter && e.who == some h.target then
      let n := w.stat i "feast"
      if n != 0 then out := out.push (.fill i meter n)
  return out

end Gamelib.World.Rules.Fight
