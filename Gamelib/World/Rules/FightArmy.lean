import Gamelib.World.Rules.FightTool

/-! Armies: bonuses for a mixed army, units that join into a stronger one, a shop that draws from one common stock, and a computer player who builds up a side and sends its units.

Other rules do the rest. Three equal goods become a better one by a recipe of `craft`,
a deck of cards with its price and its places is a list of `skills`, a research is an entry of `unlocks`,
income comes from `dues`, and people who dig and carry are `helpers` or `workers`.

Limits: the computer player follows its plan and does not invent one. It knows all things of its own side, and enemies only if one of its own sees them or if they have the stat `core`. -/

namespace Gamelib.World.Rules.Fight
open Blockout (Vec)

/-- A bonus for different kinds of one family. A thing belongs to the family if its stat `family:NAME` is above zero. `steps` lists numbers of different kinds on the field with the changes of stats
that they bring: the stat, the factor and the number to add. Only the last step that the side reaches counts. With `all` every unit of the side gets it, and otherwise only the family. -/
structure Family where
  name : String
  steps : List (Nat × List (String × Float × Float))
  all : Bool := false
  deriving Repr, BEq, Inhabited

/-- It is on the field: it has a body and is nobody's card. -/
private def fielded (t : Thing) : Bool := !t.gone && !t.parts.isEmpty && t.side != "" && ((t.fact? "zone").all (["","field"].contains ·))

/-- How many different kinds of the family a side has on the field. -/
def Family.count (f : Family) (w : World) (side : String) : Nat :=
  (w.things.foldl (fun l t => if fielded t && t.side == side && 0 < t.base s!"family:{f.name}" && !l.contains t.kind then t.kind :: l else l) ([] : List String)).length

/-- The marks of all families. -/
def families (list : List Family) : Rule Unit := .of "families" fun w => Id.run do
  let sides := (w.things.foldl (fun l t => if fielded t && !l.contains t.side then t.side :: l else l) ([] : List String))
  let mut out := #[]
  for f in list do
    for side in sides do
      let n := f.count w side
      let some (_,mods) := (f.steps.filter (·.1 ≤ n)).getLast? | continue
      for h : i in [0:w.things.size] do
        let t := w.things[i]
        if fielded t && t.side == side && (f.all || 0 < t.base s!"family:{f.name}") then
          for (stat,times,plus) in mods do out := out.push (.mark {who := i,stat,times,plus})
  return out

/-- So many equal units become one of the next rank. Units are equal if they have the same side, kind and stat `rank`. The first one stays and takes the goods of the others. Its full meters and its
stat `power` grow by the factors `health` and `power`. -/
structure Union where
  kind : String
  count : Nat := 3
  most : Nat := 3
  health : Float := 1.8
  power : Float := 1.5
  deriving Repr, BEq, Inhabited

/-- Join equal units at once, one group of each kind and side in a tick. Cards do not join. Event: `joined`. -/
def unions (list : List Union) : Rule Unit := .of "unions" fun w => Id.run do
  let mut out := #[]
  let mut done : List (String × String) := []
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if !fielded t || done.contains (t.side,t.kind) then continue
    let some u := list.find? (·.kind == t.kind) | continue
    let rank := t.base "rank" 1
    if u.most.real ≤ rank then continue
    let same := w.things.zipIdx.filter fun (x,j) => i < j && fielded x && x.side == t.side && x.kind == t.kind && x.base "rank" 1 == rank
    if same.size + 1 < u.count || u.count < 2 then continue
    done := (t.side,t.kind) :: done
    for (x,j) in same.take (u.count-1) do
      if !x.goods.isEmpty then out := out.push (.deal (x.goods.map fun (g,n) => ⟨some j,some i,g,n⟩))
      out := out.push (.remove j)
    for (n,m) in t.meters do out := out.push (.meter i n (some {m with value := m.most*u.health,most := m.most*u.health}))
    out := out ++ #[.stat i "rank" (some (rank+1)),.stat i "power" (some (t.base "power" 1*u.power)),.event {kind := "joined",who := some i,at_ := t.at_,what := t.kind,amount := rank+1}]
  return out

/-! ## A shop with one stock for all -/

/-- A good on offer. `tier` chooses its chance. `copies` tells how many units of the good `of` are in it, for a better good that came from several. -/
structure Ware where
  good : String
  price : Nat := 1
  tier : Nat := 0
  of : String := ""
  copies : Nat := 1
  deriving Repr, BEq, Inhabited
private def Ware.base (x : Ware) : String := if x.of == "" then x.good else x.of

/-- The thing with the name `stock` holds all free units as goods. Each buyer sees `slots` units, and a new draw costs `price`. `odds` lists for each rank of the good `rank` the weights of the
tiers, and the last entry holds for higher ranks. So a unit that one buyer holds is missing for all others. A new draw for everybody is free at each event of the kind `free`. -/
structure Stall where
  stock : String
  wares : List Ware
  odds : Array (List Nat) := #[[1]]
  rank : String := "level"
  slots : Nat := 5
  price : List (String × Nat) := []
  money : String := "coin"
  free : String := ""
  deriving Repr, Inhabited

private def chosen (l : List Nat) (d : Lab.Dice) : Option Nat × Lab.Dice :=
  if l.sum == 0 then (none,d) else
  let (k,d) := d.roll l.sum
  ((l.zipIdx.foldl (init := (k,(none : Option Nat))) fun (k,x) (n,i) => if x.isSome then (k,x) else if k < n then (0,some i) else (k-n,none)).2,d)

/-- Things with the stat `stall` take part. An offered unit is the good `offer:GOOD` of the buyer. Orders: `draw` gives the old offers back and draws new ones, `pick` buys the offered good `what`, and
`return` sells a unit back for the price of its copies. Every unit is in the stock, in an offer or with a buyer. Event: `drawn`. -/
def stalls (s : Stall) : Rule Unit := .of s!"stalls {s.stock}" fun w => Id.run do
  let some stock := w.find? s.stock | return #[]
  let mut out := #[]
  let mut purse := w.things
  let mut dice := w.dice s!"stalls {s.stock}"
  let open_ := s.free != "" && w.events.any (·.kind == s.free)
  let free : Array Order := if !open_ then #[] else w.things.zipIdx.filterMap fun (t,i) => if t.gone || t.base "stall" ≤ 0 then none else some {who := i,verb := "draw",amount := 0}
  for o in free ++ w.orders do
    let some t := purse[o.who]? | continue
    if t.gone || t.base "stall" ≤ 0 then continue
    let i := o.who
    let some gifts := (match o.verb with
      | "draw" => some ((if open_ && free.any (·.who == i) then [] else s.price.map fun (g,n) => ⟨some i,none,g,n⟩) ++
          s.wares.flatMap fun x => let n := t.count s!"offer:{x.good}"; if n == 0 then [] else [⟨some i,none,s!"offer:{x.good}",n⟩,⟨none,some stock,x.good,n⟩])
      | "pick" => (s.wares.find? (·.good == o.what)).map fun x => [⟨some i,none,s.money,x.price⟩,⟨some i,none,s!"offer:{x.good}",1⟩,⟨none,some i,x.good,1⟩]
      | "return" => (s.wares.find? (·.good == o.what)).map fun x => [⟨some i,none,x.good,1⟩,⟨none,some stock,x.base,x.copies⟩,⟨none,some i,s.money,x.price⟩]
      | _ => none : Option (List Gift)) | continue
    let some after := deal? purse gifts | out := out.push (.event {kind := "refused",who := some i,at_ := t.at_,what := o.what}); continue
    let mut gifts := gifts
    purse := after
    if o.verb == "draw" then
      let weights := s.odds.getD (min (t.count s.rank) (s.odds.size-1)) []
      for _ in [0:s.slots] do
        let (tier,d) := chosen weights dice
        let here := s.wares.filter fun x => some x.tier == tier && x.of == ""
        let (k,d) := chosen (here.map fun x => ((purse[stock]?).map (·.count x.good)).getD 0) d
        dice := d
        let some x := k.bind (here[·]?) | continue
        let l : List Gift := [⟨some stock,none,x.good,1⟩,⟨none,some i,s!"offer:{x.good}",1⟩]
        if let some after := deal? purse l then
          purse := after
          gifts := gifts ++ l
      out := out.push (.event {kind := "drawn",who := some i,at_ := t.at_})
    out := out.push (.deal gifts)
  return out

/-! ## A computer player for a side -/

/-- One wish of a plan: have `least` of something. `have_` counts what is there or on its way, and `price` is what it takes. `orders` carries it out, for example `acquire`, `make`, `build` or `do`,
by any thing of the side. Without an order the wish is not possible now. With `saves` the later wishes leave the price alone. -/
structure Aim where
  name : String
  least : Nat
  have_ : World → Id → Nat
  price : List (String × Nat) := []
  orders : World → Id → Array Order
  saves : Bool := true
  deriving Inhabited

/-- The things of the side of `i` that are still there and have this kind. -/
def kindred (w : World) (i : Id) (kind : String) : Array Id := match w.thing? i with
  | none => #[]
  | some t => w.things.zipIdx.filterMap fun (u,j) => if !u.gone && u.kind == kind && u.side == t.side then some j else none

/-- A plan: wishes in their order, then a mix. Of the mix, the wish comes first whose number is the farthest behind its weight, and `least` is its weight then. -/
structure Scheme where
  name : String
  steps : List Aim := []
  mix : List Aim := []
  deriving Inhabited

/-- A thing whose fact `scheme` names a plan gives its orders each `every` seconds. It spends its own goods, or those of the thing that stands for its side if it has no body itself. With the chance
`slack` it does nothing this time. -/
def planners (list : List Scheme) (every : Float := 1) (slack : Float := 0) : Rule Unit := .of "planners" fun w => if (w.steps + 1) % w.ticks every != 0 then #[] else Id.run do
  let mut out := #[]
  let mut dice := w.dice "planners"
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone then continue
    let some p := (t.fact? "scheme").bind fun n => list.find? (·.name == n) | continue
    let (idle,d) := chance slack dice
    dice := d
    if idle then continue
    let mut purse := w.things
    let behind := (p.mix.map fun a => (a,(a.have_ w i).real/(max 1 a.least).real)).mergeSort fun a b => a.2 ≤ b.2
    let left := p.steps.filter fun a => a.have_ w i < a.least
    for a in left ++ behind.map (·.1) do
      let some after := deal? purse (a.price.map fun (g,n) => ⟨some i,none,g,n⟩) | if a.saves then break else continue
      let orders := a.orders w i
      if orders.isEmpty then
        if a.saves then purse := after
        continue
      purse := after
      out := out ++ orders.map .order
  return out

/-- How a general leads. Numbers of worth are sums of the stat `worth` of units. Lengths are meters, and times are seconds.
* The army attacks from the worth `attack` on, and goes back below the part `flee` of it. With `careful` it attacks only if it knows no greater army near its goal.
* Enemies within `near` meters of an own `core` call everybody home first.
* New units wait at home until they are worth `group` together. -/
structure General where
  name : String
  attack : Float
  flee : Float := 0.3
  careful : Bool := false
  near : Float := 15
  group : Float := 0
  every : Float := 1
  deriving Repr, BEq, Inhabited

/-- A thing whose fact `general` names one of these sends all units of its side with the stat `worth` by the order `command`, so it needs the stat `commands`. The units need a computer player of
their own, such as `fighters`. The fact `war` of the general is `attack` or `wait`. -/
def marshals (list : List General) : Rule Unit := .of "marshals" fun w => Id.run do
  let mut out := #[]
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone then continue
    let some g := (t.fact? "general").bind fun n => list.find? (·.name == n) | continue
    if (w.steps + 1) % w.ticks g.every != 0 then continue
    let all := w.all
    let army := all.filter fun (_,u) => u.side == t.side && 0 < u.base "worth"
    let cores := all.filter fun (_,u) => u.side == t.side && 0 < u.base "core"
    let some home := (cores[0]?).map (·.2.at_) | continue
    let own := all.filter fun (_,u) => u.side == t.side && !u.parts.isEmpty
    let foes := all.filter fun (j,u) => !u.parts.isEmpty && w.hostile i j &&
        (0 < u.base "core" || 0 < u.base "worth" && own.any fun (k,_) => w.sees k j ((w.things[k]?).elim 0 fun v => v.base "sight" 30))
    let sum (l : Array (Id × Thing)) : Float := l.foldl (fun s (_,u) => s + u.base "worth") 0
    let nearest (l : Array (Id × Thing)) : Option Vec := (l.foldl (init := (none : Option (Float × Vec))) fun b (_,u) =>
      let d := (u.at_ - home).length; if b.all (d < ·.1) then some (d,u.at_) else b).map (·.2)
    let raid := nearest (foes.filter fun (_,u) => 0 < u.base "worth" && cores.any fun (_,c) => (c.at_ - u.at_).length ≤ g.near)
    let goal := (nearest (foes.filter fun (_,u) => 0 < u.base "core")).orElse fun _ => nearest foes
    let was := t.fact? "war" == some "attack"
    let danger := sum (foes.filter fun (_,u) => goal.any fun p => (u.at_ - p).length ≤ g.near)
    let go := goal.isSome && if was then g.attack*g.flee ≤ sum army else g.attack ≤ sum army && (!g.careful || danger ≤ sum army)
    if go != was then out := out.push (.learn i "war" (if go then "attack" else "wait"))
    let fresh (u : Thing) : Bool := (u.at_ - home).length ≤ g.near
    let few := sum (army.filter fun (_,u) => fresh u) < g.group && sum (army.filter fun (_,u) => fresh u) < sum army
    for (j,u) in army do
      let to := match raid with
        | some p => p
        | none => if go && !(was && few && fresh u) then goal.getD home else home
      if ((u.fact? "post").bind place?).any fun p => (p - to).length < 1 then continue
      out := out.push (.order {who := i,verb := "command",target := some j,aim := to})
  return out

end Gamelib.World.Rules.Fight
