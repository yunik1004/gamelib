import Gamelib.World.Rules.PeopleBase

/-! Shops, markets with open orders, and auctions. Everybody trades: people, ships, guilds and machines.

Prices are meters, so all rules can read them. `price:GOOD` is what one unit costs, in the good that the caller names as money. In a shop, the stat `price:GOOD` is the normal price and `pays:GOOD`
is what
the shop pays. No order takes goods away before its trade. An order of somebody who no longer has the goods falls away. -/

namespace Gamelib.World.Rules.People

/-- The price of a good at a thing: its meter, or the normal price of its stat. -/
def priceAt (w : World) (i : Id) (good : String) : Option Float := (w.thing? i).bind fun t => match t.meter? s!"price:{good}" with
  | some m => some m.value
  | none => let x := w.stat i s!"price:{good}"; if 0 < x then some x else none

/-- The orders `buy` and `sell` at a shop `target` within `reach` meters. `what` is the good and `amount` the count. A buyer pays the price rounded up, and a seller gets it rounded down.
With the stat `endless` the goods and the coins of the shop never run out. If the shop has the meter `price:GOOD`, each sold unit raises it by the share `step`, and it goes back to the normal
price by the share `back` in each `every` seconds. `needs` says who may buy a good. -/
def shops (money : String := "coin") (reach : Float := 2) (step : Float := 0) (back : Float := 0) (every : Float := 60) (needs : String → Ask := fun _ => Ask.any)
    : Rule Unit := .of "shops" fun w => Id.run do
  let mut out := #[]
  let mut purse := w.things
  for o in w.orders do
    if o.verb != "buy" && o.verb != "sell" then continue
    let some j := o.target | continue
    let some shop := w.thing? j | continue
    let n := o.amount.floor.toUInt64.toNat
    let buys := o.verb == "buy"
    let some price := (if buys then priceAt w j o.what else let x := w.stat j s!"pays:{o.what}"; if 0 < x then some x else none) | continue
    let cash := (price*n.real)
    let cost := if buys then (cash - 1e-6).ceil.toUInt64.toNat else (cash + 1e-6).floor.toUInt64.toNat
    let stock := if 0 < shop.base "endless" then none else some j
    let deal := if buys then [⟨stock,some o.who,o.what,n⟩,⟨some o.who,stock,money,cost⟩] else [⟨some o.who,stock,o.what,n⟩,⟨stock,some o.who,money,cost⟩]
    if n == 0 || !close w o.who j reach || buys && !needs o.what w o.who then
      out := out.push (.event {kind := "unable",who := some o.who,whom := some j,what := o.what})
      continue
    match deal? purse deal with
    | none => out := out.push (.event {kind := "unable",who := some o.who,whom := some j,what := o.what})
    | some p =>
      purse := p
      out := out.push (.pay deal (#[.event {kind := if buys then "bought" else "sold",who := some o.who,whom := some j,at_ := shop.at_,what := o.what,amount := cost.real}] ++
        if step == 0 then #[] else #[.fill j s!"price:{o.what}" ((if buys then 1 else -1)*step*n.real*price)]))
  if 0 < back && due w every then
    for h : j in [0:w.things.size] do
      let t := w.things[j]
      if t.gone then continue
      for (k,m) in t.meters do
        let usual := t.base k
        if k.startsWith "price:" && 0 < usual && m.value != usual then out := out.push (.fill j k ((usual - m.value)*min 1 back))
  return out

/-! ## Markets with open orders -/

/-- An order in the book of a market. `price` is for one unit, and `held` are the coins or units that the market keeps for it. -/
structure Ticket where
  who : Id
  market : Id
  good : String
  buys : Bool
  price : Float
  count : Nat
  ends : Float
  held : Nat := 0
  number : Nat := 0
  deriving Repr, Inhabited

/-- What the market gives back. -/
private def Ticket.back (x : Ticket) (money : String) : Array Change := if x.held == 0 then #[] else #[.deal [⟨some x.market,some x.who,if x.buys then money else x.good,x.held⟩]]

/-- A market is a thing with the stat `market`. Its stat `cut` is the part of a sale that it keeps, and `least` the least stat `level` of a trader.
The orders `bid` and `ask` name it as the target, and `what` is `3 rope for 12 coin` for both. A bid buys the rope and an ask sells it. A new order trades at once with the best open orders
at their price. The rest waits for `lasts` seconds, and older orders come first at the same price. With `holds` the market takes the goods or the coins of a waiting order, so each open order can
be paid, and gives them back at its end. The stat `post` of the market is the part of the value that a waiting order costs at once. The order `recall` ends the own open orders for the good `what`.
After each `every` seconds the meter `price:GOOD`, which the market makes for each good, goes half of the way to the mean price. It falls by `swing` more if offers are left, and rises if bids are
left. -/
def markets (money : String := "coin") (reach : Float := 3) (lasts : Float := 600) (every : Float := 600) (swing : Float := 0.03) (holds : Bool :=
  false) : Rule (Array Ticket × List (Id × String × Nat × Nat)) :=
  .keep "markets" (fun _ => (#[],[])) fun w (book,sold) => Id.run do
  let mut out := #[]
  let mut purse := w.things
  let mut sold := sold
  let lives (x : Ticket) : Bool := w.time < x.ends && (w.thing? x.who).isSome && (w.thing? x.market).isSome
  let mut book := book
  if !book.isEmpty then
    for x in book do if !lives x then out := out ++ x.back money
    book := book.filter lives
  for (o,number) in w.orders.zipIdx do
    if o.verb == "recall" then
      let mine (x : Ticket) : Bool := x.who == o.who && some x.market == o.target && x.good == o.what
      for x in book do if mine x then out := out ++ x.back money
      book := book.filter (!mine ·)
    if o.verb != "bid" && o.verb != "ask" then continue
    let some m := o.target | continue
    if w.stat m "market" ≤ 0 || !close w o.who m reach || w.stat o.who "level" < w.stat m "least" then continue
    let [l,r] := (o.what.splitOn " for ") | continue
    let (some [(good,n)],some [(coin,c)]) := (bill? l,bill? r) | continue
    if coin != money || n == 0 then continue
    let buys := o.verb == "bid"
    let price := c.real/n.real
    let mut left := n
    let other := (book.filter fun x => x.market == m && x.good == good && x.buys != buys && x.who != o.who && if buys then x.price ≤ price else price ≤ x.price).toList.mergeSort
      fun a b => if buys then a.price ≤ b.price else b.price ≤ a.price
    for x in other do
      if left == 0 then break
      let k := min left x.count
      let cost := (x.price*k.real + 0.5).floor.toUInt64.toNat
      let cost := if 0 < x.held && x.buys then min cost x.held else cost
      let fee := (cost.real*min 1 (w.stat m "cut")).floor.toUInt64.toNat
      let (a,b) := if buys then (x.who,o.who) else (o.who,x.who)
      let (from_,payer) := if x.held == 0 then (a,b) else if x.buys then (a,m) else (m,b)
      let deal : List Gift := [⟨some from_,some b,good,k⟩,⟨some payer,some a,money,cost-fee⟩] ++ if payer == m then [] else [⟨some b,some m,money,fee⟩]
      let same (y : Ticket) : Bool := y.number == x.number
      match deal? purse deal with
      | some p =>
        purse := p
        left := left - k
        out := out.push (.pay deal #[.event {kind := "sold",who := some a,whom := some b,what := good,amount := cost.real}])
        let rest := {x with count := x.count - k,held := x.held - if x.buys then cost else k}
        if rest.count == 0 then
          out := out ++ rest.back money
          purse := (deal? purse [⟨some m,some x.who,if x.buys then money else good,rest.held⟩]).getD purse
        sold := match sold.find? fun (j,g,_) => j == m && g == good with
          | some (_,_,u,v) => (m,good,u+k,v+cost) :: sold.filter fun (j,g,_) => !(j == m && g == good)
          | none => (m,good,k,cost) :: sold
        book := (book.map fun y => if same y then rest else y).filter (0 < ·.count)
      | none =>
        -- Somebody cannot pay. If it is the one of the open order, that order falls away.
        if (deal? purse [⟨some x.who,none,if x.buys then money else good,if x.buys then cost else k⟩]).isNone then book := book.filter (!same ·) else break
    if 0 < left then
      let fee := (price*left.real*min 1 (w.stat m "post")).floor.toUInt64.toNat
      let need := if buys then (price*left.real - 1e-6).ceil.toUInt64.toNat else left
      let pay : List Gift := [⟨some o.who,some m,money,fee⟩,⟨some o.who,if holds then some m else none,if buys then money else good,need⟩]
      if let some p := deal? purse pay then
        if holds then purse := p
        book := book.push {who := o.who,market := m,good,buys,price,count := left,ends := w.time + lasts,held := if holds then need else 0,number := w.steps*65536 + number}
        out := out.push (.pay (if holds then pay else pay.take 1) #[.event {kind := o.verb,who := some o.who,whom := some m,what := good,amount := price}])
      else out := out.push (.event {kind := "unable",who := some o.who,whom := some m,what := good})
  if due w every then
    let rows : List (Id × String) := ((sold.map fun (x : Id × String × Nat × Nat) => (x.1,x.2.1)) ++ book.toList.map fun (x : Ticket) => (x.market,x.good)).eraseDups
    for (m,g) in rows do
      let (units,coins) := ((sold.find? fun (j,h,_) => j == m && h == g).map (·.2.2)).getD (0,0)
      let wait (buys : Bool) : Nat := book.foldl (fun n x => if x.market == m && x.good == g && x.buys == buys then n + x.count else n) 0
      let (offers,bids) := (wait false,wait true)
      let mean := if 0 < units then coins.real/units.real else ((book.find? fun x => x.market == m && x.good == g).map (·.price)).getD 0
      let old := (((w.thing? m).bind (·.meter? s!"price:{g}")).map (·.value)).getD mean
      let next := if 0 < units then (old + mean)/2 else old
      let next := next*(if units + bids < offers then 1 - swing else if offers < bids then 1 + swing else 1)
      out := out.push (.meter m s!"price:{g}" (some ⟨next,1e12,0⟩))
    sold := []
  return (out,(book,sold))

/-- A computer trader: a thing with the stat `trader`. Each `every` seconds it asks at the nearest market about the goods above `keep`, and bids for goods below it. It wants the price of the
market, a few
percent more or less by chance, and takes one percent less for each unit too much. Without a price it takes `guess`. It sees the prices of its market and nothing of the others. -/
def traders (keep : World → Id → Bill) (guess : String → Float) (money : String := "coin") (every : Float := 60) : Rule Unit := .of "traders" fun w => if !due w every then #[] else Id.run do
  let mut out := #[]
  let mut dice := w.dice "traders"
  let places := w.things.zipIdx.filterMap fun (t,j) => if !t.gone && 0 < t.base "market" then some (j,t) else none
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.base "trader" ≤ 0 then continue
    let best := places.foldl (init := (none : Option (Float × Id))) fun b (j,u) => if !close w i j 3 then b else let d := (u.at_ - t.at_).length; if b.all (d < ·.1) then some (d,j) else b
    let some (_,m) := best | continue
    for (g,n) in keep w i do
      let have_ := t.count g
      if have_ == n || g == money then continue
      let (r,d) := luck dice
      dice := d
      let usual := (priceAt w m g).getD (guess g)
      let (verb,k,price) := if n < have_ then ("ask",have_ - n,usual*(0.97 + 0.08*r)*max 0.5 (1 - 0.01*(have_ - n).real)) else ("bid",n - have_,usual*(0.95 + 0.1*r))
      let coins := max 1 (price*k.real + 0.5).floor.toUInt64.toNat
      if verb == "bid" && t.count money < coins then continue
      out := out.push (.order {who := i,verb,target := some m,what := s!"{k} {g} for {coins} {money}"})
  return out

/-! ## Auctions -/

structure Lot where
  seller : Id
  goods : Bill
  best : Option Id := none
  price : Nat
  ends : Float
  deriving Repr, Inhabited

/-- The order `auction` offers goods, for example `1 map for 10 coin`, for `amount` seconds. The order `raise` bids `amount` coins on the lot of `target`. A bid must be `step` higher, and the
auction then
runs `more` seconds at least. At the end the goods and the coins change hands. If the winner cannot pay any more, the lot is not sold. Bids are open to all. Sellers and bidders are within `reach`
meters. -/
def auctions (money : String := "coin") (reach : Float := 20) (step : Float := 0.05) (more : Float := 5) : Rule (Array Lot) := .keep "auctions" (fun _ => #[]) fun w lots => Id.run do
  let mut out := #[]
  let mut lots := lots
  for o in w.orders do
    if o.verb == "auction" then
      let [l,r] := o.what.splitOn " for " | continue
      let (some goods,some [(coin,c)]) := (bill? l,bill? r) | continue
      if coin == money && (w.thing? o.who).any (holds · goods) && !lots.any (·.seller == o.who) then
        lots := lots.push {seller := o.who,goods,price := c,ends := w.time + o.amount}
        out := out.push (.event {kind := "auction",who := some o.who,what := l,amount := c.real})
    else if o.verb == "raise" then
      let some k := lots.findIdx? fun x => some x.seller == o.target && x.seller != o.who | continue
      let some x := lots[k]? | continue
      let c := o.amount.floor.toUInt64.toNat
      let least := if x.best.isSome then max (x.price + 1) (x.price.real*(1 + step)).ceil.toUInt64.toNat else x.price
      if least ≤ c && (w.thing? o.who).any (c ≤ ·.count money) && close w o.who x.seller reach then
        lots := lots.set! k {x with best := some o.who,price := c,ends := max x.ends (w.time + more)}
        out := out.push (.event {kind := "raise",who := some o.who,whom := some x.seller,amount := c.real})
  for x in lots do
    if x.ends ≤ w.time then
      match x.best with
      | some b => out := out.push (.pay (gifts (some x.seller) (some b) x.goods ++ [⟨some b,some x.seller,money,x.price⟩])
          #[.event {kind := "hammer",who := some x.seller,whom := some b,amount := x.price.real}])
      | none => out := out.push (.event {kind := "hammer",who := some x.seller})
  return (out,lots.filter fun x => w.time < x.ends && (w.thing? x.seller).isSome)

end Gamelib.World.Rules.People
