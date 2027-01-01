import Gamelib.World.Rules.PeopleBase

/-! Money and trust over time: loans, promises, and the income of a side after each round.

A debt is a good, `debt:NAME` with the name of the lender, and one unit stands for one coin. So everybody can count it, and a deal can hand it to somebody else. A promise is the same between two
people without a bank. No rule forces anybody to keep a promise. -/

namespace Gamelib.World.Rules.People

/-- After each `every` seconds a debtor pays the part `rate` of the debt as interest and the part `back` of the debt itself, both rounded up. If the coins are too few, the interest goes on top of
the debt and the good `arrears` rises by one. At `grace` such times in a row, the event `bankrupt` and `fails` follow. -/
structure Loan where
  money : String := "coin"
  every : Float
  rate : Float := 0.05
  back : Float := 0
  grace : Nat := 3
  reach : Float := 3
  fails : World → Id → Id → List Change := fun _ _ _ => []

/-- A lender has the stat `credit`, the most that one debtor can owe it, and its own coins. The order `borrow` takes `amount` coins from `target`, for the one who orders or for the group `what`. The
order `repay` gives back so many, or as many as the debtor has and owes. -/
def loans (l : Loan) : Rule Unit := .of "loans" fun w => Id.run do
  let mut out := #[]
  let mut purse := w.things
  let up (x : Float) : Nat := (x - 1e-9).ceil.toUInt64.toNat
  for o in w.orders do
    if o.verb != "borrow" && o.verb != "repay" then continue
    let some j := o.target | continue
    let i := if o.what == "" then o.who else (w.find? o.what).getD o.who
    let debt := s!"debt:{named w j}"
    let n := o.amount.floor.toUInt64.toNat
    let old := ((purse[i]?).map (·.count debt)).getD 0
    let n := if o.verb == "repay" then min (min n old) (((purse[i]?).map (·.count l.money)).getD 0) else n
    let deal := if o.verb == "borrow" then gifts (some j) (some i) [(l.money,n)] ++ gifts none (some i) [(debt,n)] else gifts (some i) (some j) [(l.money,n)] ++ gifts (some i) none [(debt,n)]
    let no : Change := .event {kind := "unable",who := some o.who,whom := some j,what := o.verb}
    if n == 0 || i == j || !decides w o.who i || !close w o.who j l.reach || o.verb == "borrow" && w.stat j "credit" < (old + n).real then out := out.push no; continue
    match deal? purse deal with
    | some p => purse := p; out := out.push (.pay deal #[.event {kind := if o.verb == "borrow" then "borrowed" else "repaid",who := some i,whom := some j,what := l.money,amount := n.real}])
    | none => out := out.push no
  if due w l.every then
    for h : i in [0:w.things.size] do
      let t := w.things[i]
      if t.gone then continue
      let debts := t.goods.filterMap fun (g,n) => if 0 < n && g.startsWith "debt:" then (w.find? (g.drop 5).toString).map (g,n,·) else none
      if debts.isEmpty then continue
      let mut late := false
      for (g,n,j) in debts do
        let interest := up (n.real*l.rate)
        let part := min n (up (n.real*l.back))
        let deal := gifts (some i) (some j) [(l.money,interest + part)] ++ gifts (some i) none [(g,part)]
        match deal? purse deal with
        | some p => purse := p; out := out.push (.deal deal)
        | none =>
          late := true
          out := out ++ #[.deal (gifts none (some i) [(g,interest)]),.event {kind := "unpaid",who := some i,whom := some j,at_ := t.at_,what := g}]
          if t.count "arrears" + 1 == l.grace then out := out.push (.event {kind := "bankrupt",who := some i,whom := some j,at_ := t.at_,what := g}) ++ (l.fails w i j).toArray
      if late then out := out.push (.deal [⟨none,some i,"arrears",1⟩])
      else if 0 < t.count "arrears" then out := out.push (.deal [⟨some i,none,"arrears",t.count "arrears"⟩])
  return out

/-! ## Promises -/

/-- A promise that is open: who owes whom what, and until when. -/
structure Promise where
  debtor : Id
  creditor : Id
  bill : Bill
  ends : Float
  deriving Repr, Inhabited

/-- The order `entrust` with `3 rope for 5 coin` gives the goods to `target` now. The other one owes the second part for `patience` seconds and pays it with the order `honor` to the creditor. The fact
`owes:ID` of the debtor holds the bill. Events: `entrusted`, `honored`, and `cheated` at the end of the time, with the debtor as `who`. Nobody can entrust twice to the same one at a time. -/
def promises (patience : Float := 60) (reach : Float := 2) : Rule (List Promise) := .keep "promises" (fun _ => []) fun w s => Id.run do
  let mut s := s
  let mut out := #[]
  for o in w.orders do
    if o.verb != "entrust" && o.verb != "honor" then continue
    let some j := o.target | continue
    let no : Change := .event {kind := "unable",who := some o.who,whom := some j,what := o.verb}
    if o.who == j || !close w o.who j reach then out := out.push no; continue
    if o.verb == "entrust" then
      let [l,r] := o.what.splitOn " for " | out := out.push no; continue
      let (some give,some want) := (bill? l,bill? r) | out := out.push no; continue
      if s.any (fun p => p.debtor == j && p.creditor == o.who) || !(w.thing? o.who).any (holds · give) then out := out.push no; continue
      s := ⟨j,o.who,want,w.time + patience⟩ :: s
      out := out.push (.pay (gifts (some o.who) (some j) give) #[.learn j s!"owes:{o.who}" r.trimAscii.toString,.event {kind := "entrusted",who := some o.who,whom := some j,what := o.what}])
    else
      let some p := s.find? fun p => p.debtor == o.who && p.creditor == j | out := out.push no; continue
      if !(w.thing? o.who).any (holds · p.bill) then out := out.push no; continue
      s := s.filter fun p => !(p.debtor == o.who && p.creditor == j)
      out := out.push (.pay (gifts (some o.who) (some j) p.bill) #[.learn o.who s!"owes:{j}" "",.event {kind := "honored",who := some o.who,whom := some j}])
  for p in s do
    if p.ends ≤ w.time then out := out ++ #[.learn p.debtor s!"owes:{p.creditor}" "",.event {kind := "cheated",who := some p.debtor,whom := some p.creditor}]
  return (out,s.filter (w.time < ·.ends))

/-- A computer debtor: a thing with the stat `honest` decides once, when somebody entrusts goods to it, whether it pays. The chance is this stat plus the liking for the creditor, where 100 points
count as `friend`. It then pays as soon as it can. -/
def debtors (friend : Float := 0.5) (every : Float := 1) : Rule (List (Id × Id)) := .keep "debtors" (fun _ => []) fun w s => Id.run do
  let mut s := s
  let mut dice := w.dice "debtors"
  for e in w.events do
    if e.kind != "entrusted" then continue
    let (some j,some i) := (e.who,e.whom) | continue
    let some t := w.thing? i | continue
    if !t.stats.any (·.1 == "honest") then continue
    let (yes,d) := odds dice (w.stat i "honest" + friend*t.tie j "liking"/100)
    dice := d
    if yes then s := (i,j) :: s
  if s.isEmpty || !due w every then return (#[],s)
  let owed (i j : Id) : Option Bill := (w.thing? i).bind fun t => ((t.fact? s!"owes:{j}").filter (· != "")).bind bill?
  s := s.filter fun (i,j) => (owed i j).isSome
  return (s.toArray.filterMap fun (i,j) => (owed i j).bind fun b => if (w.thing? i).any (holds · b) then some (.order {who := i,verb := "honor",target := some j}) else none,s)

/-! ## Income after a round -/

/-- After each event `kind` about the one who stands for a side, each of its people of `who` gets `win` if the side is first (an `amount` of 0), and else the entry of `loss` for the number of losses
in a row, where the last entry holds for all further ones. A win takes `ease` from this number, which is the good `losses` of the side. Nobody gets more than `most` in all. -/
structure Income where
  kind : String := "over"
  money : String := "coin"
  win : Nat
  loss : List Nat
  ease : Nat := 1000
  most : Nat := 1000000
  who : Ask := fun w i => (w.thing? i).any (0 < ·.legs)

def Income.gain (c : Income) (losses : Nat) : Nat := c.loss.getD (min losses (c.loss.length - 1)) 0

def incomes (c : Income) : Rule Unit := .of s!"incomes {c.kind}" fun w => w.events.flatMap fun e => Id.run do
  if e.kind != c.kind then return #[]
  let some h := e.who | return #[]
  let some head := w.thing? h | return #[]
  let losses := head.count "losses"
  let first := e.amount == 0
  let sum := if first then c.win else c.gain losses
  let step : Change := if first then .deal (gifts (some h) none [("losses",min c.ease losses)]) else .deal [⟨none,some h,"losses",1⟩]
  return #[step] ++ w.things.zipIdx.filterMap fun (t,i) => if t.gone || t.side != head.name || i == h || !c.who w i then none else
    let n := min sum (c.most - t.count c.money)
    if n == 0 then none else some (.deal [⟨none,some i,c.money,n⟩])

end Gamelib.World.Rules.People
