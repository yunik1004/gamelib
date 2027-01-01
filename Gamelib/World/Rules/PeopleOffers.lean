import Gamelib.World.Rules.PeopleBase

/-! What is missing for a goal, what an offer is worth, and draws by chance with a guarantee.

An offer is anything that takes goods and gives goods: a shop, a recipe, a job, a battle with a reward. `wayTo` and `worthsOf` read only the list of offers and need no run. `pulls` is the rule for
draws, and `Pull.chanceBy` tells its exact chances from the same data.

Limits: `wayTo` uses the first offer that gives a good and does not search for the cheapest way. `worthsOf` counts the whole price of an offer for each good that it gives, so a second good is a free
extra. -/

namespace Gamelib.World.Rules.People

/-! ## Goals and offers -/

structure Bargain where
  name : String
  price : Bill := []
  gives : Bill
  /-- The time that one use takes. -/
  seconds : Float := 0
  deriving Repr, BEq, Inhabited

private def add (b : Bill) (g : String) (n : Nat) : Bill := if b.any (·.1 == g) then b.map fun (h,m) => if h == g then (h,m+n) else (h,m) else b ++ [(g,n)]
private def count (b : Bill) (g : String) : Nat := (b.lookup g).getD 0

/-- The goods that are missing for a goal. -/
def missing (have_ goal : Bill) : Bill := goal.filterMap fun (g,n) => let m := count have_ g; if m < n then some (g,n-m) else none

/-- The way to a goal: how often each offer is used, and the goods that no offer gives. `loop` names a good whose way needs the good itself. -/
structure GoalWay where
  uses : List (String × Nat) := []
  raw : Bill := []
  seconds : Float := 0
  loop : Option String := none
  deriving Repr, BEq, Inhabited

private def need (l : List Bargain) : Nat → List String → Bill × GoalWay → String × Nat → Bill × GoalWay
  | 0,_,x,(g,_) => (x.1,{x.2 with loop := some g})
  | fuel+1,path,(bag,way),(g,n) =>
    let held := min n (count bag g)
    let bag := bag.map fun (h,m) => if h == g then (h,m-held) else (h,m)
    let n := n - held
    if n == 0 then (bag,way) else
    if path.contains g then (bag,{way with loop := some g}) else
    match l.find? fun o => 0 < count o.gives g with
    | none => (bag,{way with raw := add way.raw g n})
    | some o =>
      let each := count o.gives g
      let times := (n + each - 1)/each
      let (bag,way) := o.price.foldl (fun x (h,m) => need l fuel (g :: path) x (h,m*times)) (bag,way)
      let bag := o.gives.foldl (fun b (h,m) => add b h (m*times)) bag
      (bag.map fun (h,m) => if h == g then (h,m-n) else (h,m),{way with uses := add way.uses o.name times,seconds := way.seconds + o.seconds*times.toFloat})
/-- From the goods that somebody holds to a goal. Goods that are left over from one use serve the next one. -/
def wayTo (l : List Bargain) (have_ goal : Bill) : GoalWay := (goal.foldl (need l (l.length+2) []) (have_,{})).2

/-- The least cost of each good: its value in `raw`, or the price of an offer that gives it. A second of time costs `wage`. Goods that nobody can get are not in the list. -/
def worthsOf (l : List Bargain) (raw : List (String × Float)) (wage : Float := 0) : List (String × Float) := Id.run do
  let mut out := raw
  for _ in [0:l.length+1] do
    for o in l do
      let some costs := o.price.mapM fun (g,n) => (out.lookup g).map (·*n.toFloat) | continue
      let cost := costs.foldl (· + ·) (o.seconds*wage)
      for (g,n) in o.gives do if 0 < n then
        let x := cost/n.toFloat
        out := match out.lookup g with | some y => if x < y then out.map fun (h,z) => if h == g then (h,x) else (h,z) else out | none => out ++ [(g,x)]
  return out

/-- What an offer saves against the best way to the same goods without it. A number below zero means that nobody should take it. `none` means that its price has no value, or that nothing else
gives one of its goods. -/
def Bargain.saves (o : Bargain) (l : List Bargain) (raw : List (String × Float)) (wage : Float := 0) : Option Float := do
  let worths := worthsOf (l.filter (·.name != o.name)) raw wage
  let sum (b : Bill) : Option Float := b.foldlM (init := 0) fun s (g,n) => (worths.lookup g).map fun x => s + x*n.toFloat
  return (← sum o.gives) - (← sum o.price) - o.seconds*wage

/-! ## Draws with a guarantee -/

/-- A draw by chance. `chance` of `parts` draws win. After `from_` misses in a row, each further miss adds `grows`. The draw number `sure` after the last win always wins. -/
structure Pull where
  name : String
  chance : Nat
  parts : Nat := 1000
  from_ : Nat := 0
  grows : Nat := 0
  sure : Nat
  price : Bill := []
  wins : Bill
  else_ : Bill := []
  deriving Repr, BEq, Inhabited

/-- The winning part of the draw after so many misses in a row. -/
def Pull.odds (p : Pull) (misses : Nat) : Nat := if p.sure ≤ misses+1 then p.parts else min p.parts (p.chance + p.grows*(misses - p.from_))
/-- The exact chance of at least `wins` wins in `draws` draws, after `missed` misses in a row. It follows the number of wins and the misses in a row together. -/
def Pull.chanceBy (p : Pull) (draws : Nat) (wins : Nat := 1) (missed : Nat := 0) : Rat := Id.run do
  let parts := max 1 p.parts
  let last := max 1 p.sure - 1
  -- Row: wins so far, at most `wins`. Column: misses in a row. All entries are whole numbers over `parts^draws`.
  let mut now : Array (Array Nat) := (Array.replicate (wins+1) (Array.replicate (last+1) 0)).modify 0 (·.set! (min missed last) 1)
  for _ in [0:draws] do
    let mut next : Array (Array Nat) := Array.replicate (wins+1) (Array.replicate (last+1) 0)
    for h : k in [0:now.size] do
      for h : m in [0:now[k].size] do
        let x := now[k][m]
        if x == 0 then continue
        let n := min parts (p.odds m)
        next := next.modify (min wins (k+1)) (·.modify 0 (· + x*n))
        next := next.modify k (·.modify (min last (m+1)) (· + x*(parts-n)))
    now := next
  return ((now.getD wins #[]).foldl (· + ·) 0 : Nat)/((parts^draws : Nat) : Rat)
/-- The exact mean number of draws for one win. -/
def Pull.mean (p : Pull) : Rat :=
  ((List.range (max 1 p.sure)).foldl (init := ((0 : Rat),(1 : Rat))) fun (sum,still) k => (sum+still,still*(1-(p.odds k : Rat)/(max 1 p.parts : Nat)))).1
/-- The least number of draws that wins with at least this chance, or `none` above `most` draws. -/
def Pull.drawsFor (p : Pull) (rate : Rat) (most : Nat := 1000) : Option Nat := Id.run do
  let mut still : Rat := 1
  for k in [0:min most (max 1 p.sure)] do
    still := still*(1-(p.odds k : Rat)/(max 1 p.parts : Nat))
    if rate ≤ 1-still then return some (k+1)
  return none

/-- The order `pull` with the name of a draw in `what`. The fact `missed:NAME` of a person counts the misses in a row, so all can read it. Events: `pulled` with the name, and `amount` 1 for a win, and
`unable` if the price is missing. -/
def pulls (l : List Pull) : Rule Unit := .of "pulls" fun w => Id.run do
  let mut out := #[]
  let mut purse := w.things
  let mut dice := w.dice "pulls"
  let mut now : List ((Id × String) × Nat) := []
  for o in w.orders do
    if o.verb != "pull" then continue
    let some p := l.find? (·.name == o.what) | continue
    let some t := w.thing? o.who | continue
    let key := s!"missed:{p.name}"
    let missed := (now.lookup (o.who,key)).getD (((t.fact? key).bind (·.toNat?)).getD 0)
    let (n,d) := dice.roll (max 1 p.parts)
    dice := d
    let win := n < p.odds missed
    let deal := gifts (some o.who) none p.price ++ gifts none (some o.who) (if win then p.wins else p.else_)
    match deal? purse deal with
    | none => out := out.push (.event {kind := "unable",who := some o.who,what := p.name})
    | some q =>
      purse := q
      let next := if win then 0 else missed+1
      now := ((o.who,key),next) :: now
      out := out.push (.pay deal #[.learn o.who key (toString next),.event {kind := "pulled",who := some o.who,at_ := t.at_,what := p.name,amount := if win then 1 else 0}])
  return out

end Gamelib.World.Rules.People
