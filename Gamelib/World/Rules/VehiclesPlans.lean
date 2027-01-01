import Gamelib.World.Rules.VehiclesTools

/-! Plans for the stops of a race: which tire, for how many laps, with how much fuel.

`Book` holds what a team knows about its vehicle. `Book.plan` finds the fastest plan for the laps that are left, also from the middle of a race on used tires, in the dry or in the rain. `Book.field`
plays a whole race from lap times only, with vehicles that cannot pass each other freely. The rule `stops` is the chief of a team: once in each lap it makes the plan again, and it gives the order
`pit` when the best plan stops now. So it also answers to rain and to tires that wore out too early.

Limits: the plan does not know the others. The team does not know how long rain lasts: it takes the present weather for all laps that are left. -/

namespace Gamelib.World.Rules.Vehicles

/-- A tire in the book. `dry` and `wet` are the seconds that it loses in a lap in this weather, and `wear` is a table from its age in laps to more seconds. It does not last more than `most` laps. -/
structure Rubber where
  name : String
  dry : Float := 0
  wet : Float := 0
  wear : List (Float × Float) := []
  most : Nat := 1000
  deriving Repr, BEq, Inhabited

/-- What a team knows. `lap` is the seconds of a lap with an empty tank. A kilogram of fuel costs `load` seconds in a lap, and a lap burns `burn` kilograms. A stop loses `loss` seconds, and `pour`
is the kilograms in a second. Without `pour` the vehicle starts with all its fuel. The rules ask for at least `kinds` different tires in the dry. -/
structure Book where
  lap : Float
  tires : List Rubber
  load : Float := 0
  burn : Float := 0
  loss : Float := 20
  pour : Float := 0
  kinds : Nat := 1
  deriving Repr, BEq, Inhabited

/-- The seconds and the stints of a plan, each with its tire and its laps. -/
structure PitPlan where
  time : Float
  stints : List (String × Nat)
  deriving Repr, BEq, Inhabited

/-- The seconds of one lap on a tire of some age with some fuel. -/
def Book.lapOf (b : Book) (r : Rubber) (age : Nat) (fuel : Float) (wet : Bool) : Float := b.lap + (if wet then r.wet else r.dry) + table r.wear age.real + b.load*fuel

/-- The fastest plan for some laps. `now` is the present tire with its age in laps and the kilograms of fuel, and its first stint can have zero laps. Without an answer, no plan keeps the rules. -/
def Book.plan (b : Book) (laps : Nat) (now : Option (String × Nat × Float) := none) (wet : Bool := false) : Option PitPlan := Id.run do
  let tires := b.tires.toArray
  let sets := 2^tires.size
  let count (s : Nat) : Nat := (List.range tires.size).countP fun k => s.testBit k
  let kinds := if wet then 1 else min b.kinds tires.size
  let better (x y : Option PitPlan) : Option PitPlan := match x,y with | some p,some q => if q.time < p.time then y else x | none,_ => y | _,none => x
  -- The seconds of the laps after a stop, for each number of laps that are left and each set of used tires.
  let mut best : Array (Array (Option PitPlan)) := #[(Array.range sets).map fun s => if kinds ≤ count s then some ⟨0,[]⟩ else none]
  let stint (r : Rubber) (age left : Nat) (fuel : Option Float) (next : Nat → Option PitPlan) : Option PitPlan := Id.run do
    let mut time : Float := 0
    let mut found := none
    let after (n : Nat) (time : Float) : Option PitPlan := (next (left-n)).map fun p => ⟨time + p.time,(r.name,n) :: p.stints⟩
    for n in [1:min left (r.most - age)+1] do
      if fuel.any fun f => f < n.real*b.burn then break
      -- With refuelling, a longer stint carries one lap more of fuel through all of its laps.
      let extra := match fuel with
        | some f => b.lapOf r (age+n-1) (f - n.real*b.burn) wet
        | none => if 0 < b.pour then b.lapOf r (age+n-1) 0 wet + b.load*b.burn*(n-1).real + b.burn/b.pour else b.lapOf r (age+n-1) (b.burn*(left-n).real) wet
      time := time + extra
      found := better found (after n time)
    return found
  for left in [1:laps+1] do
    best := best.push ((Array.range sets).map fun s => (List.range tires.size).foldl (init := none) fun m k =>
      better m ((stint (tires.getD k default) 0 left none fun l => (best.getD l #[]).getD (s ||| 2^k) none).map fun p => {p with time := p.time + b.loss}))
  let fresh (s : Nat) : Option PitPlan := (best.getD laps #[]).getD s none
  match now with
  | none => return (fresh 0).map fun p => {p with time := p.time - b.loss}
  | some (name,age,fuel) =>
    let some k := b.tires.findIdx? (·.name == name) | return fresh 0
    let fuel := if 0 < b.pour then some fuel else if fuel < laps.real*b.burn - 1e-6 then some fuel else none
    return better ((fresh (2^k)).map fun p => {p with stints := (name,0) :: p.stints}) (stint (tires.getD k default) age laps fuel fun l => (best.getD l #[]).getD (2^k) none)

/-- The times of a race of some laps, from a pace in seconds for each lap and the stints of each vehicle. The first one starts in front, and the others start `row` seconds apart. Somebody behind
stays `near` seconds behind, unless the lap is at least `pass` seconds faster. -/
def Book.field (b : Book) (laps : Nat) (cars : Array (Float × List (String × Nat)))
    (row : Float := 0.3) (near : Float := 0.6) (pass : Float := 0.8) (wet : Nat → Bool := fun _ => false) : Array Float := Id.run do
  let mut times := cars.mapIdx fun k _ => row*k.real
  for l in [0:laps] do
    let lap := cars.map fun (pace,stints) =>
      let rec go (from_ : Nat) : List (String × Nat) → Float
        | [] => b.lap*2
        | (n,k) :: more => if l < from_ + k then
            let r := (b.tires.find? (·.name == n)).getD default
            let fuel := if 0 < b.pour then b.burn*(from_ + k - l - 1).real else b.burn*(laps - l - 1).real
            b.lapOf r (l - from_) fuel (wet l) + (if l == from_ && 0 < l then b.loss + (if 0 < b.pour then k.real*b.burn/b.pour else 0) else 0)
          else go (from_ + k) more
      pace + go 0 stints
    let order := (Array.range cars.size).qsort fun i j => times.getD i 0 < times.getD j 0
    let mut next := times
    let mut ahead : List (Float × Float) := []
    for i in order do
      let mine := lap.getD i 0
      let mut t := times.getD i 0 + mine
      for (at_,theirs) in ahead do if t < at_ + near && theirs - mine < pass then t := at_ + near
      next := next.set! i t
      ahead := (t,mine) :: ahead
    times := next
  return times

/-- What the chief of a team keeps in mind: the lap of the present tires, and the lap of the last plan. -/
structure PitMind where
  who : Id
  fitted : Nat := 0
  done : Option Nat := none
  deriving Repr, Inhabited

/-- The chief of each racer with the stat `plans`. It makes the plan after `calls` gates of each lap. The order `pit` has the tire and the kilograms of fuel with `spare` laps more. A vehicle without
the fact `tire` gets it from the first plan. -/
def stops (b : Book) (calls : Nat := 0) (fuel : String := "fuel") (spare : Float := 0.5) : Rule (List PitMind) := .keep "stops" (fun _ => []) fun w old => Id.run do
  let mut out := #[]
  let mut next := []
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.base "plans" ≤ 0 then continue
    let some gates := (t.fact? "course").map fun c => (gatesOf w c).size | continue
    let some m := t.meter? "gates" | continue
    if gates == 0 then continue
    let count := m.value.toUInt64.toNat
    let lap := count/gates
    let all := m.most.toUInt64.toNat/gates
    let mut s := (old.find? (·.who == i)).getD {who := i}
    if w.events.any fun e => e.kind == "fitted" && e.who == some i then s := {s with fitted := lap}
    let wet := !(w.areasAt "wet" t.at_).isEmpty
    if count % gates == calls % gates && s.done != some lap && lap < all then
      s := {s with done := some lap}
      match t.fact? "tire" with
      | none => if let some ((n,_) :: _) := (b.plan all none wet).map (·.stints) then out := out.push (.learn i "tire" n)
      | some tire =>
        let has := match t.meter? fuel with | some x => x.value | none => 1e9
        if let some (_ :: (n,k) :: _) := ((b.plan (all-lap) (some (tire,lap - s.fitted,has)) wet).filter fun p => p.stints.head?.any (·.2 == 0)).map (·.stints) then
          out := out.push (.order {who := i,verb := "pit",what := n,amount := b.burn*((if 0 < b.pour then k.real else (all-lap).real) + spare)})
    next := s :: next
  return (out,next)

end Gamelib.World.Rules.Vehicles
