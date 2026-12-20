import Lean.Elab.Command
import Gamelib.Core.Budget
import Gamelib.Verification.Orbit

namespace GamelibTest.Orbit
open Gamelib

private def next (n : Nat) : Except Unit Nat :=
  if n == 6 then .error () else .ok (if n == 4 then 2 else n+1)

#guard Orbit.scan next 0 4 == .cutoff 4
#guard Orbit.scan next 0 5 == .cycle 2 5 2
#guard Orbit.scan next 0 100000 == .cycle 2 5 2
#guard Orbit.scan next 5 1 == .cutoff 6
#guard Orbit.scan next 5 2 == .stopped 1 6 ()
#guard Orbit.scan next 6 0 == .cutoff 6
#guard Orbit.scan next 6 1 == .stopped 0 6 ()
#guard Orbit.scan (fun n => (.ok (n+1) : Except Unit Nat)) 0 20000 == .cutoff 20000

-- Enumerate the state at each index from scratch and compare all earlier indices.
private def reference (step : Nat → Except Unit Nat) (start limit : Nat) : Orbit.Result Nat Unit :=
  Id.run do
    for j in [:limit+1] do
      let .ok s := Orbit.after step start j | continue
      for i in [:j] do
        if (Orbit.after step start i).toOption == some s then return .cycle i j s
      if j == limit then return .cutoff s
      if let .error e := step s then return .stopped j s e
    return .cutoff start

private def graph (code s : Nat) : Except Unit Nat :=
  let v := code / (5^s) % 5
  if v == 4 then .error () else .ok v

private def read (t : Orbit.Table Nat Unit) (n : Nat) :=
  (t.get? n).map Except.toOption

private def cycleTable := Orbit.prepare next 0 5
private def stoppedTable := Orbit.prepare next 5 2
private def cutoffTable := Orbit.prepare next 5 1
private def initialOnly := Orbit.prepare next 6 0
#guard cycleTable.states == #[0,1,2,3,4]
#guard read cycleTable (10^100) == some (some 4)
#guard read cycleTable (10^100+1) == some (some 2)
#guard read stoppedTable 1 == some (some 6)
#guard read stoppedTable 2 == some none
#guard read stoppedTable (10^100) == some none
#guard read cutoffTable 1 == some (some 6)
#guard read cutoffTable 2 == none
#guard read initialOnly 0 == some (some 6)
#guard read initialOnly 1 == none

private def change (s : Nat) : Int := if s == 3 then 7 else -2
private def income := cycleTable.totals change
private def stopped := stoppedTable.totals change
private def noMoves := (Orbit.prepare next 6 1).totals change
private def shortRun := (Orbit.prepare next 0 2).totals change
private def noTicks := (Orbit.prepare next 0 0).totals change
#guard income.sums == #[0,-2,-4,-6,1,-1]
#guard income.get? (2 + 3*10^30) == some (3*10^30-4)
#guard income.get? (3 + 3*10^30) == some (3*10^30-6)
#guard (cycleTable.totals (fun _ => -1)).get? (10^30) == some (-(10^30))
#guard stopped.get? 1000 == some (-2)
#guard noMoves.get? 1000 == some 0
#guard (cutoffTable.totals change).get? 1 == some (-2)
#guard (cutoffTable.totals change).get? 2 == none

private def directTotal (code start count : Nat) : Int := Id.run do
  let mut current := start
  let mut balance := 0
  for _ in [:count] do
    let .ok t := graph code current | break
    balance := balance + change current
    current := t
  return balance

#guard income.reserve == .sufficient 6
#guard (cycleTable.totals (fun s => if s == 3 then 4 else -2)).reserve == .sufficient 6
#guard (cycleTable.totals (fun s => if s < 2 then 1000 else -2)).reserve == .draining 6 3
#guard (cycleTable.totals (fun _ => 0)).reserve == .sufficient 0
#guard stopped.reserve == .sufficient 2
#guard noMoves.reserve == .sufficient 0
#guard shortRun.reserve == .cutoff 4
#guard noTicks.reserve == .cutoff 0

#guard income.reserve.canFund? 5 == some false
#guard income.reserve.canFund? 6 == some true
#guard shortRun.reserve.canFund? 3 == some false
#guard shortRun.reserve.canFund? 4 == none
#guard noTicks.reserve.canFund? 0 == none
#guard noMoves.reserve.canFund? 0 == some true
#guard (cycleTable.totals (fun _ => -1)).reserve.canFund? (10^30) == some false

-- Compare prefix minima with the backward reserve calculation over individual deltas.
private def referenceReserve (code start limit : Nat) (outcome : Orbit.Result Nat Unit) : Orbit.Reserve :=
  let deltas := (List.range limit).filterMap fun n =>
    match Orbit.after (graph code) start n, Orbit.after (graph code) start (n+1) with
    | .ok s, .ok _ => some (change s)
    | _, _ => none
  let need := (Budget.required deltas).toNat
  match outcome with
  | .cutoff _ => .cutoff need
  | .stopped .. => .sufficient need
  | .cycle i j _ =>
    let net := ((deltas.take j).drop i).sum
    if net < 0 then .draining (-net).toNat (j-i) else .sufficient need

#guard income.firstShortage 6 == .safe
#guard income.firstShortage 5 == .atTick 3
#guard shortRun.firstShortage 4 == .cutoff
#guard shortRun.firstShortage 3 == .atTick 2
#guard stopped.firstShortage 2 == .safe
#guard stopped.firstShortage 1 == .atTick 1
#guard (cycleTable.totals (fun _ => -1)).firstShortage (10^80) == .atTick (10^80+1)
-- A zero balance midway through a losing cycle still covers that tick.
private def dip := cycleTable.totals (fun s => if s == 3 then 3 else -2)
#guard dip.firstShortage 6 == .atTick 6
#guard dip.firstShortage (6 + 10^40) == .atTick (6 + 3*10^40)

private def firstByReplay (code start stock steps : Nat) : Option Nat := Id.run do
  let mut current := start
  let mut balance : Int := stock
  for i in [:steps] do
    let .ok t := graph code current | break
    balance := balance + change current
    if balance < 0 then return some (i+1)
    current := t
  return none


-- Share one prepared table and one reference scan per graph, start and horizon.
-- Each state has four successors and one stop option.
private def compareOrbit (code start limit : Nat) : Except String Unit := do
  let step := graph code
  let expected := reference step start limit
  unless Orbit.scan step start limit == expected do throw "scan"
  let bounded := expected matches .cutoff _
  let table := Orbit.prepare step start limit
  for n in [:9] do
    let value := if bounded && n > limit then none else some (Orbit.after step start n).toOption
    unless read table n == value do throw s!"state at tick {n}"
  let totals := table.totals change
  if limit == 4 then
    for n in [:13] do
      unless totals.get? n == some (directTotal code start n) do throw s!"total at tick {n}"
  let reserve := totals.reserve
  unless reserve == referenceReserve code start limit expected do throw "reserve"
  -- A losing cycle cannot contain the +7 state. After at most one credit,
  -- each tick costs two units, so 24 ticks cover every listed opening balance.
  for stock in [0,1,2,7,12] do
    let shortage := match firstByReplay code start stock (if bounded then limit else 24) with
      | some n => Orbit.Shortage.atTick n
      | none => if bounded then .cutoff else .safe
    let funded := match shortage with
      | .atTick _ => some false
      | .safe => some true
      | .cutoff => none
    unless totals.firstShortage stock == shortage do throw s!"shortage with stock {stock}"
    unless reserve.canFund? stock == funded do throw s!"funding with stock {stock}"

run_cmd do
  for code in [:625] do
    for start in [:4] do
      for limit in [:6] do
        if let .error reason := compareOrbit code start limit then
          throwError "Graph {code}, start {start}, limit {limit} failed {reason}"

end GamelibTest.Orbit
