import Gamelib.Simulation.Strategy
import Gamelib.Verification.Balance.Lab
import Gamelib.World.Rule

/-! Measure fights with the real rules of a game: frame tables of attacks, a search for combos, and the payoff table of a guess. This is a tool and no rule. It plays a copy of the world with any
list of rules, so a guard, a wall,
a ship or an effect of any rule counts too.

Limits: an attacker gives one order at a time, and the other one only holds the orders in `rival`. The search tries the delays in `waits` and nothing between them, and no walk between two hits. So it
proves nothing about the combos that it did not try. The `nodes` bound its work. -/

namespace Gamelib.World.Rules.Fight

/-- Two fighters in a world with its rules. `rival` holds the orders that the second one gives in each tick, such as a guard. -/
structure Bench (σ : Type) where
  rule : Rule σ
  world : World
  a : Id
  b : Id
  rival : List Order := []

/-- One moment of the play with the memory of the rules. -/
abbrev Moment (σ : Type) := World × σ

variable {σ : Type}

/-- The start of the play. -/
def Bench.start (r : Bench σ) : Moment σ := let w := if r.world.steps == 0 then r.world.ready else r.world; (w,r.rule.start w)

/-- One tick with these orders of the first fighter. They reach the rules like the orders of a person, in the next tick. -/
def Bench.tick (r : Bench σ) (m : Moment σ) (l : List Order) : Moment σ :=
  let (c,s) := r.rule.act m.1 m.2
  let orders := l.map (fun o => Change.order {o with who := r.a}) ++ r.rival.map fun o => Change.order {o with who := r.b}
  (m.1.apply (Rule.gather (("~hand",orders.toArray) :: c)),s)

/-- Somebody can begin something now. -/
def free (w : World) (i : Id) : Bool := (w.thing? i).isSome && 0 < w.stat i "act" 1 && w.stat i "busy" ≤ 0 && 0 < w.pace i

private def met (w : World) (a b : Id) : Option String := (w.events.find? fun e => e.who == some a && e.whom == some b && ["landed","guarded","parried","evaded"].contains e.kind).map (·.kind)

/-- The result of one attack. All numbers are ticks. `startup` is the time to the meeting, `free` the time until the attacker can act again, and `edge` is how much earlier the attacker is free than
the
other one. -/
structure Row where
  order : Order
  met : Option String := none
  startup : Nat := 0
  free : Nat := 0
  edge : Int := 0
  harm : Float := 0
  deriving Repr, Inhabited

/-- Play one attack until both are free again, for at most `most` ticks. The order is given once. -/
def Bench.row (r : Bench σ) (o : Order) (most : Nat := 400) (meter : String := "health") : Row := Id.run do
  let level (w : World) : Float := ((w.things[r.b]?).map (·.level meter)).getD 0
  let mut m := r.tick r.start [o]
  let first := level m.1
  let mut row : Row := {order := o}
  let mut began := false
  let mut ta : Option Nat := none
  let mut tb : Option Nat := none
  for n in [0:most] do
    m := r.tick m []
    let w := m.1
    if w.events.any fun e => e.kind == "swing" && e.who == some r.a then began := true
    if row.met.isNone then if let some k := met w r.a r.b then row := {row with met := some k,startup := n+1}; tb := none
    if !free w r.a then ta := none else if began && ta.isNone then ta := some (n+1)
    if !free w r.b then tb := none else if tb.isNone then tb := some (n+1)
    -- An effect begins two ticks after the meeting.
    if began && ta.isSome && tb.isSome && (row.met.isNone || row.startup + 3 ≤ n) then break
  return {row with free := ta.getD most,edge := ((max (tb.getD most) row.startup : Nat) : Int) - (ta.getD most : Nat),harm := first - level m.1}

/-- A row for each order. -/
def Bench.frames (r : Bench σ) (l : List Order) (most : Nat := 400) : List Row := l.map (r.row · most)

/-- Attacks after which the other one is free so many ticks earlier that the attack `answer` arrives before the attacker can act. -/
def Bench.risky (r : Bench σ) (l : List Order) (answer : Nat) (most : Nat := 400) : List Row := (r.frames l most).filter fun x => x.met.isSome && x.edge + (answer : Int) ≤ 0

/-- One more hit of a combo. After `wait` ticks the order is given in each tick until an attack begins by it. The result is missing if no hit lands in time, or if the other one could act before. -/
def Bench.link (r : Bench σ) (m : Moment σ) (o : Order) (first : Bool) (most : Nat := 80) (wait : Nat := 0) : Option (Moment σ) := Id.run do
  let mut m := m
  let mut began := false
  for n in [0:most + wait] do
    m := r.tick m (if began || n < wait then [] else [o])
    let w := m.1
    if w.events.any fun e => e.kind == "swing" && e.who == some r.a then began := true
    match met w r.a r.b with
    | some "landed" => if began then return some m
    | some _ => return none
    | none => pure ()
    -- After a hit the effect needs two ticks to begin.
    if !first && 2 ≤ n && free w r.b then return none
  return none

/-- A combo: its orders by name, its harm, and a flag if it was longer than the search. An order that comes later has the number of its ticks after a plus, such as `hit+4`. -/
structure Combo where
  row : List String := []
  harm : Float := 0
  endless : Bool := false
  deriving Repr, Inhabited

/-- Look for the combo with the greatest harm, with at most `depth` hits and `nodes` tries. Each choice has a name. A combo is real if the other one could not act between two hits. `endless` tells
that a row reached the depth. `waits` lists the delays in ticks that the search tries for each later hit, for example `[0,2,4,6]`. Equal results of two delays count once. -/
def Bench.best (r : Bench σ) (choices : List (String × Order)) (depth : Nat := 8) (nodes : Nat := 2000) (meter : String := "health") (waits : List Nat := [0]) : Combo := Id.run do
  let level (w : World) : Float := ((w.things[r.b]?).map (·.level meter)).getD 0
  let begin_ := r.start
  let full := level begin_.1
  let mut stack : List (Moment σ × List String) := [(begin_,[])]
  let mut best : Combo := {}
  let mut endless := false
  for _ in [0:nodes] do
    let (m,l) :: rest := stack | break
    stack := rest
    if depth ≤ l.length then endless := true; continue
    for (name,o) in choices do
      let mut seen : List Nat := []
      for wait in if l.isEmpty then [0] else waits do
        if let some m := r.link m o l.isEmpty 80 wait then
          -- The order waits in the buffer of the rules anyway.
          if seen.contains m.1.steps then continue
          seen := m.1.steps :: seen
          let row := l ++ [if wait == 0 then name else s!"{name}+{wait}"]
          let harm := full - level m.1
          if best.harm < harm then best := {row,harm}
          stack := (m,row) :: stack
  return {best with endless}

/-- The ticks by which each later hit of a row can come later, up to `most`, without an end of the combo. A person needs some spare ticks. The result is missing if the row is no combo. -/
def Bench.slack (r : Bench σ) (row : List Order) (most : Nat := 20) : Option (List Nat) := do
  let first :: rest := row | some []
  let (_,out) ← rest.foldlM (init := (← r.link r.start first true,([] : List Nat))) fun (m,out) o => do
    let n ← r.link m o false
    return (n,((List.range most).takeWhile fun k => (r.link m o false 80 (k+1)).isSome).length :: out)
  return out.reverse

/-! ## Guesses -/

/-- What one side does in a guess, such as a guard, a parry, a grab or a late blow: orders with the seconds from which and to which they are given in each tick. -/
structure Script where
  name : String
  orders : List (Float × Float × Order)
  deriving Repr, BEq, Inhabited
/-- An order that is given once, after `wait` seconds. -/
def Script.once (name : String) (o : Order) (wait : Float := 0) : Script := ⟨name,[(wait,wait,o)]⟩
/-- An order that is given in each tick between two times. -/
def Script.hold (name : String) (o : Order) (from_ : Float := 0) (to : Float := 1e9) : Script := ⟨name,[(from_,to,o)]⟩
private def Script.now (s : Script) (time tick : Float) : List Order := s.orders.filterMap fun (a,b,o) =>
  if a == b then (if (time - a).abs < tick/2 then some o else none) else if a - 1e-9 ≤ time && time < b then some o else none

/-- The worth of two scripts against each other for the first side: the harm that it does, less the harm that it gets, in points of the meter. -/
def Bench.clash (r : Bench σ) (p q : Script) (seconds : Float) (meter : String := "health") : Float := Id.run do
  let level (w : World) (i : Id) : Float := ((w.things[i]?).map (·.level meter)).getD 0
  let begin_ := r.start
  let mut m := begin_
  for _ in [0:begin_.1.ticks seconds] do
    let time := m.1.time - begin_.1.time
    m := {r with rival := r.rival ++ q.now time m.1.tick}.tick m (p.now time m.1.tick)
  return (level begin_.1 r.b - level m.1 r.b) - (level begin_.1 r.a - level m.1 r.a)

/-- The payoff table of a guess, for example when somebody gets up: the real rules play each script against each other one. The numbers of the choices are their places in the lists, and the worth
is exact to one hundredth. Solve it with `Contest.pureEquilibria`, `Contest.nash` or `Lab.shares`. -/
def Bench.guess (r : Bench σ) (mine theirs : List Script) (seconds : Float) (meter : String := "health") : Contest Nat Nat :=
  let table := (Lab.parallel mine fun p => (theirs.map fun q => (r.clash p q seconds meter*100).round.toInt64.toInt).toArray).toArray
  ⟨List.range mine.length,List.range theirs.length,fun i j => let v : Rat := ((table.getD i #[]).getD j 0 : Int)/100; (v,-v)⟩

end Gamelib.World.Rules.Fight
