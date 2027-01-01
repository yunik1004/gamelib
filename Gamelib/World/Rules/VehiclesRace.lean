import Gamelib.World.Rules.VehiclesTools
import Gamelib.Time.TimeTrial

/-! Gates, laps and races for anything that moves: runners, cars, ships, riders on a slope or spacecraft.

A racer and the gates of its course share the fact `course`. The gates have the stat `gate` with the numbers 1, 2 and so on, and the last one is the finish. The first part of a gate gives its width
and height, and its first axis points the way through it. Make it not solid, or nobody gets through. Gates can move, and a fast body cannot jump over one.

The times follow `TimeTrial`, in milliseconds and between two ticks. The meter `gates` of a racer counts the gates so far, so it is full at the finish. Events: `gate` with the seconds since the
start, `lap` with the seconds of the lap, `missed`, `early` for a false start, and `finish` with the whole time and its penalties. The mark `place` is the present place, one for the leader. Before
the start, the mark `waits` holds the computer drivers back.

Limits: a racer has to take the gates in their order. Without a penalty, a missed gate stops the count until the racer comes back to it. -/

namespace Gamelib.World.Rules.Vehicles
open Blockout (Vec)

/-- The rules of a race. With `flying` the clock of each racer starts at the first pass of the finish gate, and otherwise at the second `start` of the world. A racer who passes a gate at most
`beside` meters beside it gets `penalty` seconds, and the next gate counts. With `early`, a racer who moves in the last three seconds before the start gets so many seconds more. Racers behind the
leader get up to the part `help` more force, in full at `far` meters behind. -/
structure Contest where
  laps : Nat := 1
  start : Float := 0
  flying : Bool := false
  penalty : Option Float := none
  beside : Float := 15
  early : Option Float := none
  help : Float := 0
  far : Float := 150
  deriving Repr, BEq, Inhabited

/-- What the rule remembers of a racer: the last place, the times, the clock of the last crossing in milliseconds and the penalties. -/
structure RaceEntry where
  who : Id
  at_ : Vec
  run : Option (TimeTrial.State Nat)
  last : Float
  first : Float
  fines : Float := 0
  missed : Nat := 0
  from_ : Vec := {}
  jumped : Bool := false
  deriving Inhabited

/-- A step from `p` to `q` crosses the gate: the part of the step, and whether it went through the gate and not beside it. -/
def crosses (gate : Thing) (p q : Vec) (beside : Float := 0) : Option (Float × Bool) :=
  let (a,b) := (gate.frame.toLocal p,gate.frame.toLocal q)
  if 0 ≤ a.x || b.x < 0 then none else
  let k := a.x/(a.x - b.x)
  let c := a + (b - a).scale k
  let half : Vec := match (gate.parts.getD 0 {shape := .box ⟨0,2,2⟩}).shape with
    | .box s => s.scale 0.5
    | .cylinder r _ | .capsule r _ | .ball r => ⟨r,r,r⟩
    | .hills .. => ⟨0,1,1⟩
  if c.z.abs ≤ half.z && c.y.abs ≤ half.y then some (k,true) else if c.y.abs ≤ half.y + beside then some (k,false) else none

/-- The course as a trial with numbered gates and the finish. -/
def trialOf (gates laps : Nat) : TimeTrial Nat := {gates := List.range (gates-1),laps := max 1 laps,positive := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 laps)}

def race (c : Contest := {}) : Rule (Array RaceEntry) := .keep "race" (fun _ => #[]) fun w old => Id.run do
  let mut out := #[]
  let mut next := #[]
  let mut ranks : Array (Id × String × Float) := #[]
  let mut known : List (String × Array (Array (Id × Thing))) := []
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || 0 < t.base "gate" || t.facts.isEmpty then continue
    let some course := t.fact? "course" | continue
    if known.all (·.1 != course) then known := (course,gatesOf w course) :: known
    let gates := (known.lookup course).getD #[]
    if gates.isEmpty then continue
    let all := (max 1 c.laps)*gates.size
    let mut e := (old.find? (·.who == i)).getD {who := i,at_ := t.at_,run := if c.flying then none else some (trialOf gates.size c.laps).start,last := c.start,first := c.start}
    if (t.meter? "gates").isNone then out := out.push (.meter i "gates" (some ⟨0,all.real,0⟩))
    let (p,q) := (e.at_,t.at_)
    e := {e with at_ := q}
    let mut count := 0
    if w.time < c.start then
      out := out.push (.mark {who := i,stat := "waits",plus := 1})
      if w.time < c.start - 3 || e.from_ == {} then e := {e with from_ := q}
      else if let some f := c.early then if !e.jumped && 0.5 < (q - e.from_).length then
        e := {e with jumped := true,fines := e.fines + f}
        out := out.push (.event {kind := "early",who := some i,at_ := q,amount := f,what := course})
      next := next.push e
      continue
    match e.run with
    | none => if let some (k,true) := (gates.back?.getD #[]).findSome? fun (_,g) => crosses g p q then
        let now := w.time - w.tick*(1-k)
        e := {e with run := some (trialOf gates.size c.laps).start,last := now,first := now}
        out := out.push (.event {kind := "gate",who := some i,at_ := q,what := course})
    | some s =>
      count := all - s.pending.length
      if let some m := s.next then
        let g := match m with | .gate k => k | .finish => gates.size-1
        -- Of some gates with one number, a clean pass counts first.
        let hits := (gates.getD g #[]).filterMap fun (gi,gate) => (crosses gate p q (if c.penalty.isSome then c.beside else 0)).map fun x => (gi,x)
        if let some (gi,(k,through)) := (hits.find? (·.2.2)).or hits[0]? then
          if through || c.penalty.isSome then
            let now := w.time - w.tick*(1-k)
            let s := s.cross ⟨(1000*(now - e.last)).round.toUInt64.toNat,m⟩
            e := {e with run := some s,last := now}
            count := count + 1
            if !through then
              e := {e with fines := e.fines + c.penalty.getD 0,missed := e.missed+1}
              out := out.push (.event {kind := "missed",who := some i,whom := some gi,at_ := q,amount := c.penalty.getD 0,what := course})
            else out := out.push (.event {kind := "gate",who := some i,whom := some gi,at_ := q,amount := now - e.first,what := course})
            out := out.push (.fill i "gates" 1)
            if m == .finish then out := out.push (.event {kind := "lap",who := some i,at_ := q,amount := ((s.completedRev.head?).getD 0).real/1000,what := course})
            if s.next.isNone then out := out.push (.event {kind := "finish",who := some i,at_ := q,amount := s.elapsed.real/1000 + e.fines,what := course})
    -- The way so far, in gates and then in meters to the next gate.
    let goal := (gates[count % gates.size]?).map fun l => (nearestGate l q).2.at_
    let score := if e.run.any (·.next.isNone) then 1e9 - (e.last + e.fines) else count.real*1e5 - ((goal.map fun g => (g - q).length).getD 0)
    ranks := ranks.push (i,course,score)
    next := next.push e
  for (i,course,x) in ranks do
    let (place,lead) := ranks.foldl (init := (1,x)) fun (n,m) (_,k,y) => if k == course && x < y then (n+1,max m y) else (n,m)
    out := out.push (.mark {who := i,stat := "place",plus := place.real})
    if 0 < c.help && lead < 1e8 then
      let gap := ((lead - x)/1e5).floor*c.far + ((lead - x) - ((lead - x)/1e5).floor*1e5)
      out := out.push (.mark {who := i,stat := "drive",times := 1 + c.help*bound 0 1 (gap/c.far)})
  return (out,next)

end Gamelib.World.Rules.Vehicles
