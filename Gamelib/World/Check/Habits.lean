import Gamelib.World.Check.Seen

/-! What the players of some runs do with the choices of a game: which cards, attacks or recipes nobody takes, which one takes the place of all others, chains that do not end, seats that wait, and
goods that flood the world. Every check reads the events of `Game.look`, so it works for any rules. The design names the kinds of events that count.

Limits: the answers are about the players of the runs. If a computer player never learned to use a card, the card comes up as unused. So let players with different habits play. -/

namespace Gamelib.World.Check

/-- Choices that leave an event each time that somebody takes one, for example `swing` for attacks, `used` for skills and cards, `made` for recipes. `names` are all choices of the design, as they
stand
in the text of the event.
Nobody may take one of them more often than the share `most` of all. -/
structure Habit where
  event : String
  names : List String
  most : Rat := 3/4

/-- Choices that nobody takes, and one that takes the place of the others. -/
def Habit.faults (h : Habit) (x : Seen) : List Fault :=
  let taken := (x.what h.event).filter (h.names.contains ·.1)
  let all := (taken.map (·.2)).sum
  (if h.names.isEmpty then [⟨s!"unused {h.event}",s!"the list of choices for '{h.event}' is empty"⟩] else []) ++
  (h.names.filter fun n => !taken.any (·.1 == n)).map (fun n => ⟨s!"unused {n}",s!"nobody ever takes the choice '{n}'"⟩) ++
  if h.names.length < 2 then [] else taken.filterMap fun (n,k) =>
    if h.most*(all : Rat) < k then some ⟨s!"only {n}",s!"'{n}' makes up {k} of {all} choices of its kind, so the others hardly count"⟩ else none

/-- A run of events, one soon after the other, at the same thing. -/
structure Chain where
  at_ : World.Id
  start : Float
  count : Nat
  seconds : Float
  deriving Repr, BEq, Inhabited

/-- The chains of a run. `counts` chooses the events, and `of` tells the thing that they belong to: the target for the blows of a combo, or the doer for the acts of one turn. Two events belong to one
chain if at most `gap` seconds lie between them. -/
def Tape.chains (t : Tape) (gap : Float) (counts : Event → Bool) (of : Event → Option World.Id := (·.whom)) : List Chain := Id.run do
  let mut now : Std.HashMap World.Id Chain := {}
  let mut out := #[]
  for (at_,e) in t.events do
    if !counts e then continue
    let some i := of e | continue
    let new : Chain := {at_ := i,start := at_,count := 1,seconds := 0}
    match now[i]? with
    | none => now := now.insert i new
    | some c =>
      if at_ - (c.start + c.seconds) ≤ gap then now := now.insert i {c with count := c.count+1,seconds := at_ - c.start} else
        out := out.push c
        now := now.insert i new
  return ((out ++ now.toArray.map (·.2)).toList.mergeSort fun a b => a.start < b.start || a.start == b.start && a.at_ ≤ b.at_)

/-- Limits for chains: at most `most` events and at most `seconds`. See `Tape.chains`. A combo or a turn without an end breaks one of them. -/
structure Chains where
  name : String
  counts : Event → Bool
  of : Event → Option World.Id := (·.whom)
  gap : Float := 0.5
  most : Nat := 20
  seconds : Float := 10

/-- The longest chain that breaks a limit. -/
def Chains.faults (c : Chains) (x : Seen) : List Fault :=
  let l := x.tapes.flatMap fun t => (t.chains c.gap c.counts c.of).filter fun k => c.most < k.count || c.seconds < k.seconds
  match l.foldl (init := (none : Option Chain)) fun m k => if m.all (·.count < k.count) then some k else m with
  | some k => [⟨s!"chain {c.name}",s!"a chain of '{c.name}' has {k.count} links and lasts {k.seconds} seconds"⟩]
  | none => []

/-- The seats of a game and how long one of them may have nothing to do.
* `acts` chooses the events that show that the doer takes part, for example `used` or `swing`.
* `wait` is the longest time in seconds without such an event, as long as the thing is in the world.
* `out` is the longest time between the loss of the thing and the end of the game. -/
structure Seats where
  names : List String
  acts : Event → Bool := fun _ => true
  wait : Float := 60
  out : Float := 1e18

/-- For a thing of a run: its longest time without an act, with the begin of this time, and the time from its loss to the end of the run. -/
def Tape.idle (t : Tape) (i : World.Id) (acts : Event → Bool := fun _ => true) : (Float × Float) × Float := Id.run do
  let gone := ((t.events.find? fun (_,e) => e.kind == "gone" && e.who == some i).map (·.1)).getD t.result.seconds
  let mut best : Float × Float := (0,0)
  let mut last := 0
  for (at_,e) in t.events do
    if e.who == some i && at_ ≤ gone && e.kind != "gone" && acts e then
      if best.1 < at_ - last then best := (at_ - last,last)
      last := at_
  if best.1 < gone - last then best := (gone - last,last)
  return (best,t.result.seconds - gone)

private def whole (x : Float) : Nat := x.round.toUInt64.toNat

/-- Seats that wait too long, that are out for too long, or that no thing has. One entry for each seat. -/
def Seats.faults (s : Seats) (x : Seen) : List Fault := s.names.flatMap fun n =>
  let l := x.tapes.filterMap fun t => (t.result.last.things.findIdx? (·.name == n)).map fun i => t.idle i s.acts
  if l.isEmpty then [⟨s!"seat {n}",s!"no thing has the name '{n}'"⟩] else
  ((l.filter fun (w,_) => s.wait < w.1).take 1).map (fun ((d,a),_) => ⟨s!"wait {n}",s!"'{n}' does nothing for {whole d} seconds, from second {whole a}"⟩) ++
  ((l.filter fun (_,o) => s.out < o).take 1).map fun (_,o) => ⟨s!"out {n}",s!"'{n}' is out for the last {whole o} seconds of the game"⟩

/-- What the runs did with one good, in units for all runs together. -/
structure Traffic where
  good : String
  made : Nat
  used : Nat
  moved : Nat
  deriving Repr, BEq, Inhabited

/-- New, used and moved units of each good. `endless` and `good` of `Seen.faults` read the same numbers. -/
def Seen.traffic (x : Seen) : List Traffic :=
  let sum (f : Tape → Std.HashMap String Nat) (g : String) : Nat := x.tapes.foldl (fun n t => n + (f t).getD g 0) 0
  (x.of .good).map fun g => ⟨g,sum (·.made) g,sum (·.used) g,sum (·.moved) g⟩

/-- Goods of which much more comes into the world than goes out: more than `most` times as much, and at least `least` units. For money this is inflation. Look at a run that is as long as a session
of the
game, or at many weeks. -/
def Seen.floods (x : Seen) (goods : List String) (most : Rat := 3/2) (least : Nat := 20) : List Fault := x.traffic.filterMap fun f =>
  if goods.contains f.good && least ≤ f.made && most*(f.used : Rat) < f.made then
    some ⟨s!"flood {f.good}",s!"{f.made} units of '{f.good}' come into the world, and only {f.used} go out"⟩ else none

end Gamelib.World.Check
