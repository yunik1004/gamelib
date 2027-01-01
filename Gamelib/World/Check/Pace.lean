import Gamelib.Verification.Balance.Dial
import Gamelib.World.Check.Seen

/-! Read the pace of a session from its events, and compare choices with many games.

`quiet` finds long times in which nothing happens, `crowds` finds moments in which too much happens, and `stalls` finds a game that goes on without any change of its course. `Rates` plays
each choice in
each case, and tells which one is always the best, always the worst or never good enough to take. Use it for attacks, goods, cards, vehicles, sides and plans: the caller says how a choice changes the
game. All verdicts ask for a difference that luck does not explain. -/

namespace Gamelib.World.Check
open Lab (Wins Gap)

/-- The times of the events that `counts` accepts. -/
def Tape.times (t : Tape) (counts : Event → Bool) : List Float := (t.events.filter fun (_,e) => counts e).toList.map (·.1)

/-- Stretches longer than `most` seconds without an event that `counts` accepts: the begin and the end. The start and the end of the run count as events. -/
def Tape.quiet (t : Tape) (most : Float) (counts : Event → Bool := fun _ => true) : List (Float × Float) :=
  let l := 0 :: t.times counts ++ [t.result.seconds]
  (l.zip (l.drop 1)).filter fun (a,b) => most < b-a

/-- The begins of stretches of `seconds` with more than `most` events that `counts` accepts. One crowd gives one entry. -/
def Tape.crowds (t : Tape) (seconds : Float) (most : Nat) (counts : Event → Bool := fun _ => true) : List Float := Id.run do
  let l := (t.times counts).toArray
  let mut out := #[]
  for i in [0:l.size] do
    let a := l.getD i 0
    if (l.getD (i+most) 1e18) - a ≤ seconds && (out.back?).all fun b => b + seconds < a then out := out.push a
  return out.toList

/-- The time of the first event of each kind, in the order of the times. So a reader sees what comes when, for example the first hit, the first deal and the first loss. -/
def Tape.firsts (t : Tape) : List (String × Float) :=
  t.events.foldl (init := []) (fun l (at_,e) => if l.any (·.1 == e.kind) then l else (e.kind,at_) :: l) |>.reverse

/-- Stretches longer than `most` seconds at the end or in the middle, in which the standing of no side changes. Such a game is a stalemate, even if many things happen. -/
def Result.stalls (r : Result) (most : Nat) : List (Nat × Nat) := Id.run do
  let mut out := #[]
  let mut from_ := 0
  for i in [1:r.course.size+1] do
    if r.course[i]? != r.course[from_]? then
      if most < i-from_ then out := out.push (from_,i)
      from_ := i
  return out.toList

/-- Targets for the pace of a session. `counts` chooses the events that a player notices. Times are seconds.
* `quiet` is the longest time without an event, and at most `crowd` events come `within` a short time.
* `stall` is the longest time without a change of the standing.
* `shortest` and `longest` are the limits for the length of a game that comes to its end.
* At most `news` kinds of events, apart from each other by their kind and text, come for the first time within `lesson` seconds. A new player cannot learn more at once. -/
structure Pace where
  shortest : Float := 0
  longest : Float := 1e18
  news : Nat := 30
  lesson : Float := 30
  quiet : Float := 60
  crowd : Nat := 20
  within : Float := 2
  stall : Nat := 120
  counts : Event → Bool := fun _ => true

private def whole (x : Float) : Nat := x.round.toUInt64.toNat

/-- The times at which something happens for the first time in a run: each kind of event with its text, such as a new attack or a new good. -/
def Tape.news (t : Tape) (counts : Event → Bool := fun _ => true) : List (Float × String) :=
  ((t.events.filter fun (_,e) => counts e).foldl (init := (#[],({} : Std.HashSet String))) fun (l,seen) (at_,e) =>
    let k := if e.what == "" then e.kind else s!"{e.kind} {e.what}"
    if seen.contains k then (l,seen) else (l.push (at_,k),seen.insert k)).1.toList

/-- What breaks the targets, for each run. -/
def Pace.faults (p : Pace) (x : Seen) : List Fault := x.tapes.zipIdx.flatMap fun (t,k) =>
  ((t.quiet p.quiet p.counts).take 1).map (fun (a,b) => ⟨"pace quiet",s!"run {k}: nothing happens from second {whole a} to second {whole b}"⟩) ++
  ((t.crowds p.within p.crowd p.counts).take 1).map (fun a => ⟨"pace crowd",s!"run {k}: more than {p.crowd} events come within {p.within} seconds, at second {whole a}"⟩) ++
  (let l := (t.news p.counts).toArray
   (((List.range l.size).filter fun i => (l[i+p.news]?).any fun b => b.1 - (l.getD i default).1 ≤ p.lesson).take 1).map fun i =>
    ⟨"pace news",s!"run {k}: more than {p.news} things happen for the first time within {p.lesson} seconds, from second {whole (l.getD i default).1}"⟩) ++
  (if t.result.won.isNone then [] else
    if t.result.seconds < p.shortest then [⟨"pace short",s!"run {k}: the game ends after {whole t.result.seconds} seconds already"⟩] else
    if p.longest < t.result.seconds then [⟨"pace long",s!"run {k}: the game ends only after {whole t.result.seconds} seconds"⟩] else []) ++
  ((t.result.stalls p.stall).take 1).map fun (a,b) => ⟨"pace stall",s!"run {k}: the standing of no side changes from second {a} to second {b}"⟩

/-! ## Choices -/

/-- Won games of each choice in each case. The rows are the choices. A case can be a rival, a land, a number of players or a skill. -/
structure Rates where
  choices : List String
  cases_ : List String
  rows : List (List Wins)
  deriving Repr, BEq, Inhabited

/-- Play `n` games for each choice in each case. `play` tells whether the one who took the choice wins the game with this seed. -/
@[inline] def Rates.of {A B : Type} (choices : List (String × A)) (cases_ : List (String × B)) (n : Nat) (play : A → B → Nat → Bool) (tasks : Nat := 8) : Rates :=
  let jobs := (choices.flatMap fun a => cases_.map fun b => (a.2,b.2)).toArray
  let l := (Lab.sweep (jobs.size*n) (fun k => (jobs[k/max 1 n]?).any fun (a,b) => play a b (k % max 1 n)) tasks).toArray
  let wins (j : Nat) : Wins := ⟨(l.extract (j*n) ((j+1)*n)).countP id,n⟩
  ⟨choices.map (·.1),cases_.map (·.1),(List.range choices.length).map fun i => (List.range cases_.length).map fun j => wins (i*cases_.length+j)⟩

namespace Rates
variable (r : Rates)
private def cell (i j : Nat) : Wins := ((r.rows[i]?).bind (·[j]?)).getD ⟨0,0⟩
/-- The choice `a` is clearly better than `b` by more than `margin` in the case `j`. -/
private def beats (margin : Rat) (a b j : Nat) : Bool := (Gap.apart (r.cell a j) (r.cell b j)).above margin
/-- Choices that are clearly better than each other choice in every case. -/
def best (margin : Rat := 0) : List String :=
  let n := r.choices.length
  if n < 2 || r.cases_.isEmpty then [] else r.choices.zipIdx.filterMap fun (c,a) =>
    if (List.range n).all fun b => a == b || (List.range r.cases_.length).all (r.beats margin a b) then some c else none
/-- Choices that are clearly worse than one other choice in every case, with that other choice. -/
def dead (margin : Rat := 0) : List (String × String) :=
  if r.cases_.isEmpty then [] else r.choices.zipIdx.filterMap fun (c,b) =>
    (r.choices.zipIdx.find? fun (_,a) => a != b && (List.range r.cases_.length).all (r.beats margin a b)).map fun (d,_) => (c,d)

/-- Always the best, never worth it, or too few games. `games` is the least number of games for each cell. -/
def faults (margin : Rat := 0) (games : Nat := 20) : List Fault :=
  (if r.choices.length < 2 || r.cases_.isEmpty || r.rows.any (·.any (·.games < games)) then
    [⟨"choices games",s!"the comparison needs two choices, one case and {games} games for each pair"⟩] else []) ++
  (r.best margin).map (fun c => ⟨s!"best {c}",s!"'{c}' is the best choice in every case, so it is no choice"⟩) ++
  (r.dead margin).map fun (c,d) => ⟨s!"dead {c}",s!"'{c}' is worse than '{d}' in every case, so nobody should take it"⟩

/-- Choices that stand in the order of their strength, for example players from the weakest to the strongest: each one must win clearly more than the one before, over all cases. Otherwise skill
does not
count here, or a level of difficulty changes nothing. -/
def climbs (margin : Rat := 0) : List Fault :=
  let all (i : Nat) : Wins := ((r.rows[i]?).getD []).foldl (fun a b => ⟨a.won+b.won,a.games+b.games⟩) ⟨0,0⟩
  (r.choices.zip (r.choices.drop 1)).zipIdx.filterMap fun ((a,b),i) =>
    if (Gap.apart (all (i+1)) (all i)).above margin then none else some ⟨s!"climb {b}",s!"'{b}' does not win clearly more than '{a}'"⟩

/-- Cases in the order of their difficulty, for example the levels of a game. For each choice the share of wins must not rise clearly from one case to the next one, and must not fall by more than
`most`.
So a list shows levels that are too easy for their place, and a wall where players stop. -/
def steps (most : Rat := 3/10) : List Fault :=
  (r.choices.zipIdx.flatMap fun (c,i) => (r.cases_.zip (r.cases_.drop 1)).zipIdx.flatMap fun ((a,b),j) =>
    let d := Gap.apart (r.cell i j) (r.cell i (j+1))
    if d.below 0 then [(⟨s!"easier {b}",s!"'{c}' wins '{b}' more often than '{a}' before it"⟩ : Fault)] else
    if d.above most then [⟨s!"wall {b}",s!"'{b}' is much harder than '{a}' before it for '{c}'"⟩] else [])

/-- Targets for single cells: a choice, a case and the limits of its share of wins. A cell without a clear verdict is a fault too, because then the number of games is too small. -/
def inside (targets : List (String × String × Lab.Band)) : List Fault := targets.filterMap fun (c,k,b) =>
  match r.choices.idxOf? c,r.cases_.idxOf? k with
  | some i,some j => ((r.cell i j).issue? s!"{c} in {k}" b).map fun m => ⟨s!"target {c} {k}",m⟩
  | _,_ => some ⟨s!"target {c} {k}",s!"the comparison has no choice '{c}' or no case '{k}'"⟩
end Rates

/-- Targets for games between sides that should be equal. Give results of players with the same skill, with all seats or sides in the same game.
* No side wins clearly more or less than its share, by more than `margin`.
* The side that leads at the `part` of the game must not win clearly more often than `lead`. Otherwise the rest of the game decides nothing.
* At most the share `open_` of the games may end without a winner, by the clock or as a draw. -/
structure Fair where
  sides : List String
  margin : Rat := 1/10
  part : Rat := 1/2
  lead : Rat := 9/10
  open_ : Rat := 1/10
  /-- The least number of games. -/
  games : Nat := 40

/-- What breaks the targets in these results. -/
def Fair.faults (f : Fair) (l : List Result) : List Fault :=
  let share : Rat := 1/(max 1 f.sides.length : Nat)
  (if f.sides.length < 2 || l.length < f.games then [⟨"fair games",s!"a fair comparison needs two sides and {f.games} games"⟩] else []) ++
  f.sides.filterMap (fun s =>
    let w := winsOf s l
    if w.above (share+f.margin) then some ⟨s!"fair {s}",s!"'{s}' wins {w.won} of {w.games} games, and that is more than its share"⟩ else
    if w.below (share-f.margin) then some ⟨s!"fair {s}",s!"'{s}' wins {w.won} of {w.games} games, and that is less than its share"⟩ else none) ++
  (let w := leaders f.sides f.part l
   if w.above f.lead then [⟨"fair lead",s!"the side that leads after {f.part} of the game wins {w.won} of {w.games} games, so the rest decides nothing"⟩] else []) ++
  let w : Wins := ⟨l.countP fun r => r.won.all (·.isEmpty),l.length⟩
  if w.above f.open_ then [⟨"fair open",s!"{w.won} of {w.games} games have no winner"⟩] else []

end Gamelib.World.Check
