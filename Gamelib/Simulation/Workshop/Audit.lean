import Gamelib.Simulation.Workshop.Limits
import Gamelib.Simulation.Workshop.Round
import Gamelib.Verification.Balance.Stages

/-! Questions of a designer about a workshop: scores for each size of a team, stars, bottlenecks, workers without a use, fixed roles, narrow cells and the order of the
lessons. All rates come from simulated teams, so they compare designs and do not predict real players. -/

namespace Gamelib.Workshop

/-- The mean of a number over all rounds, or zero without a round. -/
def meanOf (l : List Round) (f : Round → Int) : Rat := Lab.mean (l.map fun x => (f x : Rat))

def meanScore (l : List Round) : Rat := meanOf l (·.score)

/-! ## Stars -/

/-- The least score for each star, in rising order. -/
abbrev Stars := List Nat

/-- The number of stars for a score. -/
def starsFor (s : Stars) (score : Int) : Nat := s.countP fun (n : Nat) => (n : Int) ≤ score

theorem starsFor_le (s : Stars) (score : Int) : starsFor s score ≤ s.length := List.countP_le_length

/-- The intended share of rounds in which a team gets at least `star` stars. -/
structure StarGoal where
  team : String
  star : Nat
  rate : Lab.Band
  deriving Repr, DecidableEq, Inhabited

/-- Goals that the rounds of the named team do not meet clearly, with the won rounds and the answer. A goal for an unknown team is unsure. -/
def starMisses (s : Stars) (teams : List (String × List Round)) (goals : List StarGoal) : List (StarGoal × Nat × Lab.Verdict) :=
  goals.filterMap fun g =>
    let l := ((teams.find? (·.1 == g.team)).map (·.2)).getD []
    let won := l.countP fun x => g.star ≤ starsFor s x.score
    let v := g.rate.judge won l.length
    if v == .inside then none else some (g,won,v)

/-- For each list of rounds, the multiple of `step` that the nearest number to `share` of 100 rounds reaches: the first star for the first team, and so on. The higher of two equally near numbers counts. Teams of the
same strength can have few different scores, so read the reached shares with `starMisses` too. Mark limits that come from here as fitted. -/
def fitStars (rows : List (List Round × Nat)) (step : Nat := 5) : Stars := rows.map fun (l,share) =>
  let step := max 1 step
  let scores := l.map (·.score.toNat)
  let off (n : Nat) : Nat := let won := 100*scores.countP (n ≤ ·); max won (share*l.length) - min won (share*l.length)
  ((List.range (scores.foldl max 0/step+1)).map (step*·)).foldl (fun best n => if off n ≤ off best then n else best) 0

/-! ## Stations and hands -/

/-- Cells on which workers waited the longest, with the mean ticks per round. -/
def jams (l : List Round) (count : Nat := 3) : List (Nat × Rat) :=
  let size := (l.head?.map (·.jams.size)).getD 0
  let sums := (List.range size).map fun c => (c,meanOf l fun x => (x.jams.getD c 0 : Nat))
  ((sums.filter (0 < ·.2)).mergeSort fun a b => b.2 ≤ a.2).take count

/-- Sizes of a team at which the last worker raises the score by less than the share `least` of the score of one worker. Nobody misses this worker.
A worker who adds nothing always counts, also if one worker scores zero or less. So scores without a round never look good. -/
def useless (scores : List Rat) (least : Rat) : List Nat :=
  ((scores.zip (scores.drop 1)).zipIdx.filter fun ((a,b),_) => b ≤ a || b - a < least*scores.headD 0).map (·.2+2)

namespace Engine
variable (r : Engine)

/-- For each kind of station with steps, the share of the round in which such a station is full and the share in which its step moves on. A station can be full with food that
waits for a worker. -/
def load (l : List Round) : List (String × Rat × Rat) :=
  let kinds := (r.shop.stations.filterMap (·.use.kind?)).eraseDups
  kinds.map fun k =>
    let own := r.shop.stations.zipIdx.filter (·.1.use.kind? == some k)
    let share (f : Round → Array Nat) := meanOf l fun x => ((own.map fun (_,i) => (f x).getD i 0).sum : Nat)
    let whole : Rat := own.length*r.shop.time
    (k,share (·.full)/whole,share (·.run)/whole)

/-- The mean gain of the score from a second station at the same place, for each named station. The same seeds play both versions. The first one gains the most. -/
def whatIf (names : List String) (c : Staff) (runs : Nat) (first : Nat := 0) : List (String × Rat) :=
  let base := meanScore (r.rounds c runs first)
  (names.map fun n => (n,meanScore ((r.shop.twin n).engine.rounds c runs first) - base)).mergeSort fun a b => b.2 ≤ a.2

/-- For each worker the mean share of the round without a job and the mean share behind a partner. -/
def idle (l : List Round) (workers : Nat) : List (Rat × Rat) :=
  (List.range workers).map fun j =>
    let share (f : Tally → Nat) := meanOf l (fun x => (f (x.workers.getD j {}) : Nat))/r.shop.time
    (share (·.idle),share (·.stuck))

/-- The mean score of teams with one to `most` workers. -/
def bySize (c : Staff) (most runs : Nat) (first : Nat := 0) : List Rat :=
  (List.range most).map fun n => meanScore (r.rounds {c with workers := n+1} runs first)

/-- Cells at which one standing worker cuts the floor. Each entry has the floor, the cell, the stations at which a worker stands there and the stations that a
partner on another cell cannot reach then. Only stations with work, and cells that reach no free neighbor station, count. A partner must wait or push past. -/
def pinches : List (Nat × Nat × List String × List String) :=
  let w := r.shop
  let long := w.stations.zipIdx.filter fun (s,_) => w.steps.any fun t => 0 < t.work && s.use.kind? == some t.at_
  w.layout.floors.toList.zipIdx.flatMap fun (f,k) =>
    let reach (f : Floor) (from_ : Nat) : Array Nat := f.ticks w #[from_]
    ((long.flatMap fun (_,i) => (f.touch.getD i #[]).toList).eraseDups).filterMap fun c =>
      let cut := {f with links := (f.links.map fun l => l.filter (·.1 != c)).setIfInBounds c #[]}
      -- Ways around the cell that are long do not count as a cut.
      let near := ((f.links.getD c #[]).map (·.1)).toList
      let groups := near.map fun a => ((List.range w.stations.length).filter fun s => (f.touch.getD s #[]).any fun q => q != c && (reach cut a).getD q noWay < noWay)
      let whole := (groups.flatten).eraseDups
      let lost := whole.filter fun s => groups.any fun g => !g.contains s
      if lost.isEmpty then none else
        some (k,c,(long.filter fun (_,i) => (f.touch.getD i #[]).contains c).map (·.1.name),lost.map fun s => ((w.stations[s]?).map (·.name)).getD "")
end Engine

/-! ## Fixed roles -/

/-- All ways to give each role to one worker so that each worker has a role. Ways that differ only in the order of the workers count once. -/
def splits (roles : List String) (workers : Nat) : List (List (List String)) :=
  let add (out : List (List (List String))) (x : String) : List (List (List String)) := out.flatMap fun teams =>
    (List.range teams.length).map (fun i => teams.modify i (· ++ [x])) ++ if teams.length < workers then [teams ++ [[x]]] else []
  (roles.foldl add [[]]).filter (·.length = workers)

/-- The names of all steps and the way to the hatch. -/
def roles (w : Workshop) : List String := w.steps.map (·.name) ++ ["serve"]

/-- The best fixed split of the roles with its mean score. A first pass with an eighth of the rounds keeps the best `keep` splits, and a second pass with `runs`
other seeds decides. With `shared` the list also holds each split in which all workers do one of the roles. If the best split beats the free plan of `c`, the team needs no talk after
the first minute. -/
def Engine.bestSplit (r : Engine) (c : Staff) (runs : Nat) (first : Nat := 0) (keep : Nat := 6) (shared : Bool := false) : List (List String) × Rat :=
  let one := splits r.shop.roles c.workers
  let all := if shared then one ++ (one.flatMap fun s => r.shop.roles.map fun x => s.map fun l => if l.contains x then l else l ++ [x]) else one
  let rank (l : List (List (List String))) (runs first : Nat) :=
    (l.map fun s => (s,meanScore (r.rounds {c with roles := s} runs first))).mergeSort fun a b => b.2 ≤ a.2
  ((rank (((rank all (max 1 (runs/8)) (first+runs)).take keep).map (·.1)) runs first).head?).getD ([],0)

/-! ## Lessons -/

/-- What a player must understand in this workshop: each kind of station with steps, food that burns, washing, belts, passing over a shelf, a floor in two parts at the
start, a floor that changes, and each number of dishes above one. -/
def lessons (w : Workshop) : List String :=
  -- Washing turns something that comes back into an item of a stack.
  let washing (s : Step) := s.inputs.all fun (i,_) => w.dishes.any (·.returns == some i)
  let first := w.layout.floors.getD (((w.layout.spans[0]?).map (·.2.1)).getD 0) default
  let far (cells goals : Array Nat) : Nat := cells.foldl (fun m c => let d := first.ticks w #[c]; goals.foldl (fun m q => max m (d.getD q 0)) m) 0
  let split := first.touch.any fun a => a.any fun c => let d := first.ticks w #[c]; first.touch.any fun b => !b.isEmpty && b.all fun q => noWay ≤ d.getD q 0
  let pass := split || w.stations.zipIdx.any fun (s,i) => let t := first.touch.getD i #[]; s.use.shelf? && passGap*w.pace ≤ far t t
  ((w.steps.filter (!washing ·)).map (·.at_)).eraseDups ++ (if w.steps.any washing then ["washing"] else []) ++
  (if w.steps.any (·.spoils.isSome) then ["food burns"] else []) ++ (if w.stations.any (·.use matches .belt ..) then ["belt"] else []) ++
  (if split then ["split floor"] else []) ++ (if pass then ["passing"] else []) ++ (if 1 < w.layout.spans.size then ["changing floor"] else []) ++
  ((List.range (w.dishes.length - 1)).map fun n => s!"{n+2} dishes")

/-- The new lessons of each level in the order of play. -/
def fresh (l : List (String × Workshop)) : List (String × List String) :=
  (l.foldl (init := (([] : List (String × List String)),([] : List String))) fun (out,known) (name,w) =>
    let new := w.lessons.filter (!known.contains ·)
    (out ++ [(name,new)],known ++ new)).1

/-- Levels with more than `most` new lessons, and levels after the first one with none. -/
def crowdedLessons (l : List (String × Workshop)) (most : Nat := 2) : List String :=
  ((fresh l).zipIdx.filter fun ((_,new),i) => most < new.length || (new.isEmpty && 0 < i)).map (·.1.1)

/-! ## Orders in time -/

/-- The mean ticks for one single dish from an empty workshop with a team, or `none` if some round does not finish it. The orders wait without an end. -/
def alone? (w : Workshop) (dish : String) (c : Staff := {workers := 1}) : Option Nat :=
  match w.dishes.find? (·.item == dish) with
  | none => none
  | some d =>
    let one := {w with dishes := [{d with patience := w.time+1}],stream := {every := w.time+1,least := 1,most := 1}}
    ((one.engine.play c 0).waits[0]?).map (·.2)

/-- Dishes with an order that nobody can make in time from an empty workshop, and dishes that this team does not make in time. The first list uses the lower limit
`Engine.lead`, and the second one a simulated team. -/
def late (w : Workshop) (c : Staff := {workers := 1}) : List String × List String :=
  let r := w.engine
  ((w.dishes.filter fun d => d.patience < r.lead d.item).map (·.item),(w.dishes.filter fun d => (w.alone? d.item c).all (d.patience ≤ ·)).map (·.item))

end Gamelib.Workshop
