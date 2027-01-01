import Gamelib.Core.Foundation.Types

/-! Check whether a choice of the player is a real choice, and whether a loop of tries keeps its pull. A game can be fair and complete and still offer decisions
that nobody has to think about: a safe way that pays nothing, a pot that everybody takes to the end, one upgrade of three that is always the best.
The functions compare numbers that your trials give. They do not measure fun. -/

namespace Gamelib.Lab

/-! ## A choice between several ways -/

/-- One way to go on, such as the safe road, the risky road or one of three upgrades. `worth` holds its mean result for each kind of player or situation. All ways of a
choice use the same order. -/
structure Way where
  name : String
  worth : List Rat
  deriving Repr, DecidableEq, Inhabited

/-- The result of a way in one situation. Without a number the way is not open there. -/
def Way.at? (w : Way) (i : Nat) : Option Rat := w.worth[i]?

/-- The ways that are at most `margin` behind the best one in situation `i`. -/
def choices (ways : List Way) (i : Nat) (margin : Rat := 0) : List String :=
  (ways.filter fun w => (w.at? i).any fun x => ways.all fun v => (v.at? i).all (· ≤ x+margin)).map (·.name)

/-- The number of situations: the longest list of results. -/
def situations (ways : List Way) : Nat := (ways.map (·.worth.length)).foldl max 0

/-- A difference between two rates, each from `games` independent games, that chance alone seldom passes, rounded up to a thousandth. `z` counts standard deviations, and the largest one belongs to a rate
of one half. Use it as the `margin` of `unused`, so a way that only had bad luck is not called useless. A way that is worse by less than this stays hidden, so play more games to find it. The result is never above one. -/
def noise (games : Nat) (z : Rat := 5/2) : Rat :=
  let k : Nat := ((List.range 1000).find? fun (k : Nat) => z*z*1000000 ≤ ((2*games*k*k : Nat) : Rat)).getD 1000
  k/1000

/-- Ways that are a good choice in no situation, such as a safe road that is never worth it. For rates from trials, let `margin` be `noise games`. -/
def unused (ways : List Way) (margin : Rat := 0) : List String :=
  (ways.map (·.name)).filter fun n => (List.range (situations ways)).all fun i => !(choices ways i margin).contains n

/-- The one way that is the only good choice in every situation. Then the player has nothing to decide. -/
def obvious? (ways : List Way) (margin : Rat := 0) : Option String :=
  if ways.length < 2 || situations ways = 0 then none else
  (ways.map (·.name)).find? fun n => (List.range (situations ways)).all fun i => choices ways i margin == [n]

private def picks {A : Type} : Nat → List A → List (List A)
  | 0,_ => [[]]
  | _+1,[] => []
  | n+1,a :: l => (picks n l).map (a :: ·) ++ picks (n+1) l

/-- The offers of `size` ways in which one way is the only good choice in every situation. Use this for a game that offers some of many upgrades: `obvious?` over all upgrades finds nothing as soon as the
two best ones change places, while most offers still answer themselves. Let a situation be what the player owns already. -/
def dullOffers (ways : List Way) (size : Nat := 3) (margin : Rat := 0) : List (List String) :=
  ((picks size ways).filter fun offer => (obvious? offer margin).isSome).map (·.map (·.name))

/-- The last number is greater than each earlier one by at least `gap`, and there is an earlier one. Give the share of lost tries for each level or stretch. So the climax comes from trials, while
`Flow.climax` reads the plan of the designer. The list can also hold counts, such as the lost games that ended in each stretch: then the last stretch must hold the most, and `gap` is a number of games.
Counts and shares can disagree, because fewer games reach a late stretch. -/
def endsHighest (l : List Rat) (gap : Rat := 0) : Bool := match l.reverse with
  | last :: rest@(_ :: _) => rest.all fun x => x < last && x+gap ≤ last
  | _ => false

/-! ## Take the prize now, or risk it -/

/-- One more step for a greater prize. `chance` is the chance to pass it, and `pot` is the whole prize after it. -/
structure Pot.Step where
  chance : Rat
  pot : Rat
  deriving Repr, DecidableEq, Inhabited

/-- A prize that grows with each step. The player can take it after each step. A failed step ends the round and leaves the share `keep` of the pot before it. -/
structure Pot where
  start : Rat := 0
  steps : List Pot.Step
  keep : Rat := 0
  deriving Repr, DecidableEq, Inhabited

namespace Pot

/-- The mean prize of a player who wants to pass `k` steps and then takes the pot. After the last step it takes the pot at once. -/
def worth (p : Pot) (k : Nat) : Rat :=
  let (reach,pot,lost) := (p.steps.take k).foldl (fun (reach,pot,lost) s => (reach*s.chance,s.pot,lost+reach*(1-s.chance)*p.keep*pot)) ((1 : Rat),p.start,(0 : Rat))
  reach*pot+lost

/-- The fewest steps with the highest mean prize. -/
def best? (p : Pot) : Option Nat := (List.range (p.steps.length+1)).find? fun k => (List.range (p.steps.length+1)).all fun j => p.worth j ≤ p.worth k

/-- No other number of steps gives a higher mean prize. -/
theorem best?_max {p : Pot} {k j : Nat} (h : p.best? = some k) (hj : j ≤ p.steps.length) : p.worth j ≤ p.worth k := by
  have := List.find?_some h
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at this
  exact this j (by omega)

inductive Issue where
  /-- No step at all, a chance below zero or above one, or a share `keep` outside of this range. -/
  | malformed
  /-- The pot does not grow at this step, counted from one. -/
  | flat (step : Nat)
  /-- No number of steps gives a higher mean prize than the start, so a careful player never starts. -/
  | never
  /-- Only the whole way gives the highest mean prize, so nobody has a reason to stop earlier. -/
  | always
  deriving Repr, DecidableEq

/-- Why the question "take it, or one step more?" is no question. The check compares mean prizes. Ask it for each skill of a player: a step that an expert always takes
can be a hard decision for a beginner. -/
def issues (p : Pot) : List Issue :=
  let inside (x : Rat) : Bool := 0 ≤ x && x ≤ 1
  if p.steps.isEmpty || !inside p.keep || p.steps.any fun s => !inside s.chance then [.malformed] else
  let pots := p.start :: p.steps.map (·.pot)
  (((pots.zip (pots.drop 1)).zipIdx 1).filterMap fun ((a,b),i) => if b ≤ a then some (.flat i) else none) ++
  match p.best? with
  | some 0 => [.never]
  | some k => if k = p.steps.length then [.always] else []
  | none => []

end Pot

/-! ## Defeat and the next try -/

/-- A lost try. `reached` is the way to the goal from zero to one. `played` counts the seconds of the try, `back` the seconds from the defeat until the
player acts again, and `again` the seconds that the next try needs to come back to the place of the defeat. -/
structure Defeat where
  reached : Rat
  played : Rat
  back : Rat := 0
  again : Rat := 0
  deriving Repr, DecidableEq, Inhabited

namespace Defeat

/-- The share of the defeats that came at `least` of the way or later. With almost none, nobody feels near the goal. With almost all, only the end is hard. -/
def close (l : List Defeat) (least : Rat := 4/5) : Rat := (l.countP fun d => least ≤ d.reached : Nat)/(max 1 l.length : Nat)

/-- The part of the whole time that a losing player waits or repeats a known part. In a game with many posts, a try is the way since the last post, so nearly all of it repeats and this share is always
near one. There, limit the seconds `back+again` of the worst post. -/
def wasted (l : List Defeat) : Rat :=
  let sum (f : Defeat → Rat) := (l.map f).sum
  let lost := sum fun d => d.back+min d.again d.played
  let all := sum fun d => d.back+d.played
  if all = 0 then 0 else lost/all

/-- The longest time from a defeat until the player stands at its place again. It finds the worst save point, which `wasted` hides in a mean. Without defeats it is zero. -/
def slowest (l : List Defeat) : Rat := (l.map fun d => d.back+d.again).foldl max 0

end Defeat

/-! ## The last part of a game -/

/-- The share of a game that is left after the last useful purchase or reward. `gains` holds the times of all of them, and `length` is the time of the end in the same unit. A gain after the end does
not count. Without any gain the whole game is left, and a game without length gives zero. With a great share the player has nothing more to wish for. Decide in the design which gains are useful. -/
def wishless (gains : List Rat) (length : Rat) : Rat :=
  if length ≤ 0 then 0 else (length-(gains.filter (· ≤ length)).foldl max 0)/length

/-- The share of games whose result is still open after `step` steps. `decided` holds for each game the number of steps after which no later step changed the result, such as `Course.settled`.
Without games the share is zero. If it is near zero long before the end, the last steps do not count. -/
def undecided (decided : List Nat) (step : Nat) : Rat := (decided.countP (step < ·) : Nat)/(max 1 decided.length : Nat)

/-! ## Streaks, shared supplies and rules that meet -/

/-- A move that keeps a streak alive. `pause` is the shortest time between two uses. `stale` is the number of uses in a row after which the streak does not count it any more. -/
structure Streak.Move where
  name : String
  pause : Nat
  stale : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- The moves that keep a streak alive for ever without another move. `timer` is the time after which the streak ends, in the unit of `pause`. A hit in the last moment still counts. -/
def Streak.endless (timer : Nat) (moves : List Move) : List String := (moves.filter fun m => m.stale.isNone && m.pause ≤ timer).map (·.name)

/-- The uses of one supply that get less than `least` of it, for a supply with several uses such as energy for both healing and attacks. `spent` holds what players really spent. -/
def neglected (spent : List (String × Rat)) (least : Rat) : List String :=
  let all := (spent.map (·.2)).sum
  (spent.filter fun s => all ≤ 0 || s.2 < least*all).map (·.1)

/-- Planned failures that pay: the tries in which a player fails on purpose and still does better than with honest play, by more than `margin`. Help for a player who is behind must not
make a fall a part of the plan. `honest` is the mean result without a planned failure. -/
def feigned (honest : Rat) (tries : List (String × Rat)) (margin : Rat := 0) : List String := (tries.filter fun t => honest+margin < t.2).map (·.1)

/-- The things that touch fewer than `least` other things. Each rule names two of them, such as `("fire","grass")`. A thing without partners gives players nothing to invent. -/
def loners (things : List String) (rules : List (String × String)) (least : Nat := 2) : List String :=
  things.filter fun t => ((rules.filterMap fun (a,b) => if a == t && b != t then some b else if b == t && a != t then some a else none).filter things.contains).eraseDups.length < least

end Gamelib.Lab
