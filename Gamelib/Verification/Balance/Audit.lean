import Gamelib.Verification.Balance.Stages

/-! Questions of a balance review: matchups between characters, builds that players pick or avoid, growth without a change, goals for
different players, luck and the flow of a currency. The numbers come from your simulation or from records of real players. All limits are choices of
the designer. No limit in this module is a standard. -/

namespace Gamelib.Lab
variable {A B : Type}

/-! ## Matchups -/

/-- Pairs with a rate outside the band, in the order of the input. `rate a b` is the chance that `a` wins against `b`. A character against itself does not count. -/
def lopsided [DecidableEq A] (all : List A) (rate : A → A → Rat) (band : Band) : List (A × A) :=
  all.flatMap fun a => (all.filter fun b => a ≠ b && !(band.low ≤ rate a b && rate a b ≤ band.high)).map (a,·)

theorem lopsided_nil [DecidableEq A] {all : List A} {rate : A → A → Rat} {band : Band} (h : lopsided all rate band = [])
    {a b : A} (ha : a ∈ all) (hb : b ∈ all) (other : a ≠ b) : band.low ≤ rate a b ∧ rate a b ≤ band.high := by
  have := List.map_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp h a ha)
  simpa [other] using List.filter_eq_nil_iff.mp this b hb

/-- Characters that win more than `high` against everybody else. Nobody counters them. -/
def uncountered [DecidableEq A] (all : List A) (rate : A → A → Rat) (high : Rat) : List A :=
  all.filter fun a => let others := all.filter (· ≠ a); !others.isEmpty && others.all fun b => high < rate a b

/-- Characters that win less than `low` against everybody else. -/
def outclassed [DecidableEq A] (all : List A) (rate : A → A → Rat) (low : Rat) : List A :=
  all.filter fun a => let others := all.filter (· ≠ a); !others.isEmpty && others.all fun b => rate a b < low

/-- Pairs whose two rates differ from a sum of one by more than `slack`. In a game without draws such a table has an error. -/
def inconsistent (all : List A) (rate : A → A → Rat) (slack : Rat := 0) : List (A × A) :=
  all.zipIdx.flatMap fun (a,i) => (all.zipIdx.filter fun (b,j) => i ≤ j && slack < (rate a b + rate b a - 1).abs).map fun (b,_) => (a,b)

/-! ## Builds that players pick -/

/-- A build with its won and played games. -/
structure Build where
  name : String
  won : Nat
  played : Nat
  deriving Repr, DecidableEq, Inhabited

def Build.rate (b : Build) : Rat := (b.won : Rat)/b.played

inductive Mood where
  /-- Most players pick this build. It is too strong, or players believe it. -/
  | crowded
  /-- Players win with it and seldom pick it. Show it better before you make it weaker. -/
  | hidden
  /-- Players like it and lose with it. -/
  | loved
  /-- Players seldom pick it and lose with it. -/
  | forgotten
  deriving Repr, DecidableEq

/-- Limits for the share of picks and for the win rate. A build with fewer than `least` games gets no answer about its win rate. -/
structure Taste where
  most : Rat
  rare : Rat
  rate : Band
  least : Nat := 100
  deriving Repr, DecidableEq

/-- Builds that need attention. A build can have two entries. -/
def Taste.check (t : Taste) (all : List Build) : List (String × Mood) :=
  let games := (all.map (·.played)).sum
  all.flatMap fun b =>
    let share : Rat := (b.played : Rat)/games
    let known := t.least ≤ b.played && 0 < b.played
    (if t.most < share then [(b.name,.crowded)] else []) ++
    if !known then [] else
    if share < t.rare then (if t.rate.high < b.rate then [(b.name,.hidden)] else if b.rate < t.rate.low then [(b.name,.forgotten)] else [])
    else if b.rate < t.rate.low then [(b.name,.loved)] else []

/-- Builds with too few games for an answer about the win rate. -/
def Taste.unknown (t : Taste) (all : List Build) : List String := (all.filter (·.played < t.least)).map (·.name)

/-! ## Growth -/

/-- Steps at which the power has grown by less than the factor `least` for `length` steps. The answer holds the first step of each stretch and its last one. -/
def flats (power : List Rat) (least : Rat) (length : Nat) : List (Nat × Nat) := Id.run do
  let mut out := []
  let mut from_ := 0
  let l := power.toArray
  for i in [1:l.size+1] do
    if i = l.size || (l[from_]?).getD 0 * least ≤ (l[i]?).getD 0 then
      if from_ + length < i then out := (from_,i-1) :: out
      from_ := i
  return out.reverse

/-- Steps after which the power is more than `most` times the power before. All earlier upgrades then feel useless. -/
def leaps (power : List Rat) (most : Rat) : List Nat :=
  ((power.zip (power.drop 1)).zipIdx.filter fun ((a,b),_) => a*most < b).map (·.2+1)

theorem leaps_nil {power : List Rat} {most : Rat} (h : leaps power most = []) {i : Nat} {a b : Rat} (ha : power[i]? = some a)
    (hb : power[i+1]? = some b) : b ≤ a*most := by
  have mem : ((a,b),i) ∈ (power.zip (power.drop 1)).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?,List.getElem?_zip_eq_some]
    exact ⟨ha,by simpa [Nat.add_comm] using hb⟩
  exact Rat.not_lt.mp (by simpa using List.filter_eq_nil_iff.mp (List.map_eq_nil_iff.mp h) _ mem)

/-- The value that each step of an upgrade adds for one unit of its price. Each entry holds the price of a step and the value after it, and the value before the first step is `start`.
Compare the numbers with a band: a step far above it is a must, and one far below it is a trap. A price of zero gives zero, so check prices separately. -/
def stepWorth (steps : List (Rat × Rat)) (start : Rat := 0) : List Rat :=
  ((start :: steps.map (·.2)).zip steps).map fun (before,price,after) => (after-before)/price

/-- Choices of an upgrade tree without a reason. Another choice of the same step is never worse, and it is better by more than `margin` in some case. `tree` lists for each stage the stages that can
follow it. The answer pairs each bad choice with a better one. A case is a situation of the game, for example one strong enemy or a crowd. `dead` asks for a loss in every case, so a case in which two
choices are equal silences it. This check does not have that gap. Two choices that are equal in all cases are no choice either, but this list does not show them. -/
def deadEnds (tree : List (List Nat)) (cases_ : List B) (value : Nat → B → Rat) (margin : Rat := 0) : List (Nat × Nat) :=
  (tree.flatMap fun next => next.filterMap fun a =>
    (next.find? fun b => cases_.all (fun c => value a c ≤ value b c) && cases_.any fun c => value a c + margin < value b c).map (a,·)).eraseDups

/-! ## Goals for different players -/

/-- The first position at which the sum of the income reaches the goal, counted from one. A goal of zero needs no step. -/
def reach (income : List Rat) (goal : Rat) : Option Nat :=
  let sums := income.foldl (fun (out : List Rat) x => ((out.headD 0) + x) :: out) [0]
  sums.reverse.findIdx? (goal ≤ ·)

inductive Pace where
  /-- This player never reaches the goal in the listed time. -/
  | never (player : String)
  | early (player : String)
  | late (player : String)
  /-- The slowest player needs more than the allowed multiple of the time of the fastest one. -/
  | grind (slow fast : Nat)
  deriving Repr, DecidableEq

/-- Compare the times of several players for one goal. Give the times in the same unit, such as hours of play. The unit matters: a player with half an hour a day needs more
days than a player with four hours, and not more hours. -/
def pace (times : List (String × Option Nat)) (low high : Nat) (ratio : Nat) : List Pace :=
  let known := times.filterMap (·.2)
  let slow := known.foldl max 0
  let fast := (known.min?).getD 0
  (times.flatMap fun (name,t) => match t with
    | none => [.never name]
    | some t => (if t < low then [.early name] else []) ++ if high < t then [.late name] else []) ++
  if ratio*fast < slow then [.grind slow fast] else []

/-! ## Luck -/

/-- The result of an unlucky, a usual and a lucky player: the values at `percent`, at 50 and at 100 minus `percent`. The mean hides this distance. -/
def luck (l : List Nat) (percent : Nat := 5) : Option (Nat × Nat × Nat) := do
  return (← quantile percent l,← quantile 50 l,← quantile (100-percent) l)

/-- The Gini number of a list: zero for equal shares and near one if a single player owns everything. An empty list or a sum of zero gives zero. -/
def gini (l : List Nat) : Rat :=
  let l := l.mergeSort
  let n := l.length
  -- The sorted list needs one pass in place of all pairs.
  let up : Int := (l.zipIdx.map fun (x,i) => ((2*i+1 : Nat) - (n : Int))*x).sum
  (up : Rat)/((n : Rat)*(l.sum : Nat))

/-! ## The flow of a currency -/

inductive Use where
  /-- The game makes new money, for example as a reward. -/
  | source
  /-- The game takes the money. What the player gets for it does not matter: a hat removes as much money as a potion. -/
  | sink
  /-- Players pay each other. The amount of money does not change. -/
  | trade
  deriving Repr, DecidableEq, Inhabited

/-- Money that moves in one unit of time. All streams of a list need the same unit. -/
structure Cashflow where
  name : String
  use : Use
  amount : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The money that the game adds in one unit of time. A negative number means that players get poorer. -/
def net (l : List Cashflow) : Int := (l.map fun s => match s.use with | .source => (s.amount : Int) | .sink => -(s.amount : Int) | .trade => 0).sum

/-- The share of the income that the sinks take back. Without an income the answer is zero. -/
def drained (l : List Cashflow) : Rat :=
  let sum (u : Use) : Rat := (((l.filter (·.use = u)).map (·.amount)).sum : Nat)
  sum .sink/sum .source

/-- Trade between players never changes the amount of money. -/
theorem net_trade (l : List Cashflow) (name : String) (amount : Nat) : net (⟨name,.trade,amount⟩ :: l) = net l := by simp [net]

end Gamelib.Lab
