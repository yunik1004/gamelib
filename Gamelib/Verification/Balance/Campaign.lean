import Gamelib.Time.Recharge
import Gamelib.Verification.Balance.Lab
import Gamelib.Verification.Balance.Stages

/-! Follow players through a list of stages over days: tries, losses, stars, coins, lives that come back with time, visits that end without a life, and players who stop. The stages can be puzzle levels, maps
of a tower defense game or missions. Your simulation or a table of recorded games gives the single tries.

`Career` covers runs that repeat with permanent upgrades. Use this module if the stages have an order and each has its own difficulty. The habits and the chance to stop are guesses until you measure real players. -/

namespace Gamelib.Campaign
open Lab

/-- What the player knows before a try. Stages count from zero. -/
structure Try where
  stage : Nat
  /-- Losses in this stage since the last win. -/
  losses : Nat
  /-- The best result so far, or zero without a win. -/
  stars : Nat
  coins : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The result of one try. `cost` is what the player paid for help before or during the try. -/
structure Attempt where
  won : Bool
  seconds : Nat
  stars : Nat := 1
  pay : Nat := 0
  cost : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- A list of stages. `attempt` plays one try and also decides what the player buys. -/
structure Road where
  stages : Nat
  attempt : Try → Dice → Attempt
  /-- Stars that a stage needs before it opens. Missing entries need none. -/
  gates : List Nat := []
  /-- Lives. A loss takes one. `none` lets the player try without end. -/
  lives : Option Recharge := none
  coins : Nat := 0
  deriving Inhabited

/-- How a player spends the days. The visits share the waking time equally. -/
structure Habit where
  name : String
  visits : Nat := 2
  /-- A visit ends after the try that reaches this time. -/
  seconds : Nat := 900
  awake : Nat := 57600
  night : Nat := 28800
  /-- The chance in percent to stop for good after a loss, from the losses in this stage. -/
  stops : Nat → Nat := fun _ => 0
  deriving Inhabited

/-- One finished try. -/
structure Entry where
  day : Nat
  stage : Nat
  won : Bool
  /-- Losses in the stage before this try. -/
  losses : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The way of one player so far. -/
structure Journey where
  /-- The best stars of each stage. Zero is not won. -/
  stars : List Nat
  coins : Nat
  earned : Nat := 0
  spent : Nat := 0
  /-- Costs that the player could not pay. A result above zero shows a mistake in `attempt`. -/
  unpaid : Nat := 0
  losses : List Nat
  /-- Days that began, visits, and visits that ended because no life was left. -/
  days : Nat := 0
  visits : Nat := 0
  blocked : Nat := 0
  /-- The stage at which the player stopped for good. -/
  quit : Option Nat := none
  /-- All tries, the last one first. -/
  log : List Entry := []
  /-- Seconds of play. -/
  played : Nat := 0
  deriving Repr, DecidableEq, Inhabited

def Journey.won (j : Journey) (stage : Nat) : Bool := 0 < j.stars.getD stage 0
def Journey.done (j : Journey) : Bool := j.stars.all (0 < ·)
def Journey.tries (j : Journey) : Nat := j.log.length
/-- The longest series of losses in one stage. -/
def Journey.worst (j : Journey) : Nat := j.log.foldl (fun n e => max n (e.losses+if e.won then 0 else 1)) 0
/-- The day of the last try. -/
def Journey.lastDay (j : Journey) : Nat := (j.log.head?.map (·.day)).getD 0

namespace Road
variable (r : Road)

def start : Journey := {stars := List.replicate r.stages 0,coins := r.coins,losses := List.replicate r.stages 0}

/-- The next stage: the first one without a win. If its gate needs more stars, the player goes back to the won stage with the fewest stars. `none` is the end of the road. -/
def next? (j : Journey) : Option Nat :=
  match (List.range r.stages).find? fun s => !j.won s with
  | none => none
  | some s =>
    if r.gates.getD s 0 ≤ j.stars.sum then some s else
      ((List.range s).foldl (fun best k => match best with
        | some b => if j.stars.getD k 0 < j.stars.getD b 0 then some k else some b
        | none => some k) none).or (some s)

/-- A closed gate that the road cannot open: all earlier stages together give fewer stars, if each gives at most `most`. -/
def shut (most : Nat) : List Nat := (List.range r.stages).filter fun s => s*most < r.gates.getD s 0

/-- Write down one try. -/
def record (j : Journey) (stage : Nat) (a : Attempt) : Journey :=
  let losses := j.losses.getD stage 0
  let coins := j.coins+a.pay
  {j with
    stars := if a.won then j.stars.set stage (max (max 1 a.stars) (j.stars.getD stage 0)) else j.stars
    losses := j.losses.set stage (if a.won then 0 else losses+1)
    coins := coins-a.cost,earned := j.earned+a.pay,spent := j.spent+min a.cost coins,unpaid := j.unpaid+(a.cost-coins)
    played := j.played+a.seconds
    log := ⟨j.days,stage,a.won,losses⟩ :: j.log}

/-- No coin appears or disappears. -/
theorem record_account (j : Journey) (stage : Nat) (a : Attempt) :
    (record j stage a).coins+(record j stage a).spent+j.earned = j.coins+j.spent+(record j stage a).earned := by
  simp only [record]; omega

/-- One visit. `debt` is the time until all lives are back. A stage with a closed gate and no other stage counts as a stop. -/
def visit (h : Habit) (j : Journey) (debt time : Nat) (dice : Dice) : Nat → Journey × Nat × Nat × Dice
  | 0 => (j,debt,time,dice)
  | n+1 =>
    if h.seconds ≤ time || j.quit.isSome then (j,debt,time,dice) else
    match r.next? j with
    | none => (j,debt,time,dice)
    | some s =>
      if j.stars.sum < r.gates.getD s 0 then ({j with quit := some s},debt,time,dice) else
      if r.lives.any fun l => l.capacity*l.period < debt+l.period then ({j with blocked := j.blocked+1},debt,time,dice) else
        let (seed,dice) := dice.roll (2^50)
        let a := r.attempt ⟨s,j.losses.getD s 0,j.stars.getD s 0,j.coins⟩ (.ofSeed seed)
        let k := record j s a
        let debt := debt-a.seconds+(match r.lives with | some l => if a.won then 0 else l.period | none => 0)
        let (stop,dice) := dice.chance (if a.won then 0 else h.stops (k.losses.getD s 0))
        visit h (if stop then {k with quit := some s} else k) debt (time+max 1 a.seconds) dice n

/-- Days of play, until the road ends or the player stops. -/
def live (h : Habit) (j : Journey) (debt : Nat) (dice : Dice) : Nat → Journey
  | 0 => j
  | n+1 =>
    if j.quit.isSome || (r.next? j).isNone then j else
      let gap := h.awake/max 1 h.visits
      let (j,debt,dice) := (List.range h.visits).foldl (init := ({j with days := j.days+1},debt,dice)) fun (j,debt,dice) _ =>
        if j.quit.isSome || (r.next? j).isNone then (j,debt,dice) else
          let (k,debt,time,dice) := r.visit h {j with visits := j.visits+1} debt 0 dice h.seconds
          (k,debt-(gap-time),dice)
      live h j (debt-h.night) dice n

/-- The way of one player for at most `days` days. -/
def travel (h : Habit) (days : Nat) (dice : Dice) : Journey := r.live h r.start 0 dice days
/-- The ways of many players, with the seeds from `first`. -/
def travels (h : Habit) (days count first : Nat) (workers : Nat := 8) : List Journey := sweep count (fun k => r.travel h days (.ofSeed (first+k))) workers

/-- Coins at the end and all spent coins are the coins at the start and all earned coins. -/
def Fair (j : Journey) : Prop := j.coins+j.spent = r.coins+j.earned

private theorem visit_fair {h : Habit} {j : Journey} {debt time : Nat} {dice : Dice} {n : Nat} (ok : r.Fair j) : r.Fair (r.visit h j debt time dice n).1 := by
  induction n generalizing j debt time dice with
  | zero => exact ok
  | succ n ih =>
    unfold visit
    split
    · exact ok
    split
    · exact ok
    rename_i s _
    split
    · exact ok
    split
    · exact ok
    simp only
    apply ih
    have step (a : Attempt) : r.Fair (record j s a) := by
      have := record_account j s a
      unfold Fair at *; omega
    have stop (c : Bool) (k : Journey) (ok : r.Fair k) : r.Fair (if c then {k with quit := some s} else k) := by cases c <;> exact ok
    exact stop _ _ (step _)

private theorem live_fair {h : Habit} {j : Journey} {debt : Nat} {dice : Dice} {n : Nat} (ok : r.Fair j) : r.Fair (r.live h j debt dice n) := by
  induction n generalizing j debt dice with
  | zero => exact ok
  | succ n ih =>
    unfold live
    split
    · exact ok
    simp only
    apply ih
    generalize hs : (({j with days := j.days+1} : Journey),debt,dice) = s
    have start : r.Fair s.1 := by subst hs; exact ok
    clear hs
    generalize List.range h.visits = l
    induction l generalizing s with
    | nil => exact start
    | cons _ l more =>
      rw [List.foldl_cons]
      apply more
      split
      · exact start
      · exact r.visit_fair start

/-- No coin appears or disappears on the way, whatever `attempt` does. -/
theorem travel_fair (h : Habit) (days : Nat) (dice : Dice) :
    (r.travel h days dice).coins+(r.travel h days dice).spent = r.coins+(r.travel h days dice).earned :=
  r.live_fair (j := r.start) (by simp [Fair,start])
end Road

/-! ## Questions about many players -/

/-- The share of players who win every stage. -/
def finished (l : List Journey) : Rat := (l.countP (·.done) : Nat)/(max 1 l.length : Nat)
/-- The value of `f` that `percent` of 100 players do not pass. -/
def typical (l : List Journey) (f : Journey → Nat) (percent : Nat := 50) : Nat := (quantile percent (l.map f)).getD 0
/-- The share of visits that end because no life is left. -/
def blockedShare (l : List Journey) : Rat := ((l.map (·.blocked)).sum : Nat)/(max 1 (l.map (·.visits)).sum : Nat)
/-- The share of the earned coins that players spend. Coins from the start do not count as earned, so the result can be greater than one. -/
def spentShare (l : List Journey) : Rat := ((l.map (·.spent)).sum : Nat)/(max 1 (l.map (·.earned)).sum : Nat)
/-- Stages with the number of players who stop there. -/
def quits (l : List Journey) : List (Nat × Nat) :=
  let at_ := l.filterMap (·.quit)
  (at_.eraseDups.mergeSort (· ≤ ·)).map fun s => (s,at_.count s)
/-- Stages in which `percent` of 100 players who reach them lose at least `losses` times before their first win or their stop. -/
def walls (l : List Journey) (stages losses : Nat) (percent : Nat := 50) : List Nat := (List.range stages).filter fun s =>
  let lost := l.filterMap fun j =>
    let mine := j.log.reverse.filter (·.stage == s)
    if mine.isEmpty then none else some (mine.takeWhile (!·.won)).length
  0 < lost.length && percent*lost.length ≤ 100*lost.countP (losses ≤ ·)

/-- A road from recorded games: for each stage the results of single tries. A try draws one of them, so losses do not teach the player. A stage without a record is lost at once. -/
def ofRecords (records : Array (Array Attempt)) (gates : List Nat := []) (lives : Option Recharge := none) : Road :=
  {stages := records.size,gates,lives,attempt := fun t d => let l := records.getD t.stage #[]; l.getD (d.roll l.size).1 ⟨false,1,0,0,0⟩}

end Gamelib.Campaign
