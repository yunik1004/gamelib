import Gamelib.Verification.Balance.Dial
import Gamelib.Verification.Balance.Sample

/-! Results of many games in points, and a ladder of players with a growing budget. A won game counts 1000 points, a lost game 1000 below zero, and a draw zero. A game for money can count its
stake in the same way.

A win rate of weak players can change when the players get better. Play the same question with a budget that doubles, and read `Settled`: the answer is stable from one budget on, it still moves,
or the games do not decide.
A stable answer holds for the players of the ladder. A person can find an idea that no budget of these players finds. -/

namespace Gamelib.Lab

/-- The sum of the points of many games from the view of one side. A game that the limit stopped has no points. -/
structure ScoreSum where
  games : Nat := 0
  sum : Int := 0
  /-- The sum of the squared points. -/
  squares : Nat := 0
  stopped : Nat := 0
  deriving Repr, DecidableEq, Inhabited

namespace ScoreSum
def add (s : ScoreSum) : Option Int → ScoreSum
  | some x => {s with games := s.games+1,sum := s.sum+x,squares := s.squares+x.natAbs*x.natAbs}
  | none => {s with stopped := s.stopped+1}
def of (l : List (Option Int)) : ScoreSum := l.foldl add {}
/-- Play the seeds from `first` on. `play` gives the points of one game, or `none` for a stopped one. -/
def run (runs : Nat) (play : Nat → Option Int) (first : Nat := 0) (tasks : Nat := 8) : ScoreSum := of (sweep runs (fun k => play (first+k)) tasks)
/-- The mean points of a game, where one is a win and one below zero a loss. -/
def mean (s : ScoreSum) : Rat := if s.games = 0 then 0 else (s.sum : Rat)/(1000*s.games : Nat)
/-- The share of won games. A draw counts one half, and no game gives one half. -/
def share (s : ScoreSum) : Rat := (1+s.mean)/2
/-- The squared standard deviation of `mean`. It counts one more win and one more loss, so a few equal results keep some noise. Without a game, or with more than one stopped game in twenty, the
noise is unknown. -/
def noise? (s : ScoreSum) : Option Rat :=
  if s.games = 0 || s.games < 19*s.stopped then none else
  let n : Rat := (s.games+2 : Nat)
  some (max 0 (((s.squares+2000000 : Nat) : Rat)-(s.sum : Rat)*s.sum/n)/(n*s.games*1000000))
/-- The mean lies more than `margin` above zero, and `z` standard deviations do not explain it. -/
def above (s : ScoreSum) (margin : Rat := 0) (z : Rat := 5/2) : Bool := match s.noise? with
  | none => false
  | some v => let x := s.mean-margin; 0 < x && z*z*v < x*x

theorem above_mean {s : ScoreSum} {margin z : Rat} (h : s.above margin z = true) : margin < s.mean := by
  unfold above at h
  split at h
  · cases h
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have := h.1
    grind

private theorem add_games (s : ScoreSum) (x : Option Int) : (s.add x).games+(s.add x).stopped = s.games+s.stopped+1 := by cases x <;> simp [add] <;> omega
/-- No game gets lost: each one has points or was stopped. -/
theorem of_games (l : List (Option Int)) : (of l).games+(of l).stopped = l.length := by
  have all (l : List (Option Int)) (s : ScoreSum) : (l.foldl add s).games+(l.foldl add s).stopped = s.games+s.stopped+l.length := by
    induction l generalizing s with
    | nil => rfl
    | cons a l ih => rw [List.foldl_cons,ih,add_games,List.length_cons]; omega
  simpa [of] using all l {}
end ScoreSum

/-! ## A ladder of budgets -/

/-- What a growing budget does to a result. -/
inductive Settled where
  /-- From this budget on, all results lie within the margin of each other. At least two more budgets agree with it. -/
  | from_ (budget : Nat)
  /-- Two of the last three results differ by more than the margin. -/
  | moves
  /-- The games do not decide, or there are fewer than three budgets. Play more games or accept a greater margin. -/
  | unsure
  deriving Repr, DecidableEq, Inhabited

/-- `count` budgets, each one twice as large as the one before. -/
def doubles (start count : Nat) : List Nat := (List.range count).map fun k => start*2^k

/-- The shares of wins as a dial. A result with an unknown noise leaves all verdicts open. -/
def ScoreSum.dial (rows : List (Nat × ScoreSum)) : Dial :=
  if rows.all fun r => r.2.noise?.isSome then .apart (rows.map fun (b,s) => ((b : Int),s.share,(s.noise?.getD 0)/4)) else default

/-- Compare the results of growing budgets. A difference of at most `margin` in the share of wins does not count, and `z` counts standard deviations. `from_` needs enough games: with a margin of
5 of 100 and `z` two, about 800 games for each
budget. Use other seeds for each budget. -/
def settle (rows : List (Nat × ScoreSum)) (margin : Rat := 5/100) (z : Rat := 2) : Settled :=
  let d := ScoreSum.dial rows
  if !d.complete || d.size < 3 then .unsure else
  let tail (i : Nat) : List Nat := (List.range d.size).filter (i ≤ ·)
  match (List.range (d.size-2)).find? fun i => (tail i).all fun j => (tail i).all fun k => d.near margin z j k with
  | some i => .from_ ((rows.map (·.1)).getD i 0)
  | none => if (tail (d.size-3)).any fun j => (tail (d.size-3)).any fun k => d.beats margin z j k then .moves else .unsure

/-- After `from_`, a place of the list exists from which each two results differ by at most the margin, and at least two results follow it. -/
theorem settle_from {rows : List (Nat × ScoreSum)} {margin z : Rat} {b : Nat} (h : settle rows margin z = .from_ b) :
    ∃ i, (rows.map (·.1)).getD i 0 = b ∧ i+2 < (ScoreSum.dial rows).size ∧
      ∀ j k, i ≤ j → i ≤ k → j < (ScoreSum.dial rows).size → k < (ScoreSum.dial rows).size → (ScoreSum.dial rows).mean k ≤ (ScoreSum.dial rows).mean j+margin := by
  unfold settle at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · rename_i i e
    have ok := List.find?_some e
    have low := List.mem_range.mp (List.mem_of_find?_eq_some e)
    simp only [List.all_eq_true,List.mem_filter,List.mem_range,decide_eq_true_eq] at ok
    exact ⟨i,by cases h; rfl,by omega,fun j k hj hk lj lk => Dial.near_mean (ok j ⟨lj,hj⟩ k ⟨lk,hk⟩)⟩
  · split at h <;> cases h

/-- One step of the ladder. -/
structure Rung where
  budget : Nat
  /-- The player with this budget against the player with the budget before. The first step has no games here. -/
  gain : ScoreSum := {}
  /-- The result that the design cares about, with this budget for all players. -/
  result : ScoreSum := {}
  deriving Repr, DecidableEq, Inhabited

/-- Climb the ladder. `duel now before seed` plays a game of the greater budget against the smaller one and gives the points of the greater one. Let the seed choose the seats. `question budget
seed` plays a game in which all sides have this
budget, such as deck A against deck B. Each step has its own seeds. -/
def climb (budgets : List Nat) (duel : Nat → Nat → Nat → Option Int) (question : Nat → Nat → Option Int) (runs : Nat) (first : Nat := 0) (tasks : Nat := 8) : List Rung :=
  (budgets.zip (none :: budgets.map some)).zipIdx.map fun ((b,before),k) =>
    {budget := b,gain := match before with | none => {} | some a => .run runs (duel b a) (first+2*k*runs) tasks,result := .run runs (question b) (first+(2*k+1)*runs) tasks}

/-- Whether the result of the design still changes with the budget. -/
def verdict (l : List Rung) (margin : Rat := 5/100) (z : Rat := 2) : Settled := settle (l.map fun r => (r.budget,r.result)) margin z
/-- The greatest budget that surely still beats the one before. If it is the last one, stronger players exist, and a result of these players can still change. -/
def skillTo (l : List Rung) (margin : Rat := 0) (z : Rat := 5/2) : Option Nat := ((l.filter fun r => r.gain.above margin z).getLast?).map (·.budget)

end Gamelib.Lab
