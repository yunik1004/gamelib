import Gamelib.Simulation.StepCheck

/-! Check a two-sided race to a score with a required lead.
Use one input per point or award. Stop at the first win. -/

namespace Gamelib

/-- A side must reach the target and lead by at least the margin.
Both values must be positive. There is no score cap. -/
structure ScoreRace where
  target : Nat
  margin : Nat := 1
  targetPos : 0 < target := by decide
  marginPos : 0 < margin := by decide
  deriving DecidableEq, Repr

namespace ScoreRace

/-- Assign the two participants to fixed sides for the whole race. -/
inductive Side where
  | left
  | right
  deriving DecidableEq, Repr

/-- The left score comes first. -/
abbrev Score := Nat × Nat

variable (r : ScoreRace)

/-- Test the target and lead from one side's perspective. -/
def wins (own other : Nat) := r.target ≤ own && other + r.margin ≤ own

/-- A positive lead prevents simultaneous wins. -/
theorem exclusive {a b : Nat} (h : r.wins a b) : r.wins b a = false := by
  have := r.marginPos
  simp [wins] at *
  omega

/-- Identify the winner of a score. Return `none` while play can continue.
This check does not establish whether the score is reachable. -/
def winner (s : Score) : Option Side :=
  if r.wins s.1 s.2 then some .left
  else if r.wins s.2 s.1 then some .right
  else none

theorem winner_left_iff (a b : Nat) : r.winner (a,b) = some .left ↔ r.wins a b := by
  cases h : r.wins a b <;> cases g : r.wins b a <;> simp [winner,h,g]

theorem winner_right_iff (a b : Nat) : r.winner (a,b) = some .right ↔ r.wins b a := by
  by_cases h : r.wins a b
  · simp [winner,h,r.exclusive h]
  · simp [winner,h]

/-- Add the full award even if the score passes the target.
Reject zero points and all awards after a win. -/
def award (s : Score) (side : Side) (amount : Nat) : Option Score :=
  if amount == 0 || (r.winner s).isSome then none
  else match side with
    | .left => some (s.1+amount,s.2)
    | .right => some (s.1,s.2+amount)

/-- Award one point to the supplied side. Reject any point after a win. -/
def point (s : Score) (side : Side) : Option Score := r.award s side 1

theorem award_one (s : Score) (side : Side) : r.award s side 1 = r.point s side := rfl

theorem award_eq_none_iff (s : Score) (side : Side) (amount : Nat) :
    r.award s side amount = none ↔ amount = 0 ∨ (r.winner s).isSome := by
  cases side <;> cases h : r.winner s <;> simp [award,h]

/-- Start both scores at zero. Each input identifies the side that earned one point. -/
def game : System Score Side Empty := System.ofPartial (0,0) r.point

/-- Start at zero. Each input credits one side with a positive number of points. -/
def weightedGame : System Score (Side × Nat) Empty :=
  System.ofPartial (0,0) fun s (side, amount) => r.award s side amount

theorem weighted_step_one (s : Score) (side : Side) :
    r.weightedGame.step s (side,1) = r.game.step s side := rfl

theorem weighted_endpoint_one (s : Score) (xs : List Side) :
    r.weightedGame.endpoint s (xs.map fun side => (side,1)) = r.game.endpoint s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons side rest ih =>
    simp only [List.map_cons,System.endpoint,weighted_step_one]
    cases r.game.step s side <;> simp [ih]

theorem weighted_step_eq_none_iff (s : Score) (side : Side) (amount : Nat) :
    r.weightedGame.step s (side,amount) = none ↔ amount = 0 ∨ (r.winner s).isSome := by
  simp [weightedGame,System.ofPartial,award_eq_none_iff]

theorem step_eq_none_iff (s : Score) (side : Side) :
    r.game.step s side = none ↔ (r.winner s).isSome := by
  simpa [weighted_step_one] using r.weighted_step_eq_none_iff s side 1

/-- Every proper prefix of an accepted recording has a score with no winner.
Thus only the last point can decide an accepted recording. -/
theorem first_terminal {xs : List Side} {s : Score}
    (accepted : r.game.endpoint (0,0) xs = some s) (i : Nat) (hi : i < xs.length) :
    ∃ t, r.game.endpoint (0,0) (xs.take i) = some t ∧ r.winner t = none := by
  rw [← List.take_append_drop i xs, System.endpoint_append] at accepted
  cases h : r.game.endpoint (0,0) (xs.take i) with
  | none => simp [h] at accepted
  | some t =>
    refine ⟨t,rfl,?_⟩
    cases d : xs.drop i with
    | nil =>
      have len := congrArg List.length d
      simp at len
      omega
    | cons side tail =>
      cases win : r.winner t with
      | none => rfl
      | some w =>
        have failed := (r.step_eq_none_iff t side).mpr (by simp [win])
        simp [h,d,System.endpoint,failed] at accepted

/-- After a winning recording, a point for either side is the first rejected input. -/
theorem rejects_after_win {xs : List Side} {s : Score} {side : Side}
    (accepted : r.game.endpoint (0,0) xs = some s) (done : r.winner s = some side)
    (next : Side) : r.game.rejectsLast (xs ++ [next]) := by
  exact (r.game.rejectsLast_append_iff xs next).mpr
    ⟨s, accepted, (r.step_eq_none_iff s next).mpr (by simp [done])⟩

/-- After a winning recording, the next award is the first rejected input. -/
theorem weighted_rejects_after_win {xs : List (Side × Nat)} {s : Score} {side : Side}
    (accepted : r.weightedGame.endpoint (0,0) xs = some s) (done : r.winner s = some side)
    (next : Side) (amount : Nat) : r.weightedGame.rejectsLast (xs ++ [(next,amount)]) := by
  exact (r.weightedGame.rejectsLast_append_iff xs (next,amount)).mpr
    ⟨s, accepted, (r.weighted_step_eq_none_iff s next amount).mpr (by simp [done])⟩

/-- Return the winning side only if the last point ends the race.
Start at zero. Reject incomplete recordings and extra points after a win. -/
def complete? (points : List Side) : Option Side :=
  (r.game.endpoint (0,0) points).bind r.winner

/-- Each input is the full point recording for one set. Use `setRule` from zero
for each set. Credit its winner with one point under the series rule `r`.
Keep both sides fixed across all sets. -/
def series (setRule : ScoreRace) : System Score (List Side) Empty :=
  System.ofPartial (0,0) fun score points =>
    (setRule.complete? points).bind (r.point score)

/-- A set fails if it has no valid winner or the series has already ended. -/
theorem series_step_eq_none_iff (setRule : ScoreRace) (s : Score) (points : List Side) :
    (r.series setRule).step s points = none ↔
      setRule.complete? points = none ∨ (r.winner s).isSome := by
  cases h : setRule.complete? points <;>
    simp [series,System.ofPartial,h,point,award_eq_none_iff]

/-- Replaying the sets gives the same score as replaying their winners.
Both checks fail if any set lacks a valid winner. -/
theorem series_endpoint (setRule : ScoreRace) (s : Score) (sets : List (List Side)) :
    (r.series setRule).endpoint s sets =
      (sets.mapM setRule.complete?).bind (r.game.endpoint s) := by
  induction sets generalizing s with
  | nil => rfl
  | cons points rest ih =>
    cases h : setRule.complete? points with
    | none => simp [System.endpoint, series,System.ofPartial,h]
    | some side =>
      have step : (r.series setRule).step s points = r.game.step s side := by
        simp [series,System.ofPartial,h,game]
      cases w : r.game.step s side <;> cases tail : rest.mapM setRule.complete? <;>
        simp [System.endpoint,step,w,ih,h,tail]

/-- After a series win, the next set is the first rejected input. -/
theorem series_rejects_after_win (setRule : ScoreRace)
    {sets : List (List Side)} {s : Score} {side : Side}
    (accepted : (r.series setRule).endpoint (0,0) sets = some s)
    (done : r.winner s = some side) (next : List Side) :
    (r.series setRule).rejectsLast (sets ++ [next]) := by
  exact ((r.series setRule).rejectsLast_append_iff sets next).mpr
    ⟨s, accepted, (r.series_step_eq_none_iff setRule s next).mpr (.inr (by simp [done]))⟩

end ScoreRace
end Gamelib
