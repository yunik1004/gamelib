import Gamelib.Simulation.ScoreRace

namespace GamelibTest.ScoreRace
open Gamelib Gamelib.ScoreRace

private def sudden : ScoreRace := {target := 1}
private def extended : ScoreRace := {target := 3, margin := 2}
private def high : ScoreRace := {target := 2^80, margin := 3}

#guard (sudden.game.replay []).map Change.state == some (0,0)
#guard sudden.winner (0,0) == none
#guard sudden.point (0,0) .right == some (0,1)
#guard sudden.winner (0,1) == some .right
#guard sudden.game.rejectsLast [.right,.right]
#guard sudden.game.rejectsLast [.left,.right]
#guard !extended.wins 2 0
#guard !extended.wins 3 2
#guard extended.wins 3 1
#guard extended.winner (20,20) == none
#guard extended.winner (20,21) == none
#guard extended.winner (20,22) == some .right
#guard high.winner (2^80-1,0) == none
#guard high.winner (2^80,2^80-2) == none
#guard high.winner (2^80,2^80-3) == some .left
#guard high.point (2^80,2^80-3) .right == none

private def extra : List Side := [.left,.right,.left,.right,.left,.right,.right,.right]

#guard (extended.game.replay extra).map Change.state == some (3,5)
#guard extended.game.rejectsAt (extra ++ [.left,.right]) 8
#guard !extended.game.rejectsLast (extra ++ [.left,.right])

private def race : ScoreRace := {target := 300}
private def overshoot : List (Side × Nat) := [(.left,299),(.right,298),(.left,5)]

#guard race.award (299,298) .left 5 == some (304,298)
#guard race.award (299,298) .right 0 == none
#guard (race.weightedGame.replay overshoot).map Change.state == some (304,298)
#guard race.weightedGame.rejectsLast [(.left,299),(.right,0)]
#guard race.weightedGame.rejectsAt (overshoot ++ [(.right,8),(.left,1)]) 3
#guard (extended.weightedGame.replay [(.left,2),(.right,3),(.left,2),(.right,3)]).map
  Change.state == some (4,6)
#guard extended.winner (4,3) == none
#guard extended.winner (4,6) == some .right

example (next : Side) (amount : Nat) :
    race.weightedGame.rejectsLast (overshoot ++ [(next,amount)]) :=
  race.weighted_rejects_after_win (xs := overshoot) (s := (304,298)) (side := .left)
    (by decide) (by decide) next amount

example (r : ScoreRace) (s : Score) (xs : List Side) :
    r.weightedGame.endpoint s (xs.map fun side => (side,1)) = r.game.endpoint s xs :=
  r.weighted_endpoint_one s xs

example (r : ScoreRace) (a b : Nat) (h : r.winner (a,b) = some .left) :
    r.winner (b,a) = some .right ∧ r.wins b a = false := by
  have win := (r.winner_left_iff a b).mp h
  exact ⟨(r.winner_right_iff b a).mpr win,r.exclusive win⟩

example (next : Side) : extended.game.rejectsLast (extra ++ [next]) :=
  extended.rejects_after_win (xs := extra) (s := (3,5)) (side := .right)
    (by decide) (by decide) next

example (i : Nat) (hi : i < extra.length) :
    ∃ s, extended.game.endpoint (0,0) (extra.take i) = some s ∧ extended.winner s = none :=
  extended.first_terminal (s := (3,5)) (xs := extra) (by decide) i hi

-- Check the larger score and the absolute difference before choosing the side.
private def outcome (r : ScoreRace) (a b : Nat) : Option Side :=
  let lead := max a b
  if lead < r.target || lead - min a b < r.margin then none
  else if a > b then some .left else some .right

private def rules : List ScoreRace := [sudden,extended,{target := 2, margin := 3}]

#guard rules.all fun r => (List.range 9).all fun a => (List.range 9).all fun b =>
  let result := outcome r a b
  r.winner (a,b) == result &&
  r.point (a,b) .left == (if result.isSome then none else some (a+1,b)) &&
  r.point (a,b) .right == (if result.isSome then none else some (a,b+1))

-- For every recording through eight points, count each prefix directly.
private def recordings : Nat → List (List Side)
  | 0 => [[]]
  | n+1 => (recordings n).flatMap fun xs => [.left :: xs,.right :: xs]

private def recorded (r : ScoreRace) (xs : List Side) : Option Score :=
  let over := (List.range xs.length).any fun i =>
    let ys := xs.take i
    (outcome r (ys.count .left) (ys.count .right)).isSome
  if over then none else some (xs.count .left,xs.count .right)

#guard rules.all fun r => (List.range 9).all fun n =>
  (recordings n).all fun xs => (r.game.replay xs).map Change.state == recorded r xs

private def bestOfThree : ScoreRace := {target := 2}
private def matchLog := bestOfThree.series extended
private def sweep : List Side := [.left,.left,.left]
private def finish := [extra,sweep,extra]

#guard extended.complete? [] == none
#guard extended.complete? (extra.take 7) == none
#guard extended.complete? extra == some .right
#guard extended.complete? (extra ++ [.left]) == none
#guard matchLog.endpoint (0,0) [] == some (0,0)
#guard matchLog.endpoint (0,0) [extra,sweep] == some (1,1)
#guard matchLog.endpoint (0,0) finish == some (1,2)
#guard matchLog.rejectsLast [sweep,[]]
#guard matchLog.rejectsAt [extra,extra.take 7,sweep] 1
#guard matchLog.rejectsLast [sweep,extra ++ [.left]]
#guard matchLog.rejectsLast (finish ++ [sweep])
#guard (extended.series sudden).endpoint (2,2) [[.right],[.right]] == some (2,4)

example (next : List Side) : matchLog.rejectsLast (finish ++ [next]) :=
  bestOfThree.series_rejects_after_win extended (sets := finish) (s := (1,2))
    (side := .right) (by decide) (by decide) next

example (r t : ScoreRace) (s : Score) (sets : List (List Side)) (xs : List Side)
    (h : sets.mapM t.complete? = some xs) :
    (r.series t).endpoint s sets = r.game.endpoint s xs := by
  rw [r.series_endpoint,h]
  rfl

end GamelibTest.ScoreRace
