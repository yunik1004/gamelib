import Gamelib.Simulation.PointMatch

/-! Test points, a stronger last round, decided matches, players without hope and the rule for equal points. -/

namespace GamelibTest.PointMatchTest
open Gamelib PointMatch

private def m : PointMatch := {places := [3,1], rounds := 3}
private def ab : Row := [0,1,2]
private def ba : Row := [1,0,2]
#guard m.points 0 == 3 && m.points 1 == 1 && m.points 9 == 0 && m.top == 3 && ({places := [], rounds := 1} : PointMatch).top == 0
#guard m.total [ab,ab] 0 == 6 && m.total [ab,ab] 1 == 2 && m.total [ab] 7 == 0
-- The last round counts twice.
#guard {m with boost := 2}.total [ab,ab,ab] 0 == 12 && {m with boost := 2}.rest [ab] == 9 && m.rest [ab] == 6 && m.rest [ab,ab,ab] == 0
-- With a lead of four and three points left, the match is decided. With a boost it is open.
#guard m.settled 3 [ab,ab] 0 && !{m with boost := 2}.settled 3 [ab,ab] 0 && !m.settled 3 [ab] 0
#guard m.hopeful 3 [ab,ab] == [0] && {m with boost := 2}.hopeful 3 [ab,ab] == [0,1] && m.hopeful 3 [] == [0,1,2]
-- A lead that is equal to the points that are left does not decide. The other player can still reach a tie, but cannot lead alone.
private def even : PointMatch := {places := [2], rounds := 2}
#guard !even.settled 2 [[0,1]] 0 && even.hopeful 2 [[0,1]] == [0]

example (more : List Row) (h : more.length ≤ 1) : m.total ([ab,ab] ++ more) 1 < m.total ([ab,ab] ++ more) 0 :=
  m.settled_sound (players := 3) (by decide) (by decide) (by decide) (by simp [m]; omega)

#guard m.leaders 3 [ab,ba] == [0,1] && m.leader? 3 [ab,ba] == none && m.leader? 3 [ab] == some 0
#guard m.champion? 3 [ab,ba] == none && {m with countback := true}.champion? 3 [ab,ba] == some 1
-- Equal places in the last round leave the decision to the round before it.
#guard {m with countback := true}.champion? 2 [[0,1],[1,0],[0,0]] == some 1 && {m with countback := true}.champion? 2 [[0,0]] == none

-- Player 0 always wins. The match stops at the goal.
#guard (m.play 3 fun _ _ => ab).length == 3 && ({m with goal := some 6}.play 3 fun _ _ => ab).length == 2 && ({m with goal := some 7}.play 3 fun _ _ => ab).length == 3
-- The round knows the leader: here the leader always comes last.
#guard m.play 2 (fun _ l => match l with | some 0 => [1,0] | some _ => [0,1] | none => [0,1]) == [[0,1],[1,0],[0,1]]
#guard m.story 3 [ab,ab,ab] == {winner := some 0, rounds := 3, settled := 2, half := 0, swaps := 0, idle := 2}
-- A tie has no winner, so it is never decided.
#guard m.story 2 [[0,1],[1,0]] == {winner := none, rounds := 2, settled := 2, half := 0, swaps := 0, idle := 0}
#guard (m.story 2 [[0,1],[1,0],[1,0]]).winner == some 1 && (m.story 2 [[0,1],[1,0],[1,0]]).half == 1 && (m.story 3 []).winner == none

end GamelibTest.PointMatchTest
