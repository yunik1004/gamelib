import Gamelib.Verification.Balance.Career

/-! Test purchases between runs, whole careers and the checks of their results. -/

namespace GamelibTest.Career
open Gamelib Career

private def shop : Shop := {items := [⟨"health",[10,20],[]⟩,⟨"sword",[15],[(0,1)]⟩]}
private def rich (n : Nat) : Stock := {shop.empty with coins := n}

#guard shop.total == 45 && shop.levels == 3 && !shop.sold shop.empty && shop.stuck == []
#guard shop.price? shop.empty 0 == some 10 && shop.price? shop.empty 1 == none && shop.price? shop.empty 9 == none
#guard shop.buy? (rich 9) 0 == none && shop.buy? (rich 10) 0 == some ⟨[1,0],0,10⟩
-- The last level has no next price.
#guard shop.buy? ⟨[2,0],99,0⟩ 0 == none
-- A stock without a place for the item buys nothing, so no coin gets lost.
#guard shop.buy? ⟨[],99,0⟩ 0 == none
#guard shop.spend shop.cheapest (rich 25) 9 == (⟨[1,1],0,25⟩,[0,1])
-- A player who wants the second level of health first saves the last coins.
#guard shop.spend (shop.inOrder [0,1]) (rich 25) 9 == (⟨[1,0],15,10⟩,[0])
#guard shop.sold (shop.spend shop.cheapest (rich 45) 9).1

-- Needs in a circle, an unknown item and a level above the last one.
#guard ({items := [⟨"a",[1],[(1,1)]⟩,⟨"b",[1],[(0,1)]⟩]} : Shop).stuck == ["a","b"]
#guard ({items := [⟨"a",[1],[(7,1)]⟩]} : Shop).stuck == ["a"] && ({items := [⟨"a",[1],[]⟩,⟨"b",[1],[(0,2)]⟩]} : Shop).stuck == ["b"]

/-! ## Careers. A run reaches one room more for each level, and three rooms win. -/

private def career (income runs : Nat) (shop : Shop := shop) : List (Entry Nat) :=
  play shop shop.cheapest (fun levels _ _ => (levels.sum,income)) runs (.ofSeed 1)
#guard (career 10 6).map (·.result) == [0,1,1,2,2,3] && (career 10 6).map (·.number) == List.range 6
#guard (career 10 6).map (·.bought) == [[0],[],[1],[],[0],[]]
#guard drought shop (career 10 6) == 1 && complete? shop (career 10 6) == some 5 && complete? shop (career 10 4) == none
-- After the last purchase no drought begins. Without income it never ends.
#guard drought shop (career 10 60) == 1 && drought shop (career 0 9) == 9
-- A run can read the earlier results, for example for a player who learns.
#guard (play shop shop.cheapest (fun _ past _ => (past.length + past.headD 5,0)) 3 (.ofSeed 1)).map (·.result) == [5,6,8]
-- The dice of two runs differ.
#guard ((play shop shop.cheapest (fun _ _ d => ((d.roll 1000).1,0)) 9 (.ofSeed 1)).map (·.result)).eraseDups.length > 5

example (n : Nat) : (career 10 n).length = n := play_length ..
/-- All income is still there or paid. -/
example (n : Nat) : let last := (((career 10 n).getLast?).map (·.after)).getD shop.empty
    last.coins + last.spent = 0 + ((career 10 n).map (·.income)).sum := play_account shop shop.cheapest _ n (.ofSeed 1) shop.empty []

private def both : List (List (Entry Nat)) := [career 10 6,career 0 6]
#guard curve both (fun n => (n : Rat)) == [0,1/2,1/2,1,1,3/2]
#guard tally both (· == 3) 4 2 == (1,4) && wonBy both (· == 3) 6 == 1/2 && wonBy both (· == 3) 5 == 0
-- Careers of different lengths: each run number counts the careers that reach it.
#guard curve [career 10 2,career 0 1] (fun n => (n : Rat)) == [0,1]
#guard blocks 2 [1,3,5,7,9] == [2,6] && blocks 0 [1] == []
#guard walls [0,1,1,4] 3 1 == [1] && walls [0,1,2,4] 3 1 == [] && walls [0,0] 0 1 == [] && walls [] 1 1 == []
example (h : walls [a,b] 1 (1/10) = []) (below : a < 1) : a + 1/10 ≤ b := walls_nil (k := 0) h (by simp) below

end GamelibTest.Career
