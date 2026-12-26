import Gamelib.Verification.Balance.Field

/-! Test pairs, ties, missing labels and shares of first places in rounds of everybody against everybody. -/

namespace GamelibTest.BalanceField
open Gamelib Lab

private def rows : List (Table String) := [[("a",0),("b",1),("b",2)],[("a",1),("b",0),("c",1)],[("a",0),("b",0)]]
-- Four pairs of a and b: two wins, one loss and one tie.
#guard duels rows "a" "b" == (2,1,4) && duels rows "b" "a" == (1,1,4)
#guard outlast rows "a" "b" == 5/8 && outlast rows "a" "b" + outlast rows "b" "a" == 1
-- A label also meets itself, and then the chance is one half. The same player does not count.
#guard duels rows "b" "b" == (1,0,2) && outlast rows "b" "b" == 1/2 && (duels rows "a" "a").2.2 == 0
-- Labels that never meet give one half. `unmet` names them.
#guard outlast rows "a" "z" == 1/2 && unmet rows ["a","b","z"] 1 == [("a","z"),("b","z")] && unmet rows ["a","b"] 5 == [("a","b")]
-- A shared first place is no win.
#guard firsts rows "a" == (1,3) && firsts rows "b" == (1,4) && firsts rows "z" == (0,0)
#guard meanPlace rows "a" == some (1/3) && meanPlace rows "z" == none

private def fair : Band := ⟨2/5,3/5⟩
private def many (wins runs : Nat) : List (Table String) := (List.range runs).map fun i => if i < wins then [("a",0),("b",1)] else [("a",1),("b",0)]
#guard uneven (many 100 200) ["a","b"] fair == [] && uneven (many 160 200) ["a","b"] fair == [("a",.above),("b",.below)]
-- Few rounds give no answer.
#guard uneven (many 5 10) ["a"] fair == [("a",.unsure)] && uneven [] ["a"] fair == [("a",.unsure)]
example {l : List (Table String)} (h : uneven l ["a","b"] fair = []) : fair.judge (firsts l "b").1 (firsts l "b").2 = .inside := uneven_nil h (by simp)

end GamelibTest.BalanceField
