import Gamelib.Verification.Balance.Audit

/-! Matchups, picks, growth, goals, luck and flows of money at their limits. -/
namespace GamelibTest.BalanceAudit
open Gamelib Lab

/-! ## Matchups -/

private def names : List Nat := [0,1,2,3]
/-- Percent for the row against the column. -/
private def table (l : List (List Nat)) (a b : Nat) : Rat := (((l.getD a []).getD b 0 : Nat) : Rat)/100
private def circle := table [[50,55,40,52],[45,50,58,43],[60,42,50,55],[48,57,45,50]]
#guard lopsided names circle ⟨40/100,60/100⟩ == []
#guard lopsided names circle ⟨45/100,55/100⟩ == [(0,2),(1,2),(1,3),(2,0),(2,1),(3,1)]
#guard uncountered names circle (1/2) == [] && outclassed names circle (1/2) == [] && inconsistent names circle == []
private def king := table [[50,53,60],[47,50,50],[40,50,50]]
-- A rate at the limit is not above it.
#guard uncountered [0,1,2] king (52/100) == [0] && uncountered [0,1,2] king (53/100) == []
#guard outclassed [0,1,2] king (48/100) == [] && outclassed [0,2] king (48/100) == [2]
#guard uncountered [0] king 0 == [] && outclassed [0] king 1 == [] && lopsided [0] king ⟨0,0⟩ == []
#guard inconsistent [0,1] (table [[50,53],[48,50]]) == [(0,1)] && inconsistent [0,1] (table [[50,53],[48,50]]) (1/100) == []
#guard inconsistent [0] (table [[60]]) == [(0,0)]

/-! ## Builds -/

private def taste : Taste := {most := 7/10, rare := 1/10, rate := ⟨3/10,6/10⟩}
#guard taste.check [⟨"a",600,1200⟩,⟨"b",50,200⟩,⟨"c",70,100⟩] == [("a",.crowded),("b",.loved),("c",.hidden)]
#guard taste.check [⟨"a",500,1000⟩,⟨"b",500,1000⟩,⟨"c",20,100⟩] == [("c",.forgotten)]
-- A share or a rate at its limit needs no attention.
#guard taste.check [⟨"a",350,700⟩,⟨"b",90,300⟩] == []
#guard taste.check [⟨"a",500,1000⟩,⟨"b",0,99⟩] == [("a",.crowded)] && taste.unknown [⟨"a",500,1000⟩,⟨"b",0,99⟩] == ["b"]
#guard taste.check [] == [] && {taste with least := 0}.check [⟨"a",0,0⟩] == []

/-! ## Growth -/

#guard flats [100,110,111,112,113,130] (110/100) 2 == [(1,4)]
#guard flats [100,110,111,112,113,130] (110/100) 3 == [(1,4)] && flats [100,110,111,112,113,130] (110/100) 4 == [] && flats [100,110,121] (110/100) 1 == [] && flats [5,5,5] (11/10) 1 == [(0,2)]
-- Slow growth counts from the start of the stretch, so small steps add up.
#guard flats [100,104,108,112,116] (110/100) 2 == [(0,2)]
#guard flats [] 1 0 == []
#guard leaps [10,20,41,41] 2 == [2] && leaps [10,20] 2 == [] && leaps [] 2 == []

/-! ## Goals -/

#guard reach [10,10,10] 25 == some 3 && reach [10,10,10] 30 == some 3 && reach [10,10,10] 31 == none && reach [] 0 == some 0
#guard pace [("short",some 30),("usual",some 12),("long",some 5)] 4 40 5 == [.grind 30 5]
#guard pace [("short",some 25),("long",some 5)] 5 25 5 == []
#guard pace [("short",none),("usual",some 41),("long",some 3)] 4 40 20 == [.never "short",.late "usual",.early "long"]
#guard pace [] 0 0 1 == []

/-! ## Upgrades -/

-- Three steps of 50, 100 and 100 coins. The last one adds little. A free step and an empty list have no worth.
#guard stepWorth [(50,100),(100,300),(100,320)] == [2,2,1/5] && stepWorth [(50,100)] 80 == [2/5] && stepWorth [(0,7)] == [0] && stepWorth [] == []
-- Stage 1 splits into 2 and 3. Stage 3 is better for one enemy, and stage 2 for a crowd.
private def worth (k : Nat) (crowd : Bool) : Rat := match k,crowd with | 2,true => 9 | 3,false => 5 | 4,_ => 1 | _,_ => 3
#guard deadEnds [[1],[2,3]] [true,false] worth == [] && deadEnds [[1],[2,3]] [true] worth == [(3,2)] && deadEnds [[1],[2,3]] ([] : List Bool) worth == []
-- Only choices of the same step compete, so a cheap first stage is no dead end. A margin forgives small gaps.
#guard deadEnds [[1],[2,3,4],[4]] [true,false] worth == [(4,2)] && deadEnds [[2,3,4]] [true,false] worth 8 == [] && deadEnds [] [true] worth == []
-- A case in which both are equal does not save the worse one, although `dead` finds nothing.
private def tied (k : Nat) (far : Bool) : Rat := if far then 7 else k
#guard deadEnds [[1,2]] [true,false] tied == [(1,2)] && dead [1,2] [true,false] tied == [] && deadEnds [[1,2]] [true] tied == []

/-! ## Luck and shares -/

#guard luck (List.range 101) == some (5,50,95) && luck [] == none && luck [7] == some (7,7,7)
#guard gini [5,5,5,5] == 0 && gini [0,0,0,1] == 3/4 && gini [] == 0 && gini [0,0] == 0
/-- The definition with all pairs. -/
private def slowGini (l : List Nat) : Rat :=
  let far (a b : Nat) : Rat := ((a : Rat)-b).abs
  ((l.flatMap fun a => l.map (far a)).sum)/(2*l.length*(l.sum : Nat))
#guard (List.range 200).all fun s => let l := (List.range (s%7+1)).map fun i => (s*31+i*i*17)%23; gini l == slowGini l

/-! ## Money -/

private def streams : List Cashflow := [⟨"quests",.source,500⟩,⟨"loot",.source,200⟩,⟨"shop",.sink,300⟩,⟨"hats",.sink,100⟩,⟨"market",.trade,900⟩]
#guard net streams == 300 && drained streams == 4/7 && net [] == 0 && drained [] == 0
#guard net (streams ++ [⟨"repair",.sink,400⟩]) == -100
end GamelibTest.BalanceAudit
