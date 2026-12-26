import Gamelib.Verification.Balance.Metagame
import Gamelib.Verification.Balance.TurnFlow

/-! Cycles, shares of an equilibrium, choices that rule a field, and limits for turns that change several resources. -/
namespace GamelibTest.BalanceMetagame
open Gamelib Lab

/-- Rock, paper and scissors, with a rate of 70 percent. -/
def ring (a b : Nat) : Rat := if a = b then 1/2 else if (a+1) % 3 = b then 7/10 else 3/10
#guard cycles [0,1,2] ring == [(0,1,2)] && cycles [0,1,2] ring (2/10) == [] && cycles [0,1] ring == []
#guard shares [0,1,2] ring == [(0,1/3),(1,1/3),(2,1/3)]
#guard rulers [0,1,2] ring (shares [0,1,2] ring) (1/2) == [] && rulers [0,1,2] ring [(1,1)] (6/10) == [0]
/-- One choice beats both others. -/
def king (a b : Nat) : Rat := if a = b then 1/2 else if a = 0 then 6/10 else if b = 0 then 4/10 else 1/2
#guard shares [0,1,2] king == [(0,1),(1,0),(2,0)] && cycles [0,1,2] king == [] && rulers [0,1,2] king [(1,1/2),(2,1/2)] (55/100) == [0]
#guard fieldRate ring [] 0 == 1/2 && fieldRate ring [(1,2),(2,2)] 0 == 1/2 && fieldRate ring [(1,3),(2,1)] 0 == 6/10
#guard shares ([] : List Nat) ring == []

/-! Resource 0 is coal and resource 1 is a card. -/
def buy : TurnFlow := {name := "buy",takes := [(0,2)],gives := [(1,1)]}
def sell : TurnFlow := {name := "sell",takes := [(1,1)],gives := [(0,1)]}
def cheat : TurnFlow := {name := "cheat",takes := [(1,1)],gives := [(0,2)]}
#guard (TurnFlow.bound? 2 [(0,10)] #[buy,sell]).isSome && TurnFlow.suspects 2 #[buy,sell] == []
#guard TurnFlow.bound? 2 [(0,10)] #[buy,cheat] == none && (TurnFlow.suspects 2 #[buy,cheat]).length == 2
-- One use in each turn ends the circle.
#guard (TurnFlow.bound? 2 [(0,10)] #[buy,{cheat with limit := some 1}]).isSome
-- The limit holds for the longest order: buy and sell until one coal is left.
def pool (p : List (Nat × Nat)) (i : Nat) : Nat := TurnFlow.amount p i
#guard (TurnFlow.run? 2 #[buy,sell] (pool [(0,3)]) [0,1,0]).isSome && (TurnFlow.run? 2 #[buy,sell] (pool [(0,3)]) [0,1,0,1,0]).isNone
#guard (TurnFlow.bound? 2 [(0,3)] #[buy,sell]).any (4 ≤ ·)
#guard (TurnFlow.run? 2 #[buy,cheat] (pool [(0,2)]) (List.replicate 50 [0,1]).flatten).isSome

end GamelibTest.BalanceMetagame
