import Gamelib.Core.Probability.Pool

open Gamelib Pool

namespace PoolTest

def third : Distribution Nat := die 2 4
/-- A die with one face that counts twice. -/
def great : Distribution Nat := ⟨[(0,3),(1,2),(2,1)],by decide⟩

#guard mean third == 1/3
#guard mean (roll third 0) == 0
#guard (roll third 2).probability (· == 2) == 1/9
#guard atLeast (roll third 3) 1 == 19/27
#guard atLeast (roll third 3) 4 == 0
#guard mean (roll great 6) == 4
-- One die against one die: a hit needs a success of the attack and none of the defense.
#guard (damage third 1 1).probability (· == 1) == 2/9
#guard mean (damage third 0 5) == 0
#guard (damage third 4 0).entries.length == 5
-- All 6^4 rolls of two dice against two dice, counted one by one.
def rolls : List (Nat × Nat) := (List.range 1296).map fun n => let hit (k : Nat) := if n/6^k%6 < 2 then 1 else 0; (hit 0 + hit 1,hit 2 + hit 3)
#guard [0,1,2].all fun k => (damage third 2 2).probability (· == k) == ((rolls.countP fun (a,d) => a-d == k : Nat) : Rat)/1296
#guard ((damage third 9 6).rates.map (·.2)).sum == 1
#guard (table third 5 4).size == 6 && (table third 5 4).all (·.size == 5)
#guard (((table third 5 4)[4]?).bind (·[3]?)).map (·.1) == some (mean (damage third 4 3))
-- A die that never succeeds gives no damage, and a die without a face is no die.
#guard mean (damage (die 0 1) 8 0) == 0
#guard_msgs (drop error) in example : Distribution Nat := die 0 0

example : mean (roll third 12) = 12 * mean third := mean_roll third 12
example (a d : Nat) : mean (damage third a d) ≤ mean (damage third (a+1) d) := damage_attack ..
example (a d : Nat) : mean (damage third a (d+1)) ≤ mean (damage third a d) := damage_defense ..

end PoolTest
