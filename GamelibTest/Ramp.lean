import Gamelib.Core.Ramp

open Gamelib

#guard proportion? 0 0 == none
#guard proportion? 1 0 == none
#guard proportion? 0 4 == some 0
#guard proportion? 4 4 == some 1
#guard proportion? 5 4 == none
#guard proportion? 3 12 == some (1/4)
#guard proportion? (10^40) (3*10^40) == some (1/3)
#guard (proportion? 6 8).any (· ≥ 3/4)
#guard !(proportion? 6 8).any (· > 3/4)
#guard Ramp.fraction 0 1 == 0 && Ramp.fraction 4 5 == 1

example (part total : Nat) (pos : 0 < total) (le : part ≤ total) :
    proportion? part total = some ((part : Rat) / total) :=
  proportion?_of_le pos le

example (part total : Nat) (q : Rat) (found : proportion? part total = some q) :
    0 ≤ q ∧ q ≤ 1 :=
  proportion?_bounds found

example (part total : Nat) :
    proportion? part total = none ↔ total = 0 ∨ total < part :=
  proportion?_none_iff part total

example (part total : Nat) :
    proportion? part total = some 0 ↔ 0 < total ∧ part = 0 :=
  proportion?_zero_iff part total

example (part total : Nat) :
    proportion? part total = some 1 ↔ 0 < total ∧ part = total :=
  proportion?_one_iff part total
