import VersoManual
import Gamelib.Core.SublistCost
import Gamelib.Core.SublistCost.Length

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Subsequence costs and budgets" =>

# Select a minimum-cost subsequence
%%%
tag := "modeling-select-a-minimum-cost-subsequence"
%%%

Use `SublistCost.cheapest?` with any Boolean check. Use `SublistCost.cheapestUpward?` when adding entries to a passing subsequence preserves acceptance. For example, a player needs at least two upgrades. The three available upgrades cost 4, 1 and 2.

Import `Gamelib.Core.SublistCost`.

```lean
namespace ModelingExamples.SelectAMinimumCostSubsequence
open Gamelib.SublistCost

def enough (xs : List Nat) := decide (2 ≤ xs.length)

theorem upward (xs ys : List Nat) (sub : xs.Sublist ys) (ok : enough xs) : enough ys :=
  decide_eq_true (Nat.le_trans (of_decide_eq_true ok) sub.length_le)

#guard cheapestUpward? id [4,1,2] enough 3 upward == some [1,2]
#guard cheapestUpward? id [4,1,2] enough 2 upward == none
#guard cheapest? id [4,1,2] (fun xs => xs.length == 1) 3 == some [1]
end ModelingExamples.SelectAMinimumCostSubsequence
```

The last check requires exactly one upgrade. Adding a second upgrade breaks that rule, so the search must still consider subsequences when the full list fails.

`cheapest_spec` proves minimum total cost within the inclusive budget. `cheapestUpward_eq` proves that pruning returns the same result, including the choice on ties. Use `cheapestBetween?` for two checks when adding entries preserves the first and removing entries preserves the second. For example, {ref "text-choose-caption-bundles-across-screens"}[caption coverage] survives additions, and panel capacity survives removals. After skipping an entry, the search checks whether all remaining entries together with the chosen ones can still cover every screen. After taking an entry, it checks whether the chosen entries fit the panel. `cheapestBetween_eq` proves equality with `cheapest?` on the conjunction.

All three searches prefer skipping the earliest differing entry. An accepted empty list always wins, even if some entries cost zero.

# Prefer fewer upgrades at equal cost
%%%
tag := "modeling-cost-then-length"
%%%

A player needs two armor points. Each upgrade costs one coin per point. The heavy plate grants two points and the two light plates grant one each. Both choices cost two coins. To leave a slot free, prefer the heavy plate.

Import `Gamelib.Core.SublistCost`, `Gamelib.Core.SublistCost.Length`.

```lean
namespace ModelingExamples.Armor
open Gamelib.SublistCost

def plates := [2, 1, 1]
def protects (xs : List Nat) := decide (2 ≤ xs.sum)

def equip (coins : Nat) :=
  cheapest? (costThenLength id plates.length) plates protects
    (lengthBudget plates.length coins)

#guard cheapest? id plates protects 2 == some [1, 1]
#guard equip 2 == some [2]
#guard equip 1 == none
end ModelingExamples.Armor
```

Use the same catalog length for both arguments. For a catalog of size `n`, multiply the cost by `n + 1` and add the number of selected entries. Saving one coin outweighs any difference in length. With `lengthBudget`, even a selection of all `n` entries fits at the exact coin limit. If cost and length both tie, the search skips the earliest differing entry.

# Reuse a selection after a budget change
%%%
tag := "modeling-change-selection-budget"
%%%

A player must choose exactly two abilities. Each costs two points. All three pairs tie at four points, so the search skips Dash and selects Glide and Jump. Raising the budget leaves that choice intact.

Import `Gamelib.Core.SublistCost`.

```lean
namespace ModelingExamples.ChangeBudget
open Gamelib.SublistCost

def choose (budget : Nat) :=
  cheapest? (fun _ => 2) ["Dash","Glide","Jump"] (fun xs => xs.length == 2) budget

theorem atFour : choose 4 = some ["Glide","Jump"] := by decide

theorem atAnyBudget (budget : Nat) :
    choose budget = if 4 ≤ budget then some ["Glide","Jump"] else none := by
  unfold choose at *
  simpa using cheapest_change_budget (fun _ => 2) atFour budget

#guard choose 3 == none
#guard choose 100 == some ["Glide","Jump"]

example (catalog : List String) (price : String → Nat) (budget : Nat)
    (allowed : List String → Bool) :
    cheapest? price (catalog.filter fun x => decide (price x ≤ budget)) allowed budget =
      cheapest? price catalog allowed budget := by
  apply cheapest_filter
  intro x _ removed affordable
  simp [affordable] at removed

end ModelingExamples.ChangeBudget
```

`cheapest_skip` proves the tie rule. If the tail can supply an accepted selection at the winning price, skipping the first entry gives the same result. With a successful search in hand, `cheapest_change_budget` proves the answer for any new budget. Compare the selected price with the new budget to reuse the answer. A failed search alone gives no answer for a larger budget.

Before searching, you can discard abilities that cost more than the entire budget. {name Gamelib.SublistCost.cheapest_filter}`cheapest_filter` proves that filtering preserves the exact selection. To drop an affordable entry too, prove that removing it from any accepted list leaves an accepted list. A zero price alone gives no such guarantee.

For {ref "modeling-budget-deletion"}[row deletions], `Assignment.repairByDeletion_change_budget` gives the same guarantee for the exact indices. Keep the input, solver, editable rows and costs fixed.

The compiled searches keep the running cost and skip further price checks once a branch reaches zero. On long lists they store pending choices on the heap. For 100,000 individually unaffordable items, only the empty selection reaches the acceptance test. If every subset fits the budget and none passes your test, the search can still visit all subsets.
