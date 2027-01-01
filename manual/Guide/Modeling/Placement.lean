import VersoManual
import Gamelib.Core.SublistCost
import Gamelib.Core.SublistCost.Length
import Gamelib.Verification.Assignment.Constraints
import Gamelib.Verification.Assignment.Deletion
import Gamelib.Verification.Assignment.Impact
import Gamelib.Verification.Assignment.Optimization.Alternatives
import Gamelib.Verification.Assignment.Prefix
import Gamelib.Verification.Assignment.Repair.Rows
import Gamelib.Verification.Cover.Basic
import Gamelib.Verification.Cover.Capacity
import Gamelib.Verification.Cover.Conflict
import Gamelib.Verification.Cover.Placements
import Gamelib.Verification.Cover.Search

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Placement and constraints" =>
%%%
tag := "modeling-placement-and-constraints"
%%%

# Cover a board with multi-cell pieces
%%%
tag := "modeling-cover-a-board-with-multi-cell-pieces"
%%%

Import `Gamelib.Verification.Cover.Placements`, `Gamelib.Verification.Cover.Search`.

```lean
namespace ModelingExamples.CoverABoardWithMultiCellPieces
open Gamelib Gamelib.Motion

def board : List Point := [(0,0),(1,0),(0,1),(1,1)]
def domino := Cover.placements board board [.identity,.left] [(0,0),(1,0)]
#guard (Cover.solve (fun _ => domino) board [0,1]).length == 4
#guard !Cover.exactFit [0,1,2] [[0,1],[1,2]]
end ModelingExamples.CoverABoardWithMultiCellPieces
```

Supply the target cells, candidate pivots, allowed quarter turns and local shape offsets. `placements` removes duplicate footprints after sorting cells. Supply custom footprints directly for other geometries.

`Cover.exactFit_iff` characterizes exact coverage by cell membership and absence of duplicates. `Cover.solve_iff` proves that a solution appears exactly when each item has an allowed nonempty footprint in input order and the footprints cover the board exactly. The example counts both orders of the two labeled pieces. Search prunes occupied cells but enumerates all solutions, so the cost can grow exponentially.

# Check a saved inventory layout
%%%
tag := "modeling-check-a-saved-inventory-layout"
%%%

A saved layout assigns a two-cell item and a token to four slots. Slot 2 must stay occupied. The first proposal leaves slot 3 free. The second leaves slot 2 free, even though the two items fit.

Import `Gamelib.Verification.Cover.Basic`.

```lean
namespace ModelingExamples.SavedInventory
open Gamelib.Cover

def options (token : Bool) : List (List Nat) :=
  if token then [[0],[3]] else [[0,1],[1,2]]

def check (ps : List (List Nat)) :=
  validate? options [0,1,2,3] [false,true] ps (· != 2)

#guard check [[1,2],[0]] == some ⟨[[1,2],[0]],[3]⟩
#guard check [[0,1],[3]] == none
#guard check [[0,1],[0]] == none
#guard check [[0],[1,2]] == none
#guard decide (Fits options (· != 2) [0,1,2,3] [false,true] ⟨[[1,2],[0]],[3]⟩)
end ModelingExamples.SavedInventory
```

`validate?` checks one nonempty footprint per item in item order. Each footprint must match a declared list, including the order of its cells. A duplicate board cell, an overlap, an off-board cell or an empty required slot fails the check. The result keeps the proposed footprints and lists unused cells in board order.

If the save also records unused cells, use `decide (Fits ...)` to verify that list. Its order can differ from board order. To search for a replacement, use {ref "modeling-pack-an-inventory-with-spare-cells"}[`pack?`]. `pack_iff_validate` proves that search succeeds exactly when some proposal passes validation.

# Pack an inventory with spare cells
%%%
tag := "modeling-pack-an-inventory-with-spare-cells"
%%%

A bag has two rows of three cells. Two horizontal items fit with room to spare. A third needs a vertical placement. Give each item its own list of permitted rotations.

Import `Gamelib.Verification.Cover.Placements`, `Gamelib.Verification.Cover.Search`.

```lean
namespace ModelingExamples.PackAnInventoryWithSpareCells
open Gamelib Gamelib.Motion

def bag := Cover.rectangle 3 2
def options (rotate : Bool) :=
  Cover.placements bag bag (if rotate then [.identity,.left] else [.identity])
    (Cover.rectangle 2 1)

#guard (Cover.pack? options bag [false,false]).map (·.free.length) == some 2
#guard (Cover.pack? options bag [false,false,false]).isNone
#guard (Cover.pack? options bag [false,false,true]).isSome

-- A placement puzzle requires the two cells in the last column.
def spare (cell : Point) := cell.1 != 2
#guard (Cover.pack? options bag [false] spare).isNone
#guard (Cover.pack? options bag [true] spare).isSome
end ModelingExamples.PackAnInventoryWithSpareCells
```

{name Gamelib.Cover.rectangle}`Cover.rectangle` takes the width first and the height second.
It lists cells from left to right in each row, starting at the origin. A zero dimension gives an empty list.

`pack?` tries footprints in order and backtracks when a later item cannot fit. It stops at the first solution. `footprints` follows input order, so repeated item values still occupy separate cells. `free` lists the unused cells. Remove blocked cells from the board before generating placements. A duplicate board cell invalidates the board.

The optional `spare` predicate defaults to allowing any cell to remain free. Pass `fun _ => false` to find one exact cover. `pack_iff` proves that a result exists exactly when every item has an allowed nonempty footprint on a valid board. All occupied cells must be distinct and on the board, and they must cover every required cell. The worst case still requires exploring exponentially many combinations.

# Explain an inventory capacity failure
%%%
tag := "modeling-explain-an-inventory-capacity-failure"
%%%

Use `Cover.capacityIssue` to check each item against the remaining cells before trying combinations. A footprint must be nonempty and every occurrence of a cell must fit on the board.

Import `Gamelib.Verification.Cover.Search`.

```lean
namespace ModelingExamples.ExplainAnInventoryCapacityFailure
open Gamelib.Cover

def options (item : Nat) :=
  if item == 0 then [[0,1],[1,2]] else [[0]]

#guard capacityIssue options [0,1] [0,1] == some (.tooSmall 3 2)
#guard capacityIssue options [0,2] [0,1] == some (.stranded 0)
#guard capacityIssue options [0,1,2,3] [0,1] (· != 3) == some (.uncovered 0 1)
#guard capacityIssue options [0,1,2] [0,1] == none
#guard pack? options [0,1,2] [0,1] == some ⟨[[1,2],[0]],[]⟩
end ModelingExamples.ExplainAnInventoryCapacityFailure
```

- `.stranded item` means the item has no usable footprint.
- `.tooSmall minimum available` compares the sum of the smallest usable footprints with the board size.
- `.uncovered maximum required` sums the most required cells each item can cover. The sum can count overlapping cells more than once. Even this upper bound falls short.

`Cover.reachableIssue` also counts which cells the items can use. Both checks below see two items and three cells. Each item can reach cell 0. Neither can reach cell 2. The first check counts cell 0 twice when estimating how many required cells the items can cover.

Import `Gamelib.Verification.Cover.Capacity`.

```lean
namespace ModelingExamples.ExplainAnInventoryCapacityFailure2
open Gamelib.Cover

def slots (_ : Nat) := [[0],[1]]
def board := [0,1,2]

#guard capacityIssue slots board [0,1] (· == 1) == none
#guard reachableIssue slots board [0,1] (· == 1) == some (.uncovered 1 2)
#guard reachableIssue slots board [0,1,2] == some (.tooSmall 3 2)
#guard reachableIssue slots board [0,1] (· == 2) == none
end ModelingExamples.ExplainAnInventoryCapacityFailure2
```

For a board with distinct cells, `reachableIssue` counts each usable cell once. It caps the coverage estimate at the number of usable required cells. `capacityIssue_sound` and `reachableIssue_sound` prove that any reported issue rules out every valid packing. A clean report still allows conflicts between items or duplicate board cells.

Both `pack?` and `solve` run `reachableIssue` on the remaining board before branching. This costs an extra scan of candidate cells. It can reject 31 items competing for the same 30 cells in a larger inventory before trying any arrangement.

# Find an overloaded region
%%%
tag := "modeling-find-an-overloaded-region"
%%%

Two small pieces can use only cells 0 and 1. A long piece must occupy one of those cells and one outside. The four cells on the board meet the overall demand, but the two shared cells would have to hold three occupied positions.

Import `Gamelib.Verification.Cover.Search`.

```lean
namespace ModelingExamples.FindAnOverloadedRegion
open Gamelib.Cover

def pieces (long : Bool) :=
  if long then [[0,2],[1,3]] else [[0],[1]]

def board := [0,1,2,3]
def inventory := [true,false,false]

#guard reachableIssue pieces board inventory == none
#guard overload? pieces board inventory == some ([0,1],3)
#guard (pack? pieces board inventory).isNone
#guard (pack? pieces board [true,false]).isSome
end ModelingExamples.FindAnOverloadedRegion
```

`overload?` forms one region per item from the union of its individually valid footprints. For each distinct region smaller than the board, it sums the fewest cells each item must use inside that region. An item with no usable footprint contributes zero. Use `capacityIssue` to identify stranded items.

If the individual regions pass, `overload?` can also find a conflict across overlapping regions. Here two pairs of dominoes share the middle two cells. Each pair fits its own four-cell region. Together they need eight cells out of six. The last piece can use only the three cells outside that region.

Import `Gamelib.Verification.Cover.Search`.

```lean
namespace ModelingExamples.FindAnOverloadedRegion2
open Gamelib.Cover

def choices : Nat → List (List Nat)
  | 0 => [[0,1],[2,3]]
  | 1 => [[2,3],[4,5]]
  | _ => [[6],[7],[8]]

#guard reachableIssue choices (List.range 9) [0,0,1,1,2] == none
#guard overload? choices (List.range 9) [0,0,1,1,2] == some ([0,1,2,3,4,5],8)
#guard (pack? choices (List.range 9) [0,0,1,2]).isSome
end ModelingExamples.FindAnOverloadedRegion2
```

Cover imports `Gamelib.Verification.Matching` to propose a combined region. A piece whose smallest footprint uses two cells gets two independent requests for any cells it can reach. Each cell accepts one request. If matching reports an overload, Cover checks that region against the original footprints before rejecting the inventory.

`overload_region` proves that a report lists a nonempty proper sublist of the board in board order and that demand exceeds its size. `overload_sound` proves that no packing exists, even if all cells may stay empty. A result of `none` leaves other conflicts possible. For example, independent requests can fit even when every horizontal placement intersects every vertical placement.

`pack?` and `solve` run this check once before searching. Each distinct region adds a scan of the valid footprints. For deeper branches the search uses the cheaper whole-inventory bounds from `reachableIssue`.

# Isolate competing items
%%%
tag := "modeling-isolate-competing-items"
%%%

Three rings share two sockets. A charm uses its own slot. The inventory has four cells, so the capacity check passes.

Import `Gamelib.Verification.Cover.Conflict`.

```lean
namespace ModelingExamples.IsolateCompetingItems
open Gamelib.Cover

inductive Item where
  | ring | charm
  deriving BEq
open Item

def slots : Item → List (List Nat)
  | ring => [[0], [1]]
  | charm => [[3]]

def board := [0,1,2,3]
def items := [ring,charm,ring,ring]

#guard (capacityIssue slots board items).isNone
#guard conflict? slots board items == some [ring,ring,ring]
#guard (conflict? slots board items).map (candidateCells slots board) == some [0,1]
#guard conflict? slots board [ring,charm,ring] == none
end ModelingExamples.IsolateCompetingItems
```

`conflict_minimal` proves that the returned sublist fails and every shorter sublist of it fits. Input order can change which conflict you get. Another conflict elsewhere in the inventory may be smaller. A board with duplicate cells returns `some []` because even an empty inventory fails.

`candidateCells` lists cells in board order. It includes a cell if any single footprint fits there, even when the footprints cannot coexist. Two pieces can conflict on a square board if one must fill a row and the other must fill a column.

Use `conflict?` for diagnostics on small inventories. It repeats the packing search as it removes items. Every cell must allow empty space for this check. Removing an item could otherwise leave a required cell uncovered. The sublist search uses `Gamelib.Verification.Assignment.Isolation`.

# Find incompatible occupancy requirements
%%%
tag := "modeling-find-incompatible-occupancy-requirements"
%%%

A two-cell piece can slide along a three-cell strip. Either end can be occupied on its own. Requiring both ends makes placement impossible, even though the piece covers two cells.

Import `Gamelib.Verification.Cover.Conflict`.

```lean
namespace ModelingExamples.FindIncompatibleOccupancyRequirements
open Gamelib.Cover

def slide (_ : Unit) := [[0,1],[1,2]]
def board := [0,1,2]

#guard capacityIssue slide board [()] (· == 1) == some (.uncovered 1 2)
#guard coverageConflict? slide board [()] (· == 1) == some [0,2]
#guard coverageConflict? slide board [()] (fun _ => false) == some [0,2]
#guard coverageConflict? slide board [()] (· == 0) == none
#guard coverageConflict? slide board [()] (· == 2) == none
#guard coverageConflict? slide board [(),()] (· == 1) == some []
end ModelingExamples.FindIncompatibleOccupancyRequirements
```

Pass the same `spare` predicate as for `pack?`. A value of `true` lets that cell stay empty. The search keeps every item and relaxes occupancy requirements one at a time.

- `none` means the original packing succeeds.
- `some []` means packing fails even with all cells optional. Check for duplicate board cells and use `conflict?` to isolate competing items.
- `some cells` with a nonempty list identifies one conflict in board order. Requiring just those cells fails. Every proper sublist succeeds with the remaining board cells optional, as proved by `coverageConflict_minimal`.

Other conflicts can coexist. After changing a requirement, run `pack?` again with all remaining requirements.

# Check whether a design choice is forced
%%%
tag := "modeling-check-whether-a-design-choice-is-forced"
%%%

Two clothing slots accept several asset IDs. In this example each ID's first digit identifies its color family. The slots must use different families. The helmet can use two files, but each valid outfit has the same color scheme.

Import `Gamelib.Verification.Assignment.Constraints`, `Gamelib.Verification.Assignment.Optimization.Alternatives`.

```lean
namespace ModelingExamples.CheckWhetherADesignChoiceIsForced
open Gamelib

def family (asset : Nat) := asset / 10
def compatible (a b : Nat) := family a != family b
def slots := [[11,12,21],[22]]

#guard Assignment.support compatible id slots 0 == [11,12]
#guard Assignment.solveAt compatible slots 0 (· == 21) == none
#guard Assignment.classifyBy compatible id slots == .multiple [11,22] [12,22]
#guard Assignment.classifyBy compatible family slots == .unique [11,22]

def price (asset : Nat) := if asset == 12 then 3 else 1
#guard Assignment.classifyMinimumBy compatible id slots [] [] (.additive price) ==
  .unique [11,22]
#guard Assignment.classifyMinimumBy compatible id slots [] [] (.additive family) ==
  .multiple [11,22] [12,22]

#guard Assignment.optimalSupport compatible id slots [] [] (.additive family) ==
  some (3,[[11,12],[22]])
end ModelingExamples.CheckWhetherADesignChoiceIsForced
```

`classifyBy` compares the list of keys in row order. With `id`, every distinct file ID counts. With `family`, the two helmets count as the same choice. `classifyBy_sound` proves that a unique result fixes every key across all valid assignments. An empty problem has one solution, the empty list.

`support` checks each distinct key in the requested row and returns those that work in at least one complete assignment. It returns an empty list for a missing row. For a single condition, use `solveAt` to search once.

Use `classifyMinimumBy` to compare only the least expensive assignments. With `price`, file 11 costs less than file 12, so the minimum fixes both IDs. Charging by family gives two optimal assignments with different file IDs. The search first finds a minimum, then tries to change one key at a time under that cost cap. Other rows can change too. It stops at the first alternative and may run one extra search per row.

`classifyMinimumBy_sound` proves that both witnesses have minimum cost and different key sequences, or that every minimum has the same keys as the unique result. `classifyMinimumBy_impossible_iff` rules out every feasible assignment when the result is `.impossible`.

Use `optimalSupport` to identify every fixed row, even when several assignments tie. Here the first row can use file 11 or 12 and the second must use file 22. The search computes the minimum once. For each row it keeps the first solution’s key and checks the remaining distinct keys under that cost cap. `optimalSupport_spec` proves that each listed key occurs in a minimum-cost solution and no such key is missing. A feasible empty assignment returns its score and an empty list. Infeasible inputs give `none`.

# Explain the cost of combined requests
%%%
tag := "modeling-explain-the-cost-of-combined-requests"
%%%

Two rows offer variants priced in ticks. Pinning both rows to their slower variants raises the total from two ticks to five. A third request repeats the first one.

Import `Gamelib.Verification.Assignment.Impact`.

```lean
namespace ModelingExamples.ExplainTheCostOfCombinedRequests
open Gamelib

def pin (p : Nat × Nat) := Assignment.Restriction.pin id p.1 p.2
def check := Assignment.requestCost (fun _ _ => true) pin [] [] (.additive id)
  [[1,2],[1,3]]

#guard check [(0,2),(1,3),(0,2)] == some (.priced 2 [2,3] 5 [(1,3),(0,2)])
#guard check [(0,1),(0,2)] == some (.conflict [(0,1),(0,2)])
#guard check [(2,1)] == none
end ModelingExamples.ExplainTheCostOfCombinedRequests
```

- `.priced baseline choices total core` gives the minimum before the requests, one selection satisfying them and the new minimum. The core alone forces the full new minimum. Every proper sublist admits a cheaper selection. An unchanged price gives an empty core.
- `.conflict core` means the original problem has a solution but the requests prevent one. Removing any request from the core makes that smaller set feasible.
- `.impossible` means the original problem already has no solution.
- `none` indicates an invalid row index.

Counts, hard limits and the final predicate stay fixed. The solver computes the minimum before and after applying the requests. An empty request list reuses the original result. To isolate a cause, the solver can run one extra search per request. For a conflict, each search stops at the first feasible selection. For a price increase to `n`, it stops at the first selection costing at most `n - 1`. The core is minimal under deletion. A shorter explanation may exist elsewhere in the input.

For a custom optimizer that accepts a list of limits and an objective, use `Assignment.compareWithin`. It uses the same feasibility checks as `requestCost`. If the optimizer only returns a minimum for each request list, use `Assignment.compareCosts`. The theorem `compareWithin_eq` proves that both produce the same selections, prices and cores. The optimizer must find exact minima, and the cost cap must admit exactly the selections within its bound.

# Find single deletions that restore feasibility
%%%
tag := "modeling-prefix-repairs"
%%%

A scene can display three badges. Each row requests a number of slots. Rows 0 and 2 together require four. With one more slot requested later, removing either row suffices. With two more slots, no single removal suffices.

Import `Gamelib.Verification.Assignment.Prefix`.

```lean
namespace ModelingExamples.PrefixRepairs
open Gamelib.Assignment

def slots (rows : List Nat) : Option Nat :=
  if rows.sum ≤ 3 then some (3 - rows.sum) else none

#guard prefixConflict? slots [2,0,2,1] == some [0,2]
#guard singleRepairs? slots [2,0,2,1] == some [0,2]
#guard singleRepairs? slots [2,0,2,2] == some []
#guard singleRepairs? slots [2,0,1] == none
end ModelingExamples.PrefixRepairs
```

Supply a solver that accepts the empty list and preserves success when you remove any rows without reordering the rest. A rule that requires a prerequisite row can violate this condition. In that case the search may miss repairs.

`prefixConflict?` finds the first failing prefix and drops dispensable rows. Another conflict may contain fewer rows. Each single deletion that repairs the full input must remove a row in this conflict. `singleRepairs?` tests those candidates against the full input and returns all successful indices in their original order.

# Minimize the cost of removing rows
%%%
tag := "modeling-budget-deletion"
%%%

A panel has room for two entries. Pin the title at index 0. Removing the map costs three points, and removing either hint costs one. The solver accepts the entries that remain after deletion.

Import `Gamelib.Verification.Assignment.Deletion`.

```lean
namespace ModelingExamples.BudgetDeletion
open Gamelib.Assignment

def panel (rows : List String) : Option Nat :=
  if rows.length ≤ 2 then some (2 - rows.length) else none

theorem smaller {xs ys : List String} (sub : ys.Sublist xs)
    (ok : (panel xs).isSome) : (panel ys).isSome := by
  simp [panel] at ok ⊢
  exact Nat.le_trans sub.length_le ok

def rows := ["Title","Map","Hint","Hint"]
def cost (i : Nat) := if i == 1 then 3 else 1
def repair (budget : Nat) := repairByDeletion? panel (· != 0) cost budget rows smaller

#guard repair 1 == none
#guard repair 2 == some [2,3]
#guard removeRows rows [3,2,3,99] == ["Title","Map"]
end ModelingExamples.BudgetDeletion
```

The proof `smaller` lets the search skip a branch when even deleting every remaining editable row cannot satisfy the rule. The solver may still run exponentially many times. A rule that requires a prerequisite row may fail this proof obligation.

`repairByDeletion_spec` proves minimum cost over the allowed indices. `repairByDeletion_none_iff` characterizes failure under the budget. An input that already passes returns `some []`, even when some deletions cost zero. At equal cost the search keeps the earliest row where two choices differ. Apply indices together with `removeRows` to preserve original positions. Duplicate and out-of-range indices have no additional effect.

# Isolate conflicting design requests
%%%
tag := "modeling-isolate-conflicting-design-requests"
%%%

Three player markers must use distinct colors. Each marker can use red, blue or green. A designer asks to reserve green for the environment. Any two markers can avoid green. All three cannot.

Import `Gamelib.Verification.Assignment.Constraints`.

```lean
namespace ModelingExamples.IsolateConflictingDesignRequests
open Gamelib

def markers := List.replicate 3 ["red","blue","green"]
def avoidGreen (i : Nat) : Assignment.Restriction String :=
  ⟨i, fun color => color != "green"⟩

#guard Assignment.restrictRows avoidGreen markers [3] == none
#guard Assignment.supportWith (· != ·) id avoidGreen markers [0,2] 1 == ["green"]
#guard Assignment.supportWith (· != ·) id avoidGreen markers [0,1,2] 1 == []
#guard Assignment.solveWith (· != ·) avoidGreen markers [0,2] ==
  some ["red","green","blue"]
#guard Assignment.diagnose (· != ·) avoidGreen markers [0,1,2] ==
  .conflict [0,1,2]
#guard Assignment.diagnose (· != ·) avoidGreen markers [3] == .invalidRow 3
#guard Assignment.diagnose (· != ·) avoidGreen [["red"],["red"]] [] == .impossible
end ModelingExamples.IsolateConflictingDesignRequests
```

Supply requests in your own type and map each one to a zero-based row and a predicate. Use `Assignment.Restriction.pin key i k` to require a specific key. Multiple requests on one row must all hold.

When markers 0 and 2 avoid green, marker 1 must use it. {name Gamelib.Assignment.supportWith}`Assignment.supportWith` lists the keys that can appear at one row in a complete solution. It keeps the first occurrence of each key after filtering. A missing row or an impossible request gives an empty list. Use {name Gamelib.Assignment.restrictRows}`Assignment.restrictRows` to distinguish a missing request row (`none`) from a row with no remaining candidates (`some` with an empty row).

Use `solveWith` for a witness and `diagnose` to explain failures. The diagnostic checks row indices first. It returns `.assigned` with a complete solution, `.impossible` when the original design has no solution, or `.conflict` with a nonempty sublist of requests. The original rows remain in place throughout the check.

`diagnose_sound` proves that every proper sublist of the reported conflict admits a solution. A separate conflict elsewhere in the request list can still prevent a solution. Diagnosis may rerun the search once per request.

# Minimize the cost of unmet preferences
%%%
tag := "modeling-minimize-the-cost-of-unmet-preferences"
%%%

Keep green off marker 0. Using green on marker 1 costs eight points and using it on marker 2 costs three. With three distinct colors, the cheapest assignment puts green on marker 2.

Import `Gamelib.Verification.Assignment.Repair.Rows`.

```lean
namespace ModelingExamples.MinimizeTheCostOfUnmetPreferences
open Gamelib.Assignment

def markers := List.replicate 3 ["red","blue","green"]
def avoidGreen (i : Nat) : Restriction String :=
  ⟨i, fun color => color != "green"⟩
def cost (i : Nat) := if i == 1 then 8 else 3

#guard repair (· != ·) avoidGreen cost markers [0] [1,2] ==
  .assigned ["red","blue","green"] [2] 3
#guard repair (· != ·) avoidGreen cost markers [0,1,2] [] == .impossible
#guard repair (· != ·) avoidGreen cost markers [] [3] == .invalidRow 3
#guard repairWithin (· != ·) avoidGreen cost markers [0] [1,2] 2 == none
#guard repairWithin (· != ·) avoidGreen cost markers [0] [1,2] 3 ==
  some (["red","blue","green"],3)
end ModelingExamples.MinimizeTheCostOfUnmetPreferences
```

Pass required requests first, then preferences. An invalid row in either list takes precedence over infeasibility. Use `diagnose` on the required requests to investigate an `.impossible` result.

`repair_sound` proves that the assignment satisfies every required request and minimizes the sum of penalties over all such assignments. The result lists unmet preferences in input order. Each occurrence contributes its own cost, including duplicates. A zero-cost preference can still appear on the list.

Use `repairWithin` to set an inclusive cost limit. The theorem `repairWithin_iff` characterizes success by valid indices and the existence of an assignment within budget. The theorem `repairWithin_valid` proves that the returned assignment minimizes cost among all assignments that meet the requirements.

The unbounded search first tries to satisfy every request. If that fails, it splits each affected row into candidates that satisfy the next preference and candidates that violate it. It explores the satisfying group first and skips branches that cannot lower the best cost. Ties favor the first solution found. Repeated preferences still count toward the total, but each complete assignment belongs to only one branch at each split. The search can still take exponential time as the number of rows grows.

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

`cheapest_spec` proves minimum total cost within the inclusive budget. `cheapestUpward_eq` proves that pruning returns the same result, including the choice on ties. Use `cheapestBetween?` for two checks when adding entries preserves the first and removing entries preserves the second. After skipping an entry, the search checks whether all remaining entries together with the chosen ones can still cover every screen. After taking an entry, it checks whether the chosen entries fit the panel. `cheapestBetween_eq` proves equality with `cheapest?` on the conjunction.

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
