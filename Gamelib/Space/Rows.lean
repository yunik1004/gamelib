import Gamelib.Core.Grouping.Hashed
import Gamelib.Core.Threshold.Basic
import Std.Data.HashSet

/-! Remove full rows from a sparse board. Keep the payload of each remaining cell. -/

namespace Gamelib.Rows

/-- Count columns from the left and rows from the bottom. Both start at zero. -/
structure Cell (A : Type) where
  x : Nat
  y : Nat
  value : A
  deriving Repr, DecidableEq

/-- List the original row numbers in ascending order. Keep cells in input order. -/
structure Result (A : Type) where
  cleared : List Nat
  cells : List (Cell A)
  deriving Repr, DecidableEq

variable {A : Type}

private def full (width : Nat) (cells : List (Cell A)) : List Nat :=
  let counts := countByKey Cell.y cells
  (counts.keys.filter fun y => counts[y]?.getD 0 == width).mergeSort

private def compact (removed : Array Nat) (c : Cell A) : Option (Cell A) :=
  let below := Threshold.least (fun i => removed[i]?.getD c.y ≥ c.y) removed.size
  if removed[below]? == some c.y then none else some { c with y := c.y - below }

/-- Reject zero dimensions, repeated positions and cells outside the board.
Remove all full rows in one step. Move each remaining cell down by the number
of full rows below it. Empty rows keep their space. -/
def clear? (width height : Nat) (cells : List (Cell A)) : Option (Result A) :=
  let positions := cells.map fun c => (c.x,c.y)
  if 0 < width && 0 < height && (cells.all fun c => c.x < width && c.y < height) &&
      (Std.HashSet.ofList positions).size == cells.length then
    let rows := full width cells
    some ⟨rows,cells.filterMap (compact rows.toArray)⟩
  else none

theorem mem_cleared {width height : Nat} {cells : List (Cell A)} {out : Result A}
    (ok : clear? width height cells = some out) (y : Nat) :
    y ∈ out.cleared ↔ (cells.map Cell.y).count y = width := by
  simp only [clear?] at ok
  split at ok <;> simp_all
  subst out
  simp [full,countByKey_lookup]
  intro h
  apply Classical.byContradiction
  intro missing
  have count := countByKey_lookup Cell.y cells y
  simp [missing,h] at count
  omega

end Gamelib.Rows
