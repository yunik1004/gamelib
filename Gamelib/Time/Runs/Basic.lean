import Gamelib.Time.Runs.Difference
import Gamelib.Time.Runs.Duration
import Gamelib.Time.Runs.Gaps
import Gamelib.Time.Runs.Intersection
import Gamelib.Time.Runs.Merge
import Gamelib.Time.Runs.Sampling

/-! Merge coverage, find gaps, sample predicates and intersect runs on a tick timeline. -/

namespace Gamelib.Window

/-- Count ticks in the half-open review window that at least one input covers.
Accept unsorted windows and duplicates. Merge overlaps without scanning each tick. -/
def coveredTicks (review : Window) (windows : List Window) : Nat :=
  totalTicks (review.clipRuns windows)

/-- Each covered tick contributes once, regardless of how many inputs contain it. -/
theorem coveredTicks_eq (review : Window) (windows : List Window) :
    review.coveredTicks windows =
      ((List.range' review.start (review.stop - review.start)).filter fun t =>
        windows.any (fun w => w.active t)).length := by
  apply totalTicks_eq _ (review.clipRuns_spec windows).1
  intro t
  rw [(review.clipRuns_spec windows).2, List.any_eq_true]

end Gamelib.Window
