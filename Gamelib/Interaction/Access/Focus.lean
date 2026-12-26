import Gamelib.Interaction.Interface
import Gamelib.Verification.Flow

/-! Audit focus transitions between live widgets. -/

namespace Gamelib.Panel
variable {I S K A : Type} [DecidableEq I] [Hashable I] (p : Panel I S K A)

/-- Use only live widgets for navigation. A disabled destination cannot serve as a bridge. -/
def focusAudit [DecidableEq K] [Hashable K] (s : S) (moves : Transitions I K) (start : I) (exits : List I) :=
  let live := p.focusOrder s
  (moves.restrictTo live).audit live start exits

end Gamelib.Panel
