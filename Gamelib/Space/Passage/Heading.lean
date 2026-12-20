import Gamelib.Interaction.Heading
import Gamelib.Space.Passage.Dash

/-! Check eight-way grid dashes for rectangular actors. -/

namespace Gamelib.FloorPlan

variable (plan : FloorPlan) (size start : Point2)

private def diagonal (dx dy : GridMove) (distance : Nat) (allowCornerCut : Bool) :
    Option (Point2 × Nat) :=
  let step (p : Point2) : Option Point2 := do
    let x ← dx.destination p
    let q ← dy.destination x
    guard (plan.fits size q)
    if !allowCornerCut then
      guard (plan.fits size x && plan.fits size (p.1,q.2))
    return q
  let rec walk (p : Point2) (done : Nat) : Nat → Point2 × Nat
    | 0 => (p,done)
    | n+1 =>
      match step p with
      | none => (p,done)
      | some q => walk q (done+1) n
  if plan.fits size start then some (walk start 0 distance) else none

/-- Return the last legal anchor and the number of steps. Return `none` for
an invalid start. North decreases the grid row. A diagonal step moves one
cell on each axis. Each diagonal landing must fit. If `allowCornerCut` is
false, both adjacent axial placements must also fit. Cardinal directions
use `dash`. Diagonal checks stop at the first blocked step. -/
def dashHeading (heading : Analog.Heading) (distance : Nat) (allowCornerCut : Bool) :
    Option (Point2 × Nat) :=
  match heading with
  | .east => plan.dash size start (.east distance)
  | .north => plan.dash size start (.north distance)
  | .west => plan.dash size start (.west distance)
  | .south => plan.dash size start (.south distance)
  | .northEast => plan.diagonal size start (.east 1) (.north 1) distance allowCornerCut
  | .northWest => plan.diagonal size start (.west 1) (.north 1) distance allowCornerCut
  | .southWest => plan.diagonal size start (.west 1) (.south 1) distance allowCornerCut
  | .southEast => plan.diagonal size start (.east 1) (.south 1) distance allowCornerCut

theorem dashHeading_none_iff (heading : Analog.Heading) (distance : Nat) (allowCornerCut : Bool) :
    plan.dashHeading size start heading distance allowCornerCut = none ↔
      plan.fits size start = false := by
  cases heading <;> simp [dashHeading,dash_none_iff,diagonal]

end Gamelib.FloorPlan
