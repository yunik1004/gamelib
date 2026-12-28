import Gamelib.Core.Decimal
import Gamelib.Interaction.Menu.Shape

/-! Buttons in a ring around a point, for example around a building place or a hand. The ring moves away from the border and from other plates, and keeps its form. -/

namespace Gamelib.Menu

/-- `count` square buttons with a side of `side` units and at least `gap` units between them. The first one stands above the middle, and the others follow with the clock. `hole` is the side of a square in the middle that stays free. -/
structure Ring where
  count : Nat
  side : Rat
  gap : Rat := 8
  hole : Rat := 0
  deriving Repr, DecidableEq, Inhabited

namespace Ring
/-- The upper left corners of all buttons around the point (0,0), at this distance from the middle to the middle of each button. Places are rounded to whole units. -/
def corners (r : Ring) (radius : Nat) : List P := (List.range r.count).map fun k =>
  let a := 6.283185307179586*k.real/r.count.real
  let whole (x : Float) : Rat := (x.round.toInt64.toInt : Rat)
  ⟨whole (radius.real*a.sin)-r.side/2,-whole (radius.real*a.cos)-r.side/2⟩

private def free (gap : Rat) (a : P) (s : Rat) (b : P) (t : Rat) : Bool := a.x+s+gap ≤ b.x || b.x+t+gap ≤ a.x || a.y+s+gap ≤ b.y || b.y+t+gap ≤ a.y

/-- No two buttons and no button and the hole are nearer than the gap. -/
def fits (r : Ring) (l : List P) : Bool :=
  l.zipIdx.all fun (a,i) => (l.drop (i+1)).all (fun b => free r.gap a r.side b r.side) && (r.hole = 0 || free r.gap a r.side ⟨-r.hole/2,-r.hole/2⟩ r.hole)

/-- The smallest whole distance at which the buttons fit, up to `most`. -/
def radius? (r : Ring) (most : Nat := 2000) : Option Nat := (List.range (most+1)).find? fun n => r.fits (r.corners n)

/-- Place the ring around `center`. All buttons must lie in the upright box `room`, given as left, top, right and bottom, and touch none of the plates in `keep`. The ring moves by the shortest way in steps of `step` units, at most `far` units to each side.
The answer holds the shift and the upper left corner of each button. It is `none` if no place fits. A great shift hides which point the ring belongs to, so limit it. -/
def place (r : Ring) (center : P) (room : Rat × Rat × Rat × Rat) (keep : List Shape := []) (step : Nat := 10) (far : Nat := 400) : Option (P × List P) := do
  let l := r.corners (← r.radius?)
  let (x,y,x',y') := room
  let ok (d : P) : Bool := l.all fun p =>
    let p := p+center+d
    x ≤ p.x && y ≤ p.y && p.x+r.side ≤ x' && p.y+r.side ≤ y' && keep.all fun s => s.apart (.box p.x p.y r.side r.side)
  let n := far/max 1 step
  let one := (List.range (2*n+1)).map fun (i : Nat) => ((i : Int)-n)*step
  -- The nearest shifts come first.
  let shifts := (one.flatMap fun a => one.map fun b => (a*a+b*b,a,b)).mergeSort fun a b => a.1 ≤ b.1
  let d ← if ok ⟨0,0⟩ then some ⟨0,0⟩ else (shifts.map fun s => (⟨s.2.1,s.2.2⟩ : P)).find? ok
  return (d,l.map (·+center+d))
end Ring
end Gamelib.Menu
