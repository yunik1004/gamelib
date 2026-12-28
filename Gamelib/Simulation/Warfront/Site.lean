import Gamelib.Core.Decimal
import Gamelib.Simulation.Warfront.Battle

/-! A field of `Warfront` with real sizes in meters: rocks and buildings as solids, gaps that the widest unit passes, walking times and equal halves. -/

namespace Gamelib.Warfront
open Blockout (Vec)
namespace Ground
variable (g : Ground)

private def meters (x : Int) : Float := Float.ofInt x/100

/-- The field as solids: the ground, each rock as a box with the height `high` in meters, and each building as a cylinder. `buildings` holds a name, a place and a radius in centimeters. -/
def level (buildings : List (String × Spot × Nat) := []) (high : Float := 2) : Blockout :=
  let ground := Blockout.Solid.box "ground" ⟨meters g.wide/2,meters g.deep/2,-0.5⟩ ⟨meters g.wide,meters g.deep,1⟩
  let rocks := g.rocks.zipIdx.map fun ((x,y,w,d),i) => Blockout.Solid.box s!"rock {i}" ⟨meters x+meters w/2,meters y+meters d/2,high/2⟩ ⟨meters w,meters d,high⟩
  let l := buildings.zipIdx.map fun ((n,p,r),i) => ({name := s!"{n} {i}", shape := .cylinder (meters r) high, at_ := ⟨meters p.1,meters p.2,high/2⟩} : Blockout.Solid)
  {solids := (ground :: rocks ++ l).toArray}

/-- Both halves are alike after a half turn, or after a reflection of left and right: the rocks and the lanes. Without this, one seat has another field.
After a half turn, two ways around a rock in the middle always have the same length, and walkers of both seats take the same one. So use a reflection for a field with such a rock. -/
def even : Bool :=
  let same (f : Int × Int × Nat × Nat → Int × Int × Nat × Nat) (p : Spot → Spot) := g.rocks.all (fun r => g.rocks.contains (f r)) && g.lanes.all fun l => g.lanes.contains (l.reverse.map p)
  same (fun (x,y,w,d) => (g.wide-(x+w),g.deep-(y+d),w,d)) g.turned || same (fun (x,y,w,d) => (g.wide-(x+w),y,w,d)) fun p => (g.wide-p.1,p.2)

/-- A circle with this radius has its middle at `p` and touches no rock and no border. -/
def free (p : Spot) (radius : Nat) : Bool :=
  (radius : Int) ≤ p.1 && (radius : Int) ≤ p.2 && p.1+radius ≤ g.wide && p.2+radius ≤ g.deep &&
  g.rocks.all fun (x,y,w,d) => !p.within (max x (min (x+w) p.1),max y (min (y+d) p.2)) (radius-1)

/-- The length of the way between two places in centimeters for a walker of this radius, or `none` without a way. The ways follow cells, so the number is up to a tenth longer than the shortest curve. -/
def walk (a b : Spot) (radius : Nat := 0) : Option Nat :=
  -- A rock grows by the radius, and so does the border.
  let grown : Ground := {g with rocks := (g.rocks.map fun (x,y,w,d) => (x-radius,y-radius,w+2*radius,d+2*radius)) ++
    if radius = 0 then [] else [(0,0,g.wide,radius),(0,(g.deep : Int)-radius,g.wide,radius),(0,0,radius,g.deep),((g.wide : Int)-radius,0,radius,g.deep)]}
  let w := ({kinds := #[]} : Rules).on grown
  if !w.open_ a || !w.open_ b then none else
  let n := (w.distances (w.cellOf b)).getD (w.cellOf a) FlatGround.Cells.nowhere
  if FlatGround.Cells.nowhere ≤ n then none else some (n*g.cell/5)

/-- The seconds that a kind walks from `a` to `b`. -/
def seconds (k : Kind) (a b : Spot) (ticks : Nat := 10) : Option Rat := (g.walk a b).map fun n => (n : Rat)/(max 1 (k.speed*ticks) : Nat)
end Ground
end Gamelib.Warfront
