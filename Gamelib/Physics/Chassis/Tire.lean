import Gamelib.Core.Decimal

/-! The tire of a car: a slip curve with a shared limit for all directions, load, temperature, wear and water.

Lengths are meters, forces are newtons, times are seconds, temperatures are degrees Celsius and angles in the data are degrees. All numbers are `Float`.

A tire gives force only while it slips. `Compound.curve` gives the part of the grip for a slip, where one is the slip with the most grip. Slip ahead and slip to the side share one limit:
`Compound.force` puts both
on one ellipse, so a tire that brakes with all its grip cannot turn.

Limits: the curve is a formula with a few numbers and no fit to a measured tire. A tire has one temperature and no pressure, camber or self-aligning force. Force follows slip at once. Water has
one depth from zero to one. -/

namespace Gamelib.Chassis

/-- A kind of tire. `grip` is the friction at the load `load`, and it falls by the part `sense` when the load doubles. `slip` is the best slip ratio and `angle` the best slip angle. `slide` is
the part of the grip that is left when the tire slides
completely. `along` is the friction ahead divided by the friction to the side.

The grip is best at `best` degrees and falls to one half when the temperature is `range` degrees away. `heat` is the rise in degrees for each kilojoule of sliding, `flex` the rise for each
kilometer at the load `load`, and `cool` the part of the difference to the air that is lost in each second
at 100 km/h.

`life` is the sliding in megajoules after which the tire is worn out. A worn tire has lost the part `worn` of its grip, and after the part `cliff` of its life it also loses up to the part `drop`.
On a road that is fully wet, the part `soak` of the grip is left. -/
structure Compound where
  name : String
  grip : Float := 1.2
  load : Float := 3500
  sense : Float := 0.12
  slip : Float := 0.1
  angle : Float := 8
  slide : Float := 0.78
  along : Float := 1.05
  best : Float := 80
  range : Float := 100
  heat : Float := 0.13
  flex : Float := 1.5
  cool : Float := 0.008
  life : Float := 20
  worn : Float := 0.08
  cliff : Float := 0.75
  drop : Float := 0.2
  soak : Float := 0.5
  deriving Repr, BEq, Inhabited

namespace Compound
variable (c : Compound)

/-- The part of the grip for a slip `x`, where one is the best slip. The curve rises to one without a corner and then falls toward `slide`. -/
@[inline] def curve (x : Float) : Float :=
  if x < 1 then let y := 1-x; 1-y*y*y else c.slide+(1-c.slide)*2*x/(1+x*x)

/-- The part of the grip that the temperature leaves. -/
@[inline] def warmth (temp : Float) : Float := let x := (temp-c.best)/c.range; 1/(1+x*x)
/-- The part of the grip that the wear leaves. One is a worn tire, and a tire can wear more than that. -/
@[inline] def tread (wear : Float) : Float :=
  let over := if wear < c.cliff then 0 else min 1 ((wear-c.cliff)/max 0.01 (1-c.cliff))
  1-c.worn*min 1.5 wear-c.drop*over
/-- The part of the grip that water leaves. -/
@[inline] def wade (water : Float) : Float := 1-(1-c.soak)*water
/-- The part of the grip that a load leaves. -/
@[inline] def laden (load : Float) : Float := max 0.3 (1-c.sense*(load/c.load-1))
/-- The friction to the side for a state of the tire. -/
@[inline] def friction (load temp wear water : Float) : Float := c.grip*c.laden load*c.warmth temp*c.tread wear*c.wade water

/-- The best slip angle as a tangent. -/
@[inline] def peak : Float := (c.angle*0.017453292519943295).tan

/-- The force ahead and to the side for a slip ratio and the tangent of a slip angle. `most` is the friction times the load. A positive slip ratio pushes the car ahead, and a positive angle
pushes it to the left. -/
def force (most ratio angle : Float) : Float × Float :=
  let (x,y) := (ratio/c.slip,angle/c.peak)
  let r := (x*x+y*y).sqrt
  if r < 1e-9 then (0,0) else let f := most*c.curve r/r; (f*x*c.along,f*y)

/-- The force to the side for each radian of a small slip angle. -/
def stiffness (load temp wear water : Float) : Float := 3*c.friction load temp wear water*load/c.peak

/-- Faults in the numbers. -/
def issues : List String :=
  let pos (n : String) (x : Float) := if 0 < x && x.isFinite then [] else [s!"{c.name}: {n} must be positive"]
  let part (n : String) (x : Float) := if 0 ≤ x && x ≤ 1 then [] else [s!"{c.name}: {n} must lie between 0 and 1"]
  pos "grip" c.grip ++ pos "load" c.load ++ pos "slip" c.slip ++ pos "angle" c.angle ++ pos "along" c.along ++ pos "range" c.range ++ pos "heat" c.heat ++ pos "cool" c.cool ++ pos "life" c.life ++
    part "sense" c.sense ++ part "slide" c.slide ++ part "worn" c.worn ++ part "cliff" c.cliff ++ part "drop" c.drop ++ part "soak" c.soak
end Compound
end Gamelib.Chassis
