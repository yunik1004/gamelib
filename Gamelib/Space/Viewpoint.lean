import Gamelib.Core.Decimal
import Gamelib.Interaction.Menu.Style
import Gamelib.Space.Region
import Gamelib.World.Meet

/-! A camera in a 3D space: what is in the picture, how large it is, what a wall hides, and how a camera follows a target. Use it for a chase camera, for a fixed camera in a room and for the shots
of a scene with speakers.

Lengths are meters and angles are degrees. The picture goes from -1 at the left to 1 at the right and from -1 at the bottom to 1 at the top. `tall` is the vertical angle of the picture, and `aspect`
is its width divided by its height. `up` is the direction that points up in the picture.
It is the third axis if you do not set it. Tilt it for a roll, or take the way off the ground on a planet.

Limits: the camera has no lens errors. A camera that looks along `up` takes the second axis as its up direction. A thing in the picture is a point or a height at a point, so a wall can hide the rest
of it. The checks look at the moments that you give and not between them. -/

namespace Gamelib
open Blockout (Vec)

structure Viewpoint where
  at_ : Vec
  aim : Vec
  tall : Float := 50
  aspect : Float := 16/9
  up : Vec := ⟨0,0,1⟩
  deriving Repr, BEq, Inhabited

/-- A lens with its focal length, the width of its opening and the distance of the sharp things, all in meters. -/
structure Lens where
  focal : Float
  aperture : Float := 0
  focus : Float := 10
  deriving Repr, BEq, Inhabited

namespace Viewpoint

open Angle (degrees)

/-- The vertical angle of a lens with a picture of the height `sensor` in meters. Use it for `tall`. -/
def _root_.Gamelib.Lens.tall (l : Lens) (sensor : Float := 0.024) : Float := 2*degrees (sensor/(2*l.focal)).atan
/-- The width of the spot that a point at the distance `far` makes, as a part of the height of the picture. Zero is sharp. A spot of more than about a thousandth looks soft. The sharp distance must be
greater than the focal length. -/
def _root_.Gamelib.Lens.blur (l : Lens) (far : Float) (sensor : Float := 0.024) : Float :=
  l.aperture*l.focal*(far-l.focus).abs/(max 1e-6 far*max 1e-6 (l.focus-l.focal))/sensor
/-- The width of the picture as an angle. -/
def wide (v : Viewpoint) : Float := 2*degrees (v.aspect*(Angle.radians v.tall/2).tan).atan

variable (v : Viewpoint)

/-- The directions to the right, up and forward. All have the length one. -/
def axes : Vec × Vec × Vec :=
  let f := (v.aim-v.at_).unit
  let r := f.cross v.up
  let r := if 1e-6 ≤ r.length then r else f.cross ⟨0,1,0⟩
  let r := (if 1e-6 ≤ r.length then r else f.cross ⟨0,0,1⟩).unit
  (r,r.cross f,f)

/-- A point as meters to the right, up and forward from the camera. These are the coordinates of `RenderLens.project?`. -/
def local_ (p : Vec) : Vec := let (r,u,f) := v.axes; let d := p-v.at_; ⟨d.dot r,d.dot u,d.dot f⟩

/-- The place in the picture. A point that is less than one centimeter in front of the camera has no place. A place beyond -1 or 1 lies outside of the picture. -/
def place? (p : Vec) : Option (Float × Float) :=
  let q := v.local_ p
  let t := (Angle.radians v.tall/2).tan
  if q.z < 0.01 then none else some (q.x/(q.z*t*v.aspect),q.y/(q.z*t))

/-- The point is in the picture. `edge` is the used part of the picture: 0.9 keeps the outer tenth free. -/
def holds (p : Vec) (edge : Float := 1) : Bool := match v.place? p with | some (x,y) => x.abs ≤ edge && y.abs ≤ edge | none => false

/-- The same as a camera of `Gamelib.Space.Region`. -/
def camera : Camera Vec (Option (Float × Float)) := ⟨⟨v.place?⟩,fun p => v.holds p = true⟩

/-- The part of the height of the picture that `height` meters at a point fill. A thing behind the camera fills nothing. -/
def fills (p : Vec) (height : Float) : Float := let q := v.local_ p; if q.z < 0.01 then 0 else height/(2*q.z*(Angle.radians v.tall/2).tan)

/-- The visual angle in minutes of arc of a thing for a person in front of a screen. `part` is the part of the screen height that the picture uses, for example 1/2 for two players above each other.
Compare it with `Menu.Device.arc`. -/
def arcOf (d : Menu.Device) (p : Vec) (height : Float) (part : Float := 1) : Float :=
  -- The part of the height in millionths, so the exact function of the menu can read it.
  let units : Rat := (((v.fills p height*part*1e6).round.toUInt64.toNat : Nat) : Rat)/1000000*d.units
  d.arcOf units

/-- Things without mass that are solid, such as walls and land, hide what is behind them. Bodies that forces move hide nothing. -/
def clear (w : World) (a b : Vec) : Bool :=
  let d := b - a
  let n := d.length
  n < 1e-6 || (w.ray a (d.scale (1/n)) n fun i => (w.thing? i).any (0 < ·.mass)).isNone

/-- No wall stands between the camera and the point, and the point is in the picture. -/
def sees (w : World) (p : Vec) (edge : Float := 1) : Bool := v.holds p edge && clear w v.at_ p

/-- Something that the picture must show: a point and the height of the thing there. It must fill at least `least` of the height of the picture. -/
structure Subject where
  name : String
  at_ : Vec
  height : Float
  least : Float := 0
  deriving Repr, Inhabited

inductive Issue where
  | outside (name : String)
  | hidden (name : String)
  /-- The part of the height of the picture that the thing fills. -/
  | small (name : String) (fills : Float)
  /-- The camera stands in a solid or nearer than ten centimeters to it. -/
  | inWall
  deriving Repr, BEq

/-- What is wrong with a picture. -/
def issues (w : World) (l : List Subject) (edge : Float := 0.9) : List Issue :=
  (if (w.near v.at_ 0.1 fun _ t => t.solid && t.mass ≤ 0).isEmpty then [] else [.inWall]) ++
  l.filterMap fun s =>
    if !v.holds s.at_ edge then some (.outside s.name) else if !clear w v.at_ s.at_ then some (.hidden s.name)
    else let f := v.fills s.at_ s.height; if f < s.least then some (.small s.name f) else none

/-! ## Cuts between two pictures -/

/-- The side of the line of action from `a` to `b` on which the camera stands, in meters on the ground. The left side of the line is positive. -/
def side (a b : Vec) : Float := let d := (b-a).flat.unit; let c := (v.at_-a).flat; d.x*c.y-d.y*c.x
/-- A cut from `v` to `w` jumps over the line between two speakers, so they change their places in the picture. A camera nearer than `free` meters to the line belongs to no side. -/
def crosses (w : Viewpoint) (a b : Vec) (free : Float := 0.1) : Bool := let (x,y) := (v.side a b,w.side a b); free < min x.abs y.abs && x*y < 0
/-- The angle between the directions of two cameras to the same point. -/
def apart (w : Viewpoint) (p : Vec) : Float := degrees (max (-1) (min 1 ((v.at_-p).unit.dot (w.at_-p).unit))).acos
/-- A cut that shows the same thing from nearly the same place at nearly the same size. It looks like an error in the film. A common rule asks for 30 degrees or a clear change of the size. -/
def jumps (w : Viewpoint) (p : Vec) (angle : Float := 30) (size : Float := 1.5) : Bool :=
  let (x,y) := (v.fills p 1,w.fills p 1)
  v.apart w p < angle && max x y < size*min x y

/-- The cameras of a scene that do not stand clearly on one side of the line from `a` to `b`: the ones nearer than `free` meters to the line, and the ones on the other side than the first clear one.
The answer holds the positions in the list. An empty answer means that all stand on one side. -/
def strays (l : List Viewpoint) (a b : Vec) (free : Float := 0.1) : List Nat :=
  let sides := l.map (·.side a b)
  let first := (sides.find? (free < ·.abs)).getD 0
  sides.zipIdx.filterMap fun (x,i) => if x.abs ≤ free || x*first < 0 then some i else none

/-- The direction in which somebody at `p` looks in the picture, if the eyes look at `goal`: positive to the right and negative to the left, as a part of half the width. Keep the sign over a cut.
The answer is `none` if one of the two points is behind the camera. -/
def looks? (p goal : Vec) : Option Float := do return (← v.place? goal).1-(← v.place? p).1

/-- Two round heads with the radius `r` overlap in the picture. A head behind the camera overlaps nothing. -/
def overlaps (p q : Vec) (r : Float) : Bool := match v.place? p,v.place? q with
  | some (x,y),some (a,b) =>
    -- `fills` measures a part of the height, and the picture is two high.
    let far := ((x-a)*v.aspect*((x-a)*v.aspect)+(y-b)*(y-b)).sqrt
    far < v.fills p (2*r)+v.fills q (2*r)
  | _,_ => false

/-! ## Moving cameras -/

/-- Move the camera toward the point `to_` until no solid stands between them, and keep `free` meters from the solid. The camera still looks at its aim. The answer is at most `steps` steps wide of
the best place.
Without `to_`, the camera moves toward its aim. A `Chase` looks at a point before the target, so give it the head of the target. Otherwise the camera can move past the target. -/
def pulled (w : World) (free : Float := 0.2) (steps : Nat := 40) (to_ : Vec := v.aim) : Viewpoint :=
  let d := v.at_-to_
  let far := d.length
  let place (k : Nat) := to_+d.scale (k.real/(max 1 steps).real)
  if clear w to_ (v.at_+d.unit.scale free) then v else
  let k := ((List.range steps).takeWhile fun k => clear w to_ (place k+d.unit.scale free)).getLast?.getD 0
  {v with at_ := if far < 1e-6 then v.at_ else place k}

/-- A camera behind a target: `back` meters behind it, `up` meters above it, with the aim `ahead` meters before it and `rise` meters above it. `lag` is the time in seconds in which the camera makes
up about two thirds of a change of the direction. -/
structure Chase where
  back : Float := 5.5
  up : Float := 2.7
  ahead : Float := 8
  rise : Float := 1
  tall : Float := 55
  aspect : Float := 16/9
  lag : Float := 0
  deriving Repr, BEq, Inhabited

/-- A camera for a target at `p` with the direction `heading` in degrees. -/
def Chase.at_ (c : Chase) (p : Vec) (heading : Float) : Viewpoint :=
  let f := Vec.heading heading
  {at_ := p-f.scale c.back+⟨0,0,c.up⟩, aim := p+f.scale c.ahead+⟨0,0,c.rise⟩, tall := c.tall, aspect := c.aspect}

/-- The camera for each moment of a movement: the seconds, the place and the direction of the target in degrees. The times must rise. -/
def Chase.along (c : Chase) (path : List (Float × Vec × Float)) : List (Float × Viewpoint) :=
  let wrap (x : Float) := x-360*((x+180)/360).floor
  let (out,_) := path.foldl (init := (([] : List (Float × Viewpoint)),(none : Option (Float × Float)))) fun (out,old) (t,p,h) =>
    let turn := match old with
      | none => h
      | some (u,k) => if c.lag ≤ 0 then h else k+wrap (h-k)*(1-(-(t-u)/c.lag).exp)
    ((t,c.at_ p turn) :: out,some (t,turn))
  out.reverse

/-- The seconds from the first moment since which each picture shows the point, to the last moment. The answer is zero if the last picture does not show it. -/
def warning (w : World) (views : List (Float × Viewpoint)) (p : Vec) (edge : Float := 1) : Float :=
  match views.reverse with
  | [] => 0
  | (stop,v) :: rest => ((((stop,v) :: rest).takeWhile fun (_,v) => v.sees w p edge).getLast?.map fun (t,_) => stop-t).getD 0

/-- The moments at which the picture does not show somebody who walks: `walk` gives the place at each time. Use the same camera at each moment for a camera that stands. Each wall and the edge of the
picture count. -/
def absent (w : World) (views : List (Float × Viewpoint)) (walk : Float → Vec) (edge : Float := 0.9) : List Float :=
  views.filterMap fun (t,v) => if v.sees w (walk t) edge then none else some t

/-- The turn of the camera in degrees per second between two moments of the list: the greatest one. Compare it with a limit for people who get sick from motion. Cuts count too, so give each shot
alone. -/
def swing (views : List (Float × Viewpoint)) : Float :=
  ((views.zip views.tail).map fun ((t,v),(u,w)) =>
    let (a,b) := ((v.aim-v.at_).unit,(w.aim-w.at_).unit)
    degrees (max (-1) (min 1 (a.dot b))).acos/max 1e-6 (u-t)).foldl max 0

/-- Meters of the ground in front of a target that the target itself hides, if it is `height` meters tall and its front stands `front` meters before its middle. The camera looks from behind and
above. A camera below the top of the target hides everything. -/
def Chase.blind (c : Chase) (height front : Float) : Option Float :=
  if c.up ≤ height then none else some (max front (c.up*(c.back+front)/(c.up-height)-c.back)-front)

end Gamelib.Viewpoint
