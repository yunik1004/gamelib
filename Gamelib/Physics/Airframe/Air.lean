import Gamelib.Physics.Airframe.Basic
import Gamelib.Verification.Balance.Lab

/-! The air and the land of a flight: density with height, layers of wind, turbulence from a seed, clouds, ice, hills and airfields.

Limits: the weather of one flight does not change with time, apart from the gusts. The air over a slope rises or sinks with the wind and the steepness, and this effect fades with height. No wave
forms behind the ridge.
Clouds are one layer between two heights. A gust moves the whole aircraft, and a second one turns it around its long axis. -/

namespace Gamelib.Airframe
open Blockout (Vec Frame)

/-- The temperature in °C at a height. `warm` is the difference from a standard day. -/
def temperature (height : Float) (warm : Float := 0) : Float := 15 - 0.0065*height + warm
/-- The pressure in Pa in the standard air below 11 km. -/
def pressure (height : Float) : Float := 101325*(1-2.25577e-5*height).pow 5.25588
/-- The density in kg/m³. Warm air is thinner. -/
def density (height : Float) (warm : Float := 0) : Float := pressure height/(287.05*(temperature height warm+273.15))

/-- A strip on which aircraft start and land. `at_` is its middle, and `heading` is a compass course. -/
structure Field where
  name : String
  at_ : Vec
  heading : Float
  length : Float
  width : Float := 25
  /-- The drag of rolling wheels and the grip of braking wheels as parts of the weight. -/
  rolling : Float := 0.03
  grip : Float := 0.5
  /-- Lamps on the strip and a radio beam. They help in a low cloud. -/
  beam : Bool := false
  deriving Repr, BEq, Inhabited

/-- The hills and the airfields. `hills` gives the height of the ground at a place. Around each field the ground is flat up to `flat` meters from its middle and joins the hills at twice this
distance. -/
structure Land where
  hills : Float → Float → Float := fun _ _ => 0
  fields : Array Field := #[]
  flat : Float := 1500
  deriving Inhabited

/-- The ground with the flat places around the fields. -/
def Land.height (l : Land) (x y : Float) : Float :=
  l.fields.foldl (init := l.hills x y) fun h f =>
    let d := ((x-f.at_.x)*(x-f.at_.x)+(y-f.at_.y)*(y-f.at_.y)).sqrt
    if 2*l.flat ≤ d then h else if d ≤ l.flat then f.at_.z else
    let k := d/l.flat-1
    let k := k*k*(3-2*k)
    f.at_.z + k*(h-f.at_.z)

/-- The way along the strip from its middle and the distance to its right side. -/
def Field.place (f : Field) (p : Vec) : Float × Float :=
  let d := course f.heading
  let r := p-f.at_
  (r.x*d.x+r.y*d.y,r.x*d.y-r.y*d.x)
/-- The place lies on the strip. -/
def Field.holds (f : Field) (p : Vec) : Bool := let (s,t) := f.place p; s.abs ≤ f.length/2 && t.abs ≤ f.width/2

/-- The weather of one flight. -/
structure Weather where
  name : String := "calm"
  /-- Pairs of a height and the motion of the air, in rising order. Between two heights the wind changes evenly. -/
  winds : Array (Float × Vec) := #[]
  /-- The usual size of gusts in m/s, and the time in seconds in which they change. -/
  rough : Float := 0
  scale : Float := 3
  /-- The gusts near the ground grow with this part of the wind at the ground, up to 300 meters. -/
  low : Float := 0
  /-- The part of the wind over a slope that turns upward, and the height over the ground at which a third of it remains. -/
  slopes : Float := 0
  fade : Float := 600
  /-- The cloud lies between these heights. -/
  base : Float := 20000
  top : Float := 20000
  /-- The ice that grows on a wing in a cold cloud, in millimeters per minute. -/
  ice : Float := 0
  warm : Float := 0
  /-- How far the pressure is below the setting of the altimeter, in Pa. One hundred Pa make the altimeter show about 8 meters too much. -/
  slack : Float := 0
  deriving Repr, BEq, Inhabited

/-- The motion of air that comes from a compass course. -/
def blow (from_ speed : Float) : Vec := (course from_).scale (-speed)

/-- The steady wind at a height. -/
def Weather.wind (w : Weather) (h : Float) : Vec := Id.run do
  let some first := w.winds[0]? | return {}
  let mut last := first
  for x in w.winds do
    if h ≤ x.1 then
      if x.1 ≤ last.1 then return x.2
      let k := clamp 0 1 ((h-last.1)/(x.1-last.1))
      return last.2.scale (1-k) + x.2.scale k
    last := x
  return last.2

/-- The part of the wind across a strip and the part from the front, for a start or a landing along `heading`. A positive cross wind comes from the left. -/
def Weather.across (w : Weather) (heading height : Float) : Float × Float :=
  let v := w.wind height
  let d := course heading
  (v.x*d.y-v.y*d.x,-(v.x*d.x+v.y*d.y))

/-- The height lies in the cloud. -/
def Weather.foggy (w : Weather) (h : Float) : Bool := w.base ≤ h && h ≤ w.top
/-- Ice grows in a cloud between -15 and 0 °C. -/
def Weather.freezes (w : Weather) (h : Float) : Bool := let t := temperature h w.warm; w.foggy h && t < 0 && -15 < t && 0 < w.ice

/-- Faults of the weather. -/
def Weather.issues (w : Weather) : List String :=
  (if (w.winds.toList.zip (w.winds.toList.drop 1)).all fun (a,b) => a.1 < b.1 then [] else [s!"the heights of the wind of '{w.name}' do not rise"]) ++
  (if w.base ≤ w.top then [] else [s!"the cloud of '{w.name}' has no thickness"]) ++
  (if 0 < w.scale && 0 < w.fade && 0 ≤ w.rough && 0 ≤ w.ice then [] else [s!"a number of '{w.name}' has the wrong sign"])

/-- Four numbers from -1 to 1 with the mean zero, and the next state. -/
@[inline] def noise (s : UInt64) : Float × Float × Float × Float × UInt64 :=
  let s := s + 0x9E3779B97F4A7C15
  let z := Lab.scramble s
  let f (z : UInt64) : Float := (z &&& 0xFFFF).toFloat/32767.5 - 1
  (f z,f (z >>> 16),f (z >>> 32),f (z >>> 48),s)

end Gamelib.Airframe
