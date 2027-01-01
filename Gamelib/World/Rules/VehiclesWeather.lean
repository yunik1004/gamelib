import Gamelib.World.Rules.VehiclesTools

/-! Weather that moves the air, makes waves, rains and freezes wings, and the tide.

`weather` changes the areas of the kinds `air` and `water`. The fact `sky` of any thing names the present weather, for example of the thing that a calendar keeps. Without this fact the first entry
of the list counts, so a game without a calendar needs nothing more.

Limits: an area has one wind. Use several areas of air, one above the other, for a wind that changes with the height. A gust meets a whole area at once. Waves change their height within about a
minute. -/

namespace Gamelib.World.Rules.Vehicles
open Blockout (Vec)

/-- One kind of weather. `wind` is the velocity of the air in m/s. `gusts` is the size of the gusts as a part of the wind, and `beat` the seconds of the slowest one. `waves` is the height of the
waves on water, and `rain` tells that it rains. -/
structure Sky where
  name : String
  wind : Vec := {}
  gusts : Float := 0
  beat : Float := 20
  waves : Float := 0
  long : Float := 40
  rain : Bool := false
  deriving Repr, BEq, Inhabited

/-- The wind with its gusts at a time. -/
def Sky.blow (s : Sky) (time : Float) (seed : Nat := 0) : Vec :=
  if s.gusts == 0 then s.wind else
  let p := (seed % 1000).real
  let k := 6.283185307179586/s.beat
  let g := s.gusts*(0.5*(k*time + p).sin + 0.3*(2.7*k*time + 2.3*p).sin + 0.2*(6.1*k*time + 4.1*p).sin)
  let b := s.gusts*(0.3*(1.7*k*time + 3.1*p).sin + 0.2*(4.3*k*time + 1.3*p).sin)
  let n := s.wind.length
  s.wind.scale (1 + g) + ⟨-s.wind.y*b,s.wind.x*b,0.3*n*b⟩

/-- Wind, waves and rain. `still` lists the names of areas that stay as they are, for example a cabin. `rains` is the place and the size of the area of the kind `rain`. -/
def weather (skies : List Sky) (still : List String := []) (rains : Option (Vec × Vec) := none) : Rule Unit := .of "weather" fun w => Id.run do
  let name := w.things.findSome? fun t => if t.gone then none else t.fact? "sky"
  let some s := (skies.find? fun s => name == some s.name).or skies.head? | return #[]
  let wind := s.blow w.time w.seed
  let mut out := #[]
  for a in w.areas do
    if still.contains a.name then continue
    if a.kind == "air" && a.flow != wind then out := out.push (.area {a with flow := wind})
    if a.kind == "water" then
      let old := match a.waves with | v :: _ => v.height | [] => 0
      if 0.001 < (old - s.waves).abs then
        let height := old + bound (-0.05*w.tick) (0.05*w.tick) (s.waves - old)
        let first : Wave := match a.waves with
          | v :: _ => v
          | [] => {height,length := s.long,toward := if s.wind.length < 0.01 then 0 else Angle.degrees (s.wind.y.atan2 s.wind.x)}
        out := out.push (.area {a with waves := {first with height} :: a.waves.drop 1})
  if let some (at_,size) := rains then
    let on := w.areas.any (·.name == "rain")
    if s.rain && !on then out := out.push (.area {name := "rain",kind := "rain",at_,size})
    if !s.rain && on then out := out.push (.dry "rain")
  return out

/-- The tide moves the surface of an area up and down around its first place. Times are seconds. -/
def tide (area : String) (height period : Float) : Rule (Option Float) :=
    .keep s!"tide {area}" (fun w => (w.areas.find? (·.name == area)).map (·.at_.z)) fun w z => match z,w.areas.find? (·.name == area) with
  | some z,some a => (#[.area {a with at_ := {a.at_ with z := z + height/2*(6.283185307179586*w.time/period).sin}}],some z)
  | _,_ => (#[],z)

/-- Ice grows on each thing with the meter `ice` in an area of the kind `icing`, by `grows` millimeters in a minute, and melts outside of it. The stat `boots` is the ice in millimeters that the heat
of the wings removes in a second. -/
def icing (grows : Float := 1) (melts : Float := 3) : Rule Unit := .each "icing" (fun t => (t.meter? "ice").isSome) fun w i t =>
  let cold := !(w.areasAt "icing" t.at_).isEmpty
  let way := ((if cold then grows else -melts)/60 - w.stat i "boots")*w.tick
  if way < 0 && t.level "ice" ≤ 0 then #[] else #[.fill i "ice" way]

/-- Each body in an area of the kind `pad` gets the flow of this area as an acceleration in m/s², for example on a strip that makes vehicles faster. -/
def pads : Rule Unit := .of "pads" fun w => w.areas.flatMap fun a => if a.kind != "pad" then #[] else
  w.things.zipIdx.filterMap fun (t,i) => if t.gone || t.mass ≤ 0 || t.on.isSome || !a.holds w.gravity w.time t.at_ then none else some (.push i (a.flow.scale t.mass))

/-- In an area of the kind `pit`, each thing that is slower than `slow` m/s gets its meters filled. `rates` lists the meters with the units for each second. -/
def pits (rates : List (String × Float)) (slow : Float := 1) : Rule Unit := .of "pits" fun w => w.areas.flatMap fun a => if a.kind != "pit" then #[] else
  w.things.zipIdx.flatMap fun (t,i) => if t.gone || t.parts.isEmpty || slow < t.velocity.length || !a.holds w.gravity w.time t.at_ then #[] else
    rates.toArray.filterMap fun (n,r) => if (t.meter? n).isSome then some (.fill i n (r*w.tick)) else none

/-- New tires. The order `fit` with the name of a tire works for a vehicle that stands in an area of the kind `pit`, or for its rider. After `time` seconds the vehicle has the fact `tire` with this
name, all meters `tread` are full, the meters `tire` have `warm` degrees, and the event `fitted` tells it. -/
def fits (time : Float := 5) (warm : Float := 70) : Rule (List (Id × String × Float)) := .keep "fits" (fun _ => []) fun w old => Id.run do
  let mut out := #[]
  let mut jobs := old
  for o in w.orders do
    if o.verb != "fit" then continue
    let some t := w.thing? o.who | continue
    let i := match t.on with | some (v,_) => v | none => o.who
    if jobs.all fun (k,n,_) => k != i || n != o.what then jobs := (i,o.what,time) :: jobs.filter (·.1 != i)
  let mut next := []
  for (i,n,left) in jobs do
    let some t := w.thing? i | continue
    if 1 < t.velocity.length || (w.areasAt "pit" t.at_).isEmpty then continue
    if w.tick < left then
      next := (i,n,left - w.tick) :: next
      continue
    out := out ++ #[.learn i "tire" n,.event {kind := "fitted",who := some i,at_ := t.at_,what := n}]
    for (k,m) in t.meters do
      if k.startsWith "tread" then out := out.push (.meter i k (some {m with value := m.most}))
      if k == "tire" || k.startsWith "tire:" then out := out.push (.meter i k (some {m with value := warm}))
  return (out,next)

end Gamelib.World.Rules.Vehicles
