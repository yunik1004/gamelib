import Gamelib.World.Rules.VehiclesTools

/-! Gauges that can be wrong, and warnings.

* `gauges` writes what a thing shows to its pilot into the meters `gauge:NAME`. The autopilot `fly` reads `gauge:speed` if the thing has it, so a dead gauge can make it stall. The fact `fault:NAME`
  makes a gauge wrong: `dead` shows zero, `stuck` stays at its number, and `blocked` is a speed gauge with a closed probe. It shows too much after a climb and too little after a descent.
* `warnings` tells a danger once when it begins, by the event `warning` with its name, and by the mark `warn:NAME` while it lasts.

Limits: a heading is the angle from the first axis, positive to the left. The closed probe needs air that gets thinner with the height, as around a planet. -/

namespace Gamelib.World.Rules.Vehicles
open Blockout (Vec)

/-- What a gauge reads. `speed` is the speed by the pressure of the air, as if the air had the density at the sea, and `way` the true speed over the ground. `height` counts from `World` zero or from
the ground of the nearest planet. -/
inductive Reading where
  | speed | way | height | climb | heading | bank | pitch
  | meter (name : String)
  | stat (name : String)
  deriving Repr, BEq, Inhabited

/-- A gauge with the meter `gauge:NAME`. It follows within `lag` seconds and shows `scale` times the truth. It is blocked at `ices` millimeters of the meter `ice`, unless the thing has the stat
`heater`, and it gets stuck by chance with `fails` in an hour. -/
structure Gauge where
  name : String
  reads : Reading
  lag : Float := 0
  scale : Float := 1
  ices : Float := 0
  fails : Float := 0
  deriving Repr, BEq, Inhabited

/-- The pressure of air in pascals at 15 degrees. -/
private def pressing (density : Float) : Float := 82714*density

/-- The height over the ground of the nearest planet, or over zero. -/
def heightOf (w : World) (planets : Array Planet) (p : Vec) : Float := match strongest planets p with | some b => (p - b.at_).length - b.radius | none => if w.gravity == 0 then 0 else p.z

def Reading.now (r : Reading) (w : World) (i : Id) (t : Thing) (air : Medium) (planets : Array Planet) : Float :=
  let up := w.up t.at_
  match r with
  | .speed => (t.velocity - air.flow).length*(air.density/1.225).sqrt
  | .way => (level up t.velocity).length
  | .height => heightOf w planets t.at_
  | .climb => t.velocity.dot up
  | .heading => Gamelib.World.heading up t.frame.ex
  | .bank => Angle.degrees ((t.frame.ey.dot up).atan2 (t.frame.ez.dot up))
  | .pitch => rising t.frame.ex up
  | .meter n => t.level n
  | .stat n => w.stat i n

/-- The gauges of all things with the stat `stat`. The memory holds the whole pressure in each blocked probe. -/
def gauges (stat : String) (list : List Gauge) : Rule (List (Id × String × Float)) := .keep s!"gauges {stat}" (fun _ => []) fun w old => Id.run do
  let mut out := #[]
  let mut next := []
  let mut dice := w.dice s!"gauges {stat}"
  let air := media w
  let planets := planetsOf w
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.base stat ≤ 0 then continue
    let m := air t.at_
    for g in list do
      let name := "gauge:" ++ g.name
      let fault := t.fact? ("fault:" ++ g.name)
      let cold := 0 < g.ices && g.ices ≤ t.level "ice" && w.stat i "heater" ≤ 0
      if 0 < g.fails && fault.isNone then
        let (n,d) := dice.roll 1000000000
        dice := d
        if n.real < 1e9*g.fails*w.tick/3600 then out := out.push (.learn i ("fault:" ++ g.name) "stuck")
      let truth := g.scale*g.reads.now w i t m planets
      let was := t.meter? name
      let goal := if fault == some "dead" then 0 else if fault == some "stuck" then (was.map (·.value)).getD truth else truth
      let mut goal := goal
      if (cold || fault == some "blocked") && g.reads == .speed then
        let v := (t.velocity - m.flow).length
        let held := ((old.find? fun (k,n,_) => k == i && n == g.name).map (·.2.2)).getD (pressing m.density + 0.5*m.density*v*v)
        next := (i,g.name,held) :: next
        goal := g.scale*(2*max 0 (held - pressing m.density)/1.225).sqrt
      let value := match was with | some x => x.value + (goal - x.value)*(if g.lag ≤ 0 then 1 else min 1 (w.tick/g.lag)) | none => goal
      if was.all (·.value != value) then out := out.push (.meter i name (some ⟨value,1e18,-1e18⟩))
  return (out,next)

/-- When a warning sounds. `low` is a meter below a part of its most, `high` a stat with its marks or a meter above a number, `fast` a speed above a part of the stat `never`, `ground` land on the
way within some seconds, and `sink` a fall faster than some m/s below some meters over the ground. -/
inductive Alarm where
  | low (meter : String) (part : Float)
  | high (name : String) (more : Float)
  | fast (part : Float)
  | ground (seconds : Float)
  | sink (speed below : Float)
  deriving Repr, BEq, Inhabited

def Alarm.rings (a : Alarm) (w : World) (i : Id) (t : Thing) (air : Vec → Medium) : Bool :=
  let skip (k : Id) : Bool := k == i || root w.things k == i || (w.things.getD k default).mass > 0
  match a with
  | .low n x => (t.meter? n).any fun m => m.value < m.least + x*(m.most - m.least)
  | .high n x => x < (match t.meter? n with | some m => m.value | none => w.stat i n)
  | .fast x => let m := air t.at_; 0 < t.base "never" && x*t.base "never" < (t.velocity - m.flow).length*(m.density/1.225).sqrt
  | .ground s => let v := t.velocity.length; 1 < v && (w.ray t.at_ (t.velocity.scale (1/v)) (s*v) skip).isSome
  | .sink v h => let up := w.up t.at_; t.velocity.dot up < -v && (w.ray t.at_ (-up) h skip).isSome

/-- The warnings of all things with the stat `warns`. The memory holds the ones that sound now. -/
def warnings (list : List (String × Alarm)) : Rule (List (Id × String)) := .keep "warnings" (fun _ => []) fun w old => Id.run do
  let mut out := #[]
  let mut next := []
  let air := media w
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.base "warns" ≤ 0 then continue
    for (n,a) in list do
      if a.rings w i t air then
        next := (i,n) :: next
        out := out.push (.mark {who := i,stat := "warn:" ++ n,plus := 1})
        if !(old.contains (i,n)) then out := out.push (.event {kind := "warning",who := some i,at_ := t.at_,what := n})
  return (out,next)

end Gamelib.World.Rules.Vehicles
