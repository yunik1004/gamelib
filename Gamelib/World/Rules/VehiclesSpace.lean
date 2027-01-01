import Gamelib.World.Rules.VehiclesTools

/-! Planets that pull, orbits, the heat of a fall through the air, and the numbers of space travel.

* `planets` is for planets, moons and suns that move. It pulls each free body toward each thing with the stat `mu`, in m³/s². Divide it by the square of the radius to get the gravity at the ground.
  Such a thing can move by a `Drive` or by the pull of the others. For a planet that stays at its place use `World.wells`, which needs no rule and lets people walk all around it. Set `World.gravity`
  to zero.
* `reentry` heats a body that flies fast through air. The meter `heat` grows in joules for each square meter and cools by the stat `cools`. The stat `nose` is the radius of the front in meters.
  Above the stat `flux` in W/m² the body burns.

The steps of the world keep the energy of an orbit in a band, so an orbit does not fall. `Orbit` gives the shape of an orbit and the place after any time by a formula.

Limits: legs and upright bodies read the direction up from the wells, and not from things with `mu`. A burn of a trip by the formulas is one push. -/

namespace Gamelib.World.Rules.Vehicles
open Blockout (Vec)

/-- All things with the stat `mu` pull each other and all free bodies. -/
def planets : Rule Unit := .of "planets" fun w => Id.run do
  let big := w.things.zipIdx.filterMap fun (t,i) => if t.gone then none else let mu := t.base "mu"; if 0 < mu then some (i,t.at_,mu) else none
  if big.isEmpty then return #[]
  let mut out := #[]
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.mass ≤ 0 || t.on.isSome then continue
    let mut a : Vec := {}
    for (j,p,mu) in big do
      if j == i then continue
      let d := p - t.at_
      let r := max 1 d.length
      a := a + d.scale (mu/(r*r*r))
    out := out.push (.push i (a.scale t.mass))
  return out

/-- The heat flow at a round nose in W/m² by the formula of Sutton and Graves for air. -/
def heating (density speed nose : Float) : Float := 1.7415e-4*(density/nose).sqrt*speed*speed*speed

/-- Heat of a fast body in air. A hit of the kind `heat` takes `harm` for each second and each part of the heat flow above the stat `flux`. -/
def reentry (harm : Float := 20) : Rule Unit := .of "reentry" fun w => Id.run do
  let air := media w
  let mut out := #[]
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || (t.meter? "heat").isNone && t.base "flux" ≤ 0 then continue
    let m := air t.at_
    let q := if m.density ≤ 0 || 50 < m.density then 0 else heating m.density (t.velocity - m.flow).length (w.stat i "nose" 1)
    out := out.push (.fill i "heat" ((q - w.stat i "cools")*w.tick))
    let flux := w.stat i "flux"
    if 0 < flux && flux < q then out := out.push (.hit {target := i,amount := harm*(q/flux - 1)*w.tick,kind := "heat",at_ := t.at_})
  return out

/-! ## Orbits -/

/-- The speed on a circle. -/
def circular (mu radius : Float) : Float := (mu/radius).sqrt
/-- The least speed that leaves a planet for ever. -/
def escape (mu radius : Float) : Float := (2*mu/radius).sqrt
/-- The speed at a radius on an orbit with the half axis `semi`. -/
def orbitSpeed (mu radius semi : Float) : Float := (max 0 (mu*(2/radius - 1/semi))).sqrt
/-- The seconds of one turn. -/
def orbitPeriod (mu semi : Float) : Float := 6.283185307179586*(semi*semi*semi/mu).sqrt

/-- The shape of an orbit: the least and the greatest distance, the seconds of a turn and the axis. An open orbit has an endless `high` and `period`. `ecc` is zero for a circle. -/
structure Orbit where
  low : Float
  high : Float
  period : Float
  ecc : Float
  axis : Vec
  deriving Repr, Inhabited

/-- The orbit of a body at the place `p` with the velocity `v`, both against the middle of the planet. -/
def orbit (mu : Float) (p v : Vec) : Orbit :=
  let r := p.length
  let curve := 2/r - v.dot v/mu
  let axis := p.cross v
  let ecc := ((v.cross axis).scale (1/mu) - p.scale (1/r)).length
  let low := axis.dot axis/mu/(1 + ecc)
  let closed := 1e-12 < curve*r
  {low,ecc,axis,high := if closed then 2/curve - low else 1.0/0.0,period := if closed then orbitPeriod mu (1/curve) else 1.0/0.0}

/-- The functions of Stumpff for the equation of Kepler. -/
private def stumpff (z : Float) : Float × Float :=
  if z.abs < 1e-3 then (1/2 - z/24 + z*z/720,1/6 - z/120 + z*z/5040)
  else if 0 < z then let s := z.sqrt; ((1 - s.cos)/z,(s - s.sin)/(s*z))
  else let s := (-z).sqrt; ((s.cosh - 1)/(-z),(s.sinh - s)/(s*(-z)))

/-- The place and the velocity after `time` seconds of free flight around one planet, in one jump. -/
def coast (mu : Float) (p v : Vec) (time : Float) : Vec × Vec := Id.run do
  if time == 0 || mu ≤ 0 then return (p + v.scale time,v)
  let r := p.length
  let curve := 2/r - v.dot v/mu
  let root := mu.sqrt
  let closed := 1e-12 < curve*r
  let time := if closed then let t := orbitPeriod mu (1/curve); time - t*(time/t).round else time
  let radial := p.dot v/root
  let look (x : Float) : Float × Float :=
    let z := curve*x*x
    let (c,s) := stumpff z
    (radial*x*x*c + (1 - curve*r)*x*x*x*s + r*x,x*x*c + radial*x*(1 - z*s) + r*(1 - z*c))
  let goal := root*time
  let mut low := 0
  let mut high := if closed then 3.1731/curve.sqrt else max 1e-6 (goal.abs/r)
  if 100 < -curve*high*high then high := 10/(-curve).sqrt
  if goal < 0 then high := -high
  for _ in [0:200] do
    if goal.abs ≤ (look high).1.abs then break
    low := high
    high := high*2
  let mut x := bound (min low high) (max low high) (goal/r)
  for _ in [0:80] do
    let (f,d) := look x
    if (f < goal) == (low < high) then low := x else high := x
    let next := x - (f - goal)/d
    let next := if min low high ≤ next && next ≤ max low high then next else (low + high)/2
    if (next - x).abs ≤ 1e-15*x.abs then break
    x := next
  let (_,far) := look x
  let z := curve*x*x
  let (c,s) := stumpff z
  let (f,g) := (1 - x*x/r*c,time - x*x*x/root*s)
  let (f',g') := (root/(far*r)*x*(z*s - 1),1 - x*x/far*c)
  return (p.scale f + v.scale g,p.scale f' + v.scale g')

/-- The cheapest way with two burns between two circles in one plane: both changes of the speed and the seconds between them. -/
def transfer (mu a b : Float) : Float × Float × Float :=
  let semi := (a + b)/2
  ((orbitSpeed mu a semi - circular mu a).abs,(circular mu b - orbitSpeed mu b semi).abs,orbitPeriod mu semi/2)
/-- The change of the speed for a turn of the plane by some degrees. -/
def tilting (speed degrees : Float) : Float := 2*speed*(Angle.radians degrees/2).sin.abs
/-- The burn from a circle to a flight that still has the speed `far` far away. -/
def leaving (mu radius far : Float) : Float := (far*far + 2*mu/radius).sqrt - circular mu radius
/-- The seconds until two bodies with these periods stand in the same way again. -/
def again (a b : Float) : Float := 1/(1/a - 1/b).abs
/-- The velocity after a free pass of a planet. `arrive` is the velocity against the planet before it, `low` the least distance, and the body turns around `axis`, which stands across `arrive`. -/
def swing (mu low : Float) (arrive axis : Vec) : Vec :=
  Blockout.Frame.spin axis.unit (Angle.degrees (2*(1/(1 + low*arrive.dot arrive/mu)).asin)) arrive

/-- The velocities at both ends of a free flight from `a` to `b` in `time` seconds with less than one turn around `axis`. Two places opposite of each other have no answer. -/
def lambert (mu : Float) (a b : Vec) (time : Float) (axis : Vec := ⟨0,0,1⟩) : Option (Vec × Vec) := Id.run do
  let (r,q) := (a.length,b.length)
  let turn := (bound (-1) 1 (a.dot b/(r*q))).acos
  let turn := if (a.cross b).dot axis < 0 then 6.283185307179586 - turn else turn
  if turn.sin.abs < 1e-5 || time ≤ 0 then return none
  let k := turn.sin*(r*q/(1 - turn.cos)).sqrt
  let goal := mu.sqrt*time
  let y (z : Float) : Float := let (c,s) := stumpff z; r + q + k*(z*s - 1)/c.sqrt
  let look (z : Float) : Float := let (c,s) := stumpff z; let y := y z; if y < 0 then -1 else let x := (y/c).sqrt; x*x*x*s + k*y.sqrt
  let mut high := 39.4745
  if look high < goal then return none
  let mut low := -12.566
  for _ in [0:12] do
    if look low < goal then break
    low := low*2
  for _ in [0:60] do
    let z := (low + high)/2
    if look z < goal then low := z else high := z
  let y := y high
  let (f,g) := (1 - y/r,k*(y/mu).sqrt)
  return some ((b - a.scale f).scale (1/g),(b.scale (1 - y/q) - a).scale (1/g))

/-- As `lambert`, but with exactly `turns` full turns on the way: a high and a low flight, or none if the time is too short. -/
def lamberts (mu : Float) (a b : Vec) (time : Float) (turns : Nat) (axis : Vec := ⟨0,0,1⟩) : List (Vec × Vec) := Id.run do
  if turns == 0 then return (lambert mu a b time axis).toList
  let (r,q) := (a.length,b.length)
  let turn := (bound (-1) 1 (a.dot b/(r*q))).acos
  let turn := if (a.cross b).dot axis < 0 then 6.283185307179586 - turn else turn
  if turn.sin.abs < 1e-5 || time ≤ 0 then return []
  let k := turn.sin*(r*q/(1 - turn.cos)).sqrt
  let goal := mu.sqrt*time
  let y (z : Float) : Float := let (c,s) := stumpff z; r + q + k*(z*s - 1)/c.sqrt
  let look (z : Float) : Float := let (c,s) := stumpff z; let y := y z; if y < 0 then 1e300 else let x := (y/c).sqrt; x*x*x*s + k*y.sqrt
  let n := turns.real
  let low := 39.4784176*n*n*(1 + 1e-7)
  let high := 39.4784176*(n+1)*(n+1)*(1 - 1e-7)
  -- The time has one least value between two ends at which it is very long.
  let mut x := low
  let mut z := high
  for _ in [0:100] do
    let u := x + (z-x)/3
    let v := z - (z-x)/3
    if look u < look v then z := v else x := u
  let least := (x + z)/2
  if goal < look least then return []
  let mut out := []
  for far in [high,low] do
    if look far < goal then continue
    let mut short := least
    let mut long := far
    for _ in [0:70] do
      let m := (short + long)/2
      if look m < goal then short := m else long := m
    let y := y short
    let (f,g) := (1 - y/r,k*(y/mu).sqrt)
    out := ((b - a.scale f).scale (1/g),(b.scale (1 - y/q) - a).scale (1/g)) :: out
  return out

/-- Three burns: far out to `far`, up or down there, and back to the circle `b`. The answer is the whole change of the speed and the seconds. It costs less than `transfer` if the radii differ by
more than about twelve times. -/
def detour (mu a b far : Float) : Float × Float :=
  let (x,y) := ((a + far)/2,(b + far)/2)
  ((orbitSpeed mu a x - circular mu a).abs + (orbitSpeed mu far y - orbitSpeed mu far x).abs + (orbitSpeed mu b y - circular mu b).abs,(orbitPeriod mu x + orbitPeriod mu y)/2)
/-- The radius of the waiting orbit on which a ship behind its target by `degrees` meets it after some turns, and the cost of the burns into this orbit and out of it. -/
def chase (mu radius degrees : Float) (turns : Nat) : Float × Float :=
  let semi := radius*(1 - degrees/360/(max 1 turns).real).pow (2/3)
  (semi,2*(circular mu radius - orbitSpeed mu radius semi).abs)

end Gamelib.World.Rules.Vehicles
