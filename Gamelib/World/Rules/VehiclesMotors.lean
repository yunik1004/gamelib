import Gamelib.World.Rules.VehiclesTools

/-! Engines that push in any place: propellers in air and in water, rotors, jets and rockets, and the wheels and thrusters that turn a body.

* `motors` pushes things whose stat names a set. A propeller uses its power by the theory of an ideal disk, so its thrust falls with the speed and with thin air. A rocket needs no air. The lever
  `gas` is the throttle. Parts of the orders `stick` and `push` can add to it, so four rotors, a tilting rotor and thrusters need only numbers.
* `gyro` turns a body by the order `stick` in degrees per second. Stats: `gyro` is the greatest rate and `gyroforce` the change in a second, four times the rate without it. With the stat `steadies`
  the spin also ends without an order. It fits spacecraft, riders in the air and anything that turns without a surface.
* `jets` moves a body by the order `push` along its own axes. Stats in m/s²: `jets` ahead, `jets:side` and `jets:back`. With the stat `assist` in m/s the order asks for a part of this speed, and the
  jets end each drift. Without it the body keeps its speed while it turns.
* `steady` holds a body up by a torque, for example a rider on a bike. The stat `steady` is in newton meters for each radian, and the body leans into a turn.
* `reactor` shares power. Each meter `share:NAME` holds parts of the power, and it fills the meter `NAME`. The order `share` moves one part to the sink `what`.

* `generators` turn one meter into another one, for example fuel into the battery of a submarine.
* `weighs` makes a thing lighter while it burns fuel. The stat `empty` is its mass without fuel, each meter whose name begins with `fuel` holds kilograms, and the stat `dry:NAME` is the mass of a
  stage that falls off when the meter NAME is empty.

The stat `drive` is a factor on all engines. Damage, a boost or help for the last one can mark it.

Limits: a stage that falls off flies on as a thing without an engine. A propeller has no blades. Wheels that turn a spacecraft never get full. -/

namespace Gamelib.World.Rules.Vehicles
open Blockout (Vec)

/-- An engine. `at_` and `dir` are in the axes of the body.

A propeller has a power in watts and a disk in square meters, and `quality` is the part of the power for the ideal disk. A rocket or a jet has `thrust` in newtons. `back` is the part of the force
backward. `breath` is the density of air at which an engine gives its full power, and zero needs no air. `breathes` is the place of its intake.

The engine takes `fuel` kilograms from its meter: `burn` for each joule of a propeller, or the thrust over the speed `exhaust` of a rocket. `after` names a meter that must be empty first, for the
next stage. `gas` is the part of the lever `throttle`. `stick` and `push` are the parts of roll, pitch and yaw and of the three axes that add to it. `tilt` turns the thrust up to so many degrees
with the stick. `turns` is the torque of the drive in newton meters for each watt, around `dir`. -/
structure Motor where
  at_ : Vec := {}
  dir : Vec := ⟨1,0,0⟩
  power : Float := 0
  disk : Float := 0
  quality : Float := 0.6
  thrust : Float := 0
  back : Float := 0
  breath : Float := 0
  breathes : Option Vec := none
  fuel : String := "fuel"
  burn : Float := 0
  exhaust : Float := 0
  after : Option String := none
  throttle : String := "gas"
  gas : Float := 1
  stick : Vec := {}
  push : Vec := {}
  tilt : Float := 0
  turns : Float := 0
  deriving Repr, BEq, Inhabited

/-- The thrust in newtons of an ideal disk for a power in watts, at a speed of the flow in m/s. -/
def diskThrust (power density disk flow : Float) : Float := Id.run do
  if power ≤ 0 || disk ≤ 0 || density ≤ 0 then return 0
  let u := max 0 flow
  let mut t := (2*density*disk*power*power).cbrt
  for _ in [0:6] do t := (t + 2*power/(u + (u*u + 2*t/(density*disk)).sqrt))/2
  return t

/-- The change of the speed in m/s that fuel gives in empty space. -/
def deltaV (exhaust full empty : Float) : Float := exhaust*(full/empty).log

/-- The engines of all things whose stat is the first part of a pair. -/
def motors (sets : List (String × Array Motor)) : Rule Unit := .of "motors" fun w => Id.run do
  let air := media w
  let mut out := #[]
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.on.isSome && t.mass ≤ 0 then continue
    let some (_,l) := sets.find? fun (s,_) => 0 < t.base s | continue
    let (roll,pitch,yaw) := (lever w i t "roll",lever w i t "pitch",lever w i t "yaw")
    let (x,y,z) := (lever w i t "x",lever w i t "y",lever w i t "z")
    let drive := w.stat i "drive" 1
    let mut wash := 0
    for e in l do
      let p := bound (-e.back) 1 (e.gas*lever w i t e.throttle + e.stick.x*roll + e.stick.y*pitch + e.stick.z*yaw + e.push.x*x + e.push.y*y + e.push.z*z)*drive
      if p == 0 then continue
      let tank := t.meter? e.fuel
      if tank.any (fun m => m.value ≤ m.least) && (0 < e.burn || 0 < e.exhaust) || e.after.any (fun n => 0 < t.level n) then continue
      let at_ := t.frame.toWorld e.at_
      let m := air at_
      let breath := if e.breath ≤ 0 then 1 else
        let d := match e.breathes with | some q => (air (t.frame.toWorld q)).density | none => m.density
        if 50 < d then 0 else min 1 (d/e.breath)
      if breath ≤ 0 then continue
      let dir := if e.tilt == 0 then e.dir else
        -- The thrust leans to the side at which it turns the body as the stick asks.
        (e.dir + ((⟨roll,-pitch,yaw⟩ : Vec).cross (e.at_.unitOr e.dir)).scale (Angle.radians e.tilt)).unit
      let dir := t.frame.dir dir
      let force := if 0 < e.disk then
          let flow := (t.speedAt at_ - m.flow).dot dir*(if p < 0 then -1 else 1)
          let f := diskThrust (e.power*p.abs*breath*e.quality) m.density e.disk flow
          f*(if p < 0 then -1 else 1)
        else e.thrust*p*breath
      if 0 < e.disk && 0 < force then wash := max wash (2*force/(m.density*e.disk))
      out := out.push (.push i (dir.scale force) (some at_))
      if e.turns != 0 then out := out ++ torque i t (dir.scale (e.turns*e.power*p*breath))
      let used := e.burn*e.power*p.abs*breath + (if 0 < e.exhaust then e.thrust*p.abs*breath/e.exhaust else 0)
      if 0 < used && tank.isSome then out := out.push (.fill i e.fuel (-used*w.tick*w.pace i))
    if 0 < wash then out := out.push (.mark {who := i,stat := "wash",plus := wash})
  return out

/-- The mass follows the fuel. An empty stage leaves with the speed `push` in m/s backward and the event `staged`. The stat `parts:NAME` is the number of parts at the end of the list that belong to
it. -/
def weighs (push : Float := 1) : Rule Unit := .each "weighs" (fun t => 0 < t.base "empty") fun _ i t => Id.run do
  let mut out : Array Change := #[]
  let mut m := t.base "empty"
  let mut parts := t.parts
  for (n,k) in t.meters do
    if !n.startsWith "fuel" then continue
    let dry := t.base ("dry:" ++ n)
    m := m + k.value + (if k.least < k.value then dry else 0)
    if k.least < k.value || dry ≤ 0 then continue
    -- The stage takes its parts along. Without parts of its own it is a ball behind the thing.
    let keep := parts.size - min (parts.size-1) (t.base ("parts:" ++ n)).toUInt64.toNat
    let own := parts.extract keep parts.size
    let r := (dry/4000).cbrt
    let middle := if own.isEmpty then ⟨-(t.reach + r + 0.1),0,0⟩ else (own.foldl (fun (s : Vec) p => s + p.frame.at_) {}).scale (1/own.size.real)
    let own := if own.isEmpty then #[{shape := .ball r}] else own.map fun p => {p with frame := {p.frame with at_ := p.frame.at_ - middle}}
    let p := t.frame.toWorld middle
    parts := parts.extract 0 keep
    out := out ++ #[.stat i ("dry:" ++ n) none,.event {kind := "staged",who := some i,at_ := p,what := n},
      .spawn {name := "stage",side := t.side,mass := dry,parts := own,frame := {t.frame with at_ := p},velocity := t.speedAt p - t.frame.ex.scale push,spin := t.spin}]
  if parts.size < t.parts.size then out := out.push (.parts i parts)
  return if (m - t.mass).abs < 1e-6*t.mass then out else out.push (.mass i m)

/-- Turn a body by the order `stick`. -/
def gyro : Rule Unit := .each "gyro" (fun t => 0 < t.base "gyro" && t.on.isNone && 0 < t.mass) fun w i t => Id.run do
  let o := w.order? i "stick"
  if o.isNone && t.base "steadies" ≤ 0 then return #[]
  let a := (o.map (·.aim)).getD {}
  let rate := Angle.radians (w.stat i "gyro")
  -- A positive pitch lifts the nose.
  let part (x : Float) : Float := rate*max (-1) (min 1 x)
  let want : Vec := ⟨part a.x,-(part a.y),part a.z⟩
  let now := t.frame.dirLocal t.spin
  let most := Angle.radians (w.stat i "gyroforce" (4*w.stat i "gyro"))
  let push (x y inertia : Float) : Float := t.mass*inertia*bound (-most) most ((y - x)/(2*w.tick))
  -- On its wheels a body without an order turns by them.
  return torque i t (t.frame.dir ⟨push now.x want.x t.inertia.x,push now.y want.y t.inertia.y,if o.isNone && 0 < w.stat i "wheels" then 0 else push now.z want.z t.inertia.z⟩)

/-- Move a body by jets in all directions. The jets take `burn` from the meter `fuel` for each m/s of a change, if the body has one. -/
def jets (fuel : String := "fuel") (burn : Float := 0) : Rule Unit := .each "jets" (fun t => 0 < t.base "jets" && t.on.isNone && 0 < t.mass) fun w i t =>
  let a := ((w.order? i "push").map (·.aim)).getD {}
  let drive := w.stat i "drive" 1
  let ahead := w.stat i "jets"*drive
  let side := w.stat i "jets:side" (0.5*t.base "jets")*drive
  let back := w.stat i "jets:back" (0.5*t.base "jets")*drive
  let top := w.stat i "assist"
  let a : Vec := ⟨bound (-1) 1 a.x,bound (-1) 1 a.y,bound (-1) 1 a.z⟩
  let wish : Vec := if 0 < top then (a.scale top - t.frame.dirLocal t.velocity).scale (1/w.tick) else ⟨a.x*(if 0 < a.x then ahead else back),a.y*side,a.z*side⟩
  let f : Vec := ⟨bound (-back) ahead wish.x,bound (-side) side wish.y,bound (-side) side wish.z⟩
  if f.length < 1e-9 || 0 < burn && (t.meter? fuel).any (·.value ≤ 0) then #[] else
  #[.push i ((t.frame.dir f).scale t.mass)] ++ if 0 < burn then #[.fill i fuel (-burn*f.length*w.tick)] else #[]

/-- Hold a body up, and lean it into its turn. -/
def steady : Rule Unit := .each "steady" (fun t => 0 < t.base "steady" && t.on.isNone && 0 < t.mass) fun w i t =>
  let k := w.stat i "steady"
  let up := ((t.support.map (·.normal)).getD (w.up t.at_))
  let upright := w.up t.at_
  -- In a turn the pull of the ground must go through the wheels.
  let side := (level upright t.frame.ey).unit
  let want := (up + side.scale (bound (-0.8) 0.8 ((level upright t.velocity).length*t.spin.dot upright/max 1 (w.pull t.at_).length))).unit
  let roll := (t.frame.ez.cross want).dot t.frame.ex
  let arm := t.mass*t.inertia.x
  let most := arm/w.tick
  torque i t (t.frame.ex.scale (k*roll - min most (2*(k*arm).sqrt)*(t.spin.dot t.frame.ex)))

/-- A generator. The stat `stat` of the thing above zero runs it while its lever `lever` is above zero, or always without a lever. In a second it takes `uses` from the meter `from_` and gives
`gives` to the meter `to`. With `breath` it needs air of this density at the place `at_`, for example at the top of a mast. -/
structure Generator where
  stat : String
  from_ : String := "fuel"
  to : String := "battery"
  uses : Float := 0.01
  gives : Float := 1
  lever : Option String := none
  breath : Float := 0
  at_ : Vec := {}
  deriving Repr, BEq, Inhabited

def generators (list : List Generator) : Rule Unit := .of "generators" fun w => Id.run do
  let air := media w
  let mut out := #[]
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone then continue
    for g in list do
      if t.base g.stat ≤ 0 then continue
      let some m := t.meter? g.to | continue
      let power := match g.lever with | some n => bound 0 1 (lever w i t n) | none => 1
      let d := if g.breath ≤ 0 then 1 else (air (t.frame.toWorld g.at_)).density
      if power ≤ 0 || m.most ≤ m.value || t.level g.from_ ≤ 0 || 50 < d || d < g.breath then continue
      let dt := w.tick*w.pace i
      out := out ++ #[.fill i g.from_ (-g.uses*power*dt),.fill i g.to (g.gives*power*dt)]
  return out

/-- Move one part of a power to the sink `to` from the fullest other one. -/
def sharePart (l : List (String × Nat)) (to : String) : List (String × Nat) :=
  match l.foldl (init := (none : Option (String × Nat))) fun best (n,k) => if n != to && 0 < k && best.all (·.2 < k) then some (n,k) else best with
  | some (from_,_) => if l.any (·.1 == to) then l.map fun (n,k) => if n == to then (n,k+1) else if n == from_ then (n,k-1) else (n,k) else l
  | none => l

/-- No sink gets lost. -/
theorem sharePart_names (l : List (String × Nat)) (to : String) : (sharePart l to).map (·.1) = l.map (·.1) := by
  unfold sharePart
  split
  · split
    · rw [List.map_map]
      apply List.map_congr_left
      intro p _
      simp only [Function.comp]
      split
      · rfl
      · split <;> rfl
    · rfl
  · rfl

/-- Share the stat `reactor`, in units for each second, among the sinks. Each sink `(NAME, factor)` fills the meter `NAME` by its parts of the power times the factor. -/
def reactor (sinks : List (String × Float)) : Rule Unit := .each "reactor" (fun t => 0 < t.base "reactor") fun w i t => Id.run do
  let parts := sinks.map fun (n,_) => (n,(t.level ("share:" ++ n)).round.toUInt64.toNat)
  let all := (parts.map (·.2)).sum
  let mut out := #[]
  for (n,f) in sinks do
    out := out.push (.fill i n (w.stat i "reactor"*w.tick*((parts.lookup n).getD 0).real/(max 1 all).real*f))
  if let some o := w.order? i "share" then
    for ((n,a),(_,b)) in parts.zip (sharePart parts o.what) do
      if a != b then out := out.push (.fill i ("share:" ++ n) (b.real - a.real))
  return out

end Gamelib.World.Rules.Vehicles
