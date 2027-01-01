import Gamelib.World.Rules.VehiclesTools

/-! Plates in a flow: wings, tails, rudders, keels, diving planes, spoilers, parachutes and sails. The same rule works in air and in water, because a plate asks for the medium at its own place.

Each plate sees its own flow. So the stall, the spin, the damping of a roll, the leeway of a boat and the turn by a rudder come from the forces. The levers are those of `lever`: `roll` (right),
`pitch` (nose up) and `yaw` (left) from the order `stick`, and any other order or meter by its name, for example `flaps`, `gear` or `chute`.

* `foils` pushes all things whose stat names a set. Stats: `lift` and `drag` are factors. The meter `ice` in millimeters makes the wings rough. The mark `wash` of an engine makes the flow at the
  tail faster. The mark `stall` is the greatest part of a plate that has lost its flow.
* `canvas` sets sails to the wind. The lever `canvas` is the part of the sails, and the order `sheet` the angle of the sail to the hull in degrees. Without it, the crew finds the best angle.
* `slipstream` takes drag and lift from a body behind another one. The stat `wake` is the lost part of the drag right behind the thing.

Limits: air and water do not get compressed. A plate does not bend, and the flow along its length does not count. The curve after the stall is a flat plate. The wake of a wing reaches the tail
without a delay. -/

namespace Gamelib.World.Rules.Vehicles
open Blockout (Vec)

/-- What a lever does at a plate: degrees of more angle at the full lever, degrees by which the stall comes earlier, and the drag coefficient. -/
structure Flap where
  lever : String
  shift : Float
  early : Float := 0
  drag : Float := 0
  deriving Repr, BEq, Inhabited

/-- A plate. `at_` and `normal` are in the axes of the body, and the flow comes along the first axis. The area is in square meters. The lift coefficient is `slope` for each radian up to `stall`
degrees, and in the next `fade` degrees it falls to that of a flat plate. `rest` is the angle at which the plate stands. `induced` times the square of the lift coefficient is drag. `washed` is the
part of the engine stream that meets the plate, and `downwash` the degrees for each unit of the mean lift coefficient of the wings before it in the list. `opens` names a lever that opens the area.
-/
structure Foil where
  at_ : Vec
  normal : Vec := ⟨0,0,1⟩
  area : Float
  slope : Float := 5
  rest : Float := 0
  stall : Float := 15
  fade : Float := 6
  drag : Float := 0.01
  induced : Float := 0.05
  flaps : List Flap := []
  washed : Float := 0
  downwash : Float := 0
  wing : Bool := false
  opens : Option String := none
  deriving Repr, BEq, Inhabited

/-- The plates of all things whose stat `stat` is above zero. `body` is the drag area of the body from the front, from the side and from above, at the place `bodyAt`. `span` is the width of the wing
in meters for the help near the ground, and zero leaves it out. -/
structure Foils where
  stat : String
  foils : Array Foil
  body : Vec := {}
  bodyAt : Vec := {}
  span : Float := 0
  deriving Repr, Inhabited

/-- Lift, drag and the part of the flow that is lost, for an angle of the flow in degrees. -/
def Foil.coefficients (x : Foil) (angle shift early : Float) (near : Float := 1) : Float × Float × Float :=
  let full := angle + x.rest + shift
  let past := (angle + x.rest).abs - (x.stall - early)
  let part := bound 0 1 (past/x.fade)
  let lift := x.slope*Angle.radians full
  if part == 0 then (lift,x.drag + x.induced*near*lift*lift,0) else
  let (s,c) := ((Angle.radians full).sin,(Angle.radians full).cos)
  ((1-part)*lift + part*2*s*s.abs*c,x.drag + (1-part)*x.induced*near*lift*lift + part*2*s*s,part)

/-- The plates of a usual aircraft: an inner and an outer wing on each side with flaps and ailerons, a tail with an elevator and a fin with a rudder. Lengths are meters and areas square meters. The
wings stand `dihedral` degrees up. -/
def plane (span area arm tail fin : Float) (stall : Float := 15) (dihedral : Float := 4) (elevator aileron rudder : Float := 12) : Array Foil :=
  let ratio := span*span/area
  let slope := 6.283*ratio/(ratio + 2.5)
  let (s,c) := ((Angle.radians dihedral).sin,(Angle.radians dihedral).cos)
  let wing (side part y : Float) (outer : Bool) : Foil := {
    at_ := ⟨0,side*span*y,span*y*s/c⟩,normal := ⟨0,-side*s,c⟩,area := area*part,slope,stall,induced := 1/(2.5*ratio),wing := true,rest := if outer then 0 else 2
    flaps := if outer then [⟨"roll",side*aileron/2,side*aileron/8,0.004⟩] else [⟨"flaps",8,1.6,0.05⟩]}
  #[wing 1 0.29 0.15 false,wing (-1) 0.29 0.15 false,wing 1 0.21 0.37 true,wing (-1) 0.21 0.37 true,
    {at_ := ⟨-arm,0,0⟩,area := tail,slope := 4,stall := 16,induced := 0.08,rest := -1,washed := 0.6,downwash := 36/ratio,flaps := [⟨"pitch",-elevator,0,0.01⟩]},
    {at_ := ⟨-arm,0,0.1*arm⟩,normal := ⟨0,1,0⟩,area := fin,slope := 3,stall := 18,induced := 0.12,washed := 0.6,flaps := [⟨"yaw",-rudder,0,0.01⟩]}]

/-- The least speed in m/s of a wing that carries a mass. -/
def stallSpeed (mass area most density : Float) (gravity : Float := 9.8) : Float := (2*mass*gravity/(density*area*most)).sqrt

def foils (sets : List Foils) : Rule Unit := .of "foils" fun w => Id.run do
  let air := media w
  let mut out := #[]
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.mass ≤ 0 || t.on.isSome then continue
    let some c := sets.find? fun c => 0 < t.base c.stat | continue
    let f := t.frame
    let (lifts,drags) := (w.stat i "lift" 1,w.stat i "drag" 1)
    let (wash,ice) := (w.stat i "wash",t.level "ice")
    let near := if c.span ≤ 0 then 1 else match w.ray f.at_ (-(w.up f.at_)) (1.5*c.span) fun k => k == i || root w.things k == i with
      | some s => let k := 16*max 0.05 (s.way/c.span); k*k/(1 + k*k)
      | none => 1
    let mut sum := 0
    let mut areas := 0
    let mut lost := 0
    -- No plate can turn the speed around within one tick.
    let firm := 0.5*t.mass/(w.tick*max 0.1 (w.pace i))
    for x in c.foils do
      let p := f.toWorld x.at_
      let m := air p
      if m.density ≤ 0 then continue
      let u := f.dirLocal (t.speedAt p - m.flow)
      let n := u.dot x.normal
      let q := u.x*u.x + (if u.x < 0 then 0 else x.washed*wash)
      let fast := if u.x < 0 then u.x else q.sqrt
      let speed := (fast*fast + n*n).sqrt
      if speed < 0.05 then continue
      let (shift,early,extra) := x.flaps.foldl (init := (0,0,0)) fun (a,b,d) v => let k := lever w i t v.lever; (a + k*v.shift,b + k*v.early,d + k.abs*v.drag)
      let shift := if areas == 0 then shift else shift - x.downwash*sum/areas
      let (l,d,part) := x.coefficients (Angle.degrees ((-n).atan2 fast)) shift (early + (if x.wing then 0.6*ice else 0)) near
      let d := d + extra + (if x.wing then 0.004*ice else 0)
      if x.wing then
        sum := sum + l*x.area
        areas := areas + x.area
        lost := max lost part
      let area := match x.opens with | some v => x.area*bound 0 1 (lever w i t v) | none => x.area
      let size := min (0.5*m.density*area*speed) (firm/max 1 (max l.abs d))
      let across := size*(fast*l*lifts - n*d*drags)
      let along := size*(-n*l*lifts - fast*d*drags)
      out := out.push (.push i (f.dir ((x.normal.scale across) + ⟨along,0,0⟩)) (some p))
    if 0 < lost then out := out.push (.mark {who := i,stat := "stall",plus := lost})
    if c.body != {} then
      let p := f.toWorld c.bodyAt
      let m := air p
      if 0 < m.density then
        let u := f.dirLocal (t.speedAt p - m.flow)
        let k := 0.5*m.density*u.length*drags
        let part (v a : Float) : Float := -v*min firm (k*a)
        out := out.push (.push i (f.dir ⟨part u.x c.body.x,part u.y c.body.y,part u.z c.body.z⟩) (some p))
  return out

/-! ## Sails -/

/-- A sail that turns around its mast. `at_` is the middle of its area in the axes of the body. `close` is the least angle in degrees between the sail and the hull: small for a boat that points
high, and large for a square sail. `lift` is the greatest lift coefficient, and `aspect` the square of the height over the area. -/
structure Cloth where
  at_ : Vec
  area : Float
  close : Float := 12
  lift : Float := 1.4
  aspect : Float := 3
  deriving Repr, BEq, Inhabited

/-- Lift and drag of a sail at an angle to the wind in degrees. -/
def Cloth.coefficients (s : Cloth) (angle : Float) : Float × Float :=
  if angle ≤ 0 then (0,0.08) else
  let lift := if angle ≤ 18 then s.lift*angle/18 else s.lift*(90-angle)/72
  let sin := (Angle.radians angle).sin
  (lift,0.06 + lift*lift/(3.14159*s.aspect) + 1.2*sin*sin*bound 0 1 ((angle-12)/40))

/-- The force ahead and to leeward in newtons for a wind in m/s that comes from `from_` degrees off the bow. Without an angle of the sail, the crew takes the one with the greatest force ahead. -/
def Cloth.force (s : Cloth) (density wind from_ : Float) (sheet : Option Float := none) : Float × Float := Id.run do
  let q := density/2*wind*wind*s.area
  let (sin,cos) := ((Angle.radians from_).sin,(Angle.radians from_).cos)
  let at_ (angle : Float) : Float × Float := let (l,d) := s.coefficients angle; (q*(l*sin - d*cos),q*(l*cos + d*sin))
  if let some a := sheet then return at_ (from_ - max s.close (min 90 a))
  let most := from_ - s.close
  let mut best := at_ 0
  for a in [6.0,10,14,18,24,32,45,60,75,90] do
    if a ≤ most || (a == 6 && 0 < most) then
      let f := at_ (min a most)
      if best.1 < f.1 then best := f
  return best

/-- The sails of all things whose stat is the first part of a pair. -/
def canvas (sets : List (String × Array Cloth)) : Rule Unit := .of "canvas" fun w => Id.run do
  let air := media w
  let mut out := #[]
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.mass ≤ 0 || t.on.isSome then continue
    let some (_,l) := sets.find? fun (s,_) => 0 < t.base s | continue
    let part := bound 0 1 (lever w i t "canvas")
    if part ≤ 0 then continue
    for s in l do
      let p := t.frame.toWorld s.at_
      let m := air p
      if m.density ≤ 0 || 50 < m.density then continue
      let u := t.frame.dirLocal (m.flow - t.speedAt p)
      -- The mast stands on the hull, so a heel makes the wind across the sail weaker by itself.
      let wind := (u.x*u.x + u.y*u.y).sqrt
      if wind < 0.1 then continue
      let (drive,press) := s.force m.density wind (Angle.degrees (u.y.abs.atan2 (-u.x))) ((w.order? i "sheet").map (·.amount))
      let k := part*w.stat i "lift" 1
      out := out.push (.push i (t.frame.dir ⟨drive*k,if u.y < 0 then -press*k else press*k,0⟩) (some p))
  return out

/-- Behind a body with the stat `wake` another one has less drag and less lift. Both effects halve after `reach` meters. -/
def slipstream (reach : Float := 12) (least : Float := 8) : Rule Unit := .of "slipstream" fun w => Id.run do
  let mut out := #[]
  let ahead := w.all.filter fun (_,t) => 0 < t.base "wake" && t.on.isNone && least < t.velocity.length
  for (i,t) in ahead do
    for (j,u) in ahead do
      if i == j then continue
      let way := t.velocity.unit
      let d := t.at_ - u.at_
      let far := d.dot way
      if far < 0 || 5*reach < far || t.reach < (d - way.scale far).length || u.velocity.dot way < least then continue
      let part := (-0.693*(max 0 (far - t.reach - u.reach))/reach).exp
      let wake := w.stat i "wake"
      out := out ++ #[.mark {who := j,stat := "drag",times := 1 - wake*part},.mark {who := j,stat := "lift",times := 1 - 0.6*wake*part}]
  return out

end Gamelib.World.Rules.Vehicles
