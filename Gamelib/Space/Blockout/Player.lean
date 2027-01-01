import Gamelib.Core.Decimal
import Gamelib.Space.Blockout.Bodies

/-! Move one player for one step: steer, fall, stop at solids, slide along walls, take items, ride belts and lifts, and carry or throw solids. -/

namespace Gamelib.Blockout

open Angle (radians)

variable (g : Blockout)

/-- The balls that stand for the body of a player: their heights above the feet. -/
def Runner.levels (r : Runner) : List Float :=
  if 4*r.radius < r.height then [r.radius,r.height/2,r.height-r.radius] else [r.radius,r.height-r.radius]

/-- Only the feet of a player meet a cloud. `h` is the height of the ball that touches it. -/
private def Runner.treads (r : Runner) (h depth : Float) (n : Vec) : Bool := h == r.radius && 0.7 < n.z && depth < 0.3

/-- A movement that ends deeper in a still solid does not take place, so nothing presses a player through a floor. Return the place that the player reaches from `past` on the way to
`to`, and whether the solids hold the player at one height. `came` is the velocity before the contacts, and `part` is the time of this movement. -/
private def keep (r : Runner) (near : Array Scene) (past to came : Vec) (part : Float) : Vec × Bool :=
  let levels := r.levels
  let still := near.filter fun c => c.solid.drive matches .still
  -- A body in a cloud is not deep in a solid. Otherwise a player in a cloud could go into the wall behind it.
  let deep (p : Vec) := still.foldl (init := (0 : Float)) fun m c =>
    levels.foldl (fun m h => if c.misses c.next p.x p.y (p.z + h) r.radius then m else match c.touch c.next (p + ⟨0,0,h⟩) r.radius with
      | some (depth,n) => if c.solid.kind == .cloud && !r.treads h depth n then m else max m depth
      | none => m) m
  let now := deep to
  let old := deep past
  if !(0.05 < now && old < now) then (to,false) else
    -- Keep the part of the movement that does not go deeper.
    let way := to - past
    let free (d : Vec) := deep (past + d) ≤ max 0.05 (old + 1e-6)
    let up : Vec := ⟨0,0,came.z*part⟩
    -- The player can also slide along each still wall.
    let along := still.toList.flatMap fun c => levels.filterMap fun h => (c.touch c.next (past + ⟨0,0,h⟩) r.radius).bind fun (_,n) =>
      if n.flat.length < 0.1 then none else
        let n := n.flat.unit
        some (came.flat.scale part - n.scale ((came.scale part).dot n))
    let ways : List Vec := (if 0 < came.z then [came.scale part,up] else []) ++ [way.flat,came.flat.scale part] ++ along ++ [⟨0,0,way.z⟩]
    let d := (ways.find? free).getD {}
    (past + d,d.z == 0)

/-- The velocity of a player after the wish `want`, a jump and the gravity act for one step, and the seconds of flight that remain. -/
private def steer (r : Runner) (p : Player) (want : Vec) (jump : Bool) : Vec × Float := Id.run do
  let dt := g.tick
  let able := p.down ≤ 0
  let mut v := p.velocity
  -- Steer relative to the ground, along its slope.
  match p.ground with
  | some n =>
    let goal := p.base + (want - n.scale (want.dot n))
    let d := goal - v
    let d := d - n.scale (d.dot n)
    let most := r.accel*p.grip*dt*(if able then 1 else 0.2)
    v := v + (if d.length ≤ most then d else d.unit.scale most)
  | none =>
    do
      let d := (want - v).flat
      let most := r.airAccel*dt
      -- Without an input the player keeps the speed in the air. Speed above the own speed fades.
      let fast := v.flat.length - r.speed
      if r.drag.isSome && 0 < fast then
        let drag := r.drag.getD 0
        -- An input against the speed brakes. Another input turns the speed, and only the drag makes it smaller.
        let u := if able && 1e-6 < want.length then v + (if d.length ≤ most then d else d.unit.scale most) else v
        let low := v.flat.length - min (drag*dt) fast
        let brakes := able && want.dot v < 0
        v := if brakes then u else ⟨0,0,u.z⟩ + u.flat.unit.scale (if able && 1e-6 < want.length then max low u.flat.length else low)
      else if able && 1e-6 < want.length then v := v + (if d.length ≤ most then d else d.unit.scale most)
      else if 0 < fast then v := v - v.flat.unit.scale (min most fast)
  if jump && able && p.ground.isSome then v := {v with z := r.jump + max 0 p.base.z}
  match p.ground with
  -- On walkable ground the weight presses into the ground, so the player does not slide.
  | some n => if jump && able then v := v - ⟨0,0,g.gravity*dt⟩
              else if 0.2 < p.grip then v := v - n.scale (g.gravity*dt) else v := v - ⟨0,0,g.gravity*dt⟩
  | none => v := v - ⟨0,0,g.gravity*dt⟩
  let mut flight := p.flight
  if jump && able && p.ground.isNone && 0 < flight then
    flight := max 0 (flight-dt)
    v := {v with z := max v.z (min r.fly (v.z + 3*g.gravity*dt))}
  if p.floats then
    if jump && able then v := {v with z := max v.z (min r.fly (v.z + 3*g.gravity*dt))}
    else v := {v with z := max v.z (-1.5)}
  return (v,flight)

/-- Guided solids that are deep in the body when the step begins. -/
private def engulfed (r : Runner) (p : Player) (near : Array Scene) : List Nat :=
  if !near.any (·.guided) then [] else
  let mid := p.at_ + ⟨0,0,r.height/2⟩
  near.toList.filterMap fun c => if !c.guided || r.height < (c.now.at_ - mid).length - c.reach then none else
    let long := r.height - 2*r.radius
    let count := max 1 (min 40 (2*long/(max 0.02 c.solid.shape.thin)).ceil.toUInt64.toNat)
    let gap : Float := (List.range (count+1)).foldl (fun m (k : Nat) =>
      min m (c.solid.shape.gap (c.now.toLocal (p.at_ + ⟨0,0,r.radius + long*k.real/count.real⟩))).1) 1e9
    let most : Float := if p.inside.contains c.index then r.radius else r.radius/2
    if gap < most then some c.index else none

/-! ## One step in parts -/

/-- What stays the same while a player moves for one step. -/
private structure Stride where
  g : Blockout
  /-- The body with the speed and the jump of its animal. -/
  r : Runner
  w : World
  p : Player
  /-- The solids that can stop the player. Guided solids come first, so the still ones have the last word. -/
  near : Array Scene
  /-- Guided solids that are deep in the body when the step begins. They do not push the player until it has left the body. -/
  inside : List Nat
  /-- The number of the parts, the time of one part and the greatest way of a guided solid in it. -/
  parts : Nat
  part : Float
  lead : Float

/-- A player and the bodies in the middle of a step. -/
private structure Motion where
  at_ : Vec
  v : Vec
  facing : Vec
  ground : Option Vec := none
  base : Vec := {}
  grip : Float := 1
  wall : Option (Vec × Nat) := none
  /-- The greatest speed with which something strikes the player, and whether something hurts. -/
  blow : Float := 0
  stings : Bool := false
  /-- A guided solid touches the player in this part, or has touched the player in this step. -/
  pressed : Bool := false
  pushed : Bool := false
  /-- A solid or a portal throws the player, so the speed has no limit. -/
  thrown : Bool := false
  /-- The solids that threw the player in this step. Each one throws only once, so a player between a spring and the ground does not get faster and faster. -/
  flung : List Nat := []
  /-- The last pass found no contact. -/
  clear : Bool := true
  armor : Nat
  safe : Float
  flight : Float
  ride : Option (Float × Float)
  floats : Bool := false
  taken : List Nat := []
  bodies : Array (Option Body)
  touched : List Nat
  removed : List Nat
  cracked : List (Nat × Nat)

variable (x : @& Stride)

/-- The middle of the body above the feet. -/
private def Stride.mid : Float := x.r.height/2

/-- A solid with `launch` throws the player. A stomp on a solid that hurts throws straight up. The top of a box throws along its own axis, and another shape throws away from the contact. `before` is the velocity before the contact. -/
private def fling (c : Scene) (f : Frame) (n under before : Vec) (m : Motion) : Motion :=
  let m := {m with thrown := true,flung := c.index :: m.flung}
  if c.solid.hurts then {m with v := {before with z := c.solid.launch + max 0 under.z}} else
  let box := c.solid.shape matches .box _
  let axis := if box then f.ez else n
  let v := if box then before else m.v
  {m with v := v + axis.scale (c.solid.launch - (v - under).dot axis)}

/-- A contact takes the speed into the solid away. A body with a mass gets the impulse. `spot` is the place of the contact. -/
private def stop (c : Scene) (n spot under : Vec) (body : Option Body) (m : Motion) : Motion :=
  let vn := (m.v - under).dot n
  if !(vn < 0) then m else
  let blow := if n.z < 0.7 then max m.blow (under.dot n) else m.blow
  match body with
  | some b =>
    let j := -vn / (1/x.r.mass + c.solid.ease b spot n)
    {m with blow,v := m.v + n.scale (j/x.r.mass),bodies := m.bodies.set! c.index (some (c.solid.tame (c.solid.push b spot (n.scale (-j)))))
            touched := if m.touched.contains c.index then m.touched else c.index :: m.touched}
  | none => {m with blow,v := m.v - n.scale vn}

/-- The ball of the body at the height `h` meets the solid `c` at the place `f`. Only the feet of a falling player meet a cloud. -/
private def meet (c : Scene) (f : Frame) (h : Float) (m : Motion) : Motion := Id.run do
  let r := x.r
  if c.misses f m.at_.x m.at_.y (m.at_.z + h) r.radius then return m
  let q := m.at_ + ⟨0,0,h⟩
  let some (depth,n) := c.touch f q r.radius | return m
  if c.solid.kind == .cloud && !(r.treads h depth n && (m.v - c.surface x.g x.w.bodies (q - n.scale r.radius)).z ≤ 0.01) then return m
  if x.inside.contains c.index then return if c.solid.hurts then {m with stings := true} else m
  -- The contact before this one can have pushed the same body.
  let body := (m.bodies[c.index]?).join
  let spot := q - n.scale (r.radius - depth)
  let under := match body with
    | some b => b.speedAt spot
    | none => c.surface x.g x.w.bodies spot
  let before := m.v
  let mut m := {m with clear := false,pressed := m.pressed || c.guided,pushed := m.pushed || c.guided,at_ := m.at_ + n.scale depth}
  m := stop x c n spot under body m
  let stomp := 0 < c.solid.launch && 0.5 < n.z
  if c.solid.hurts then
    if !stomp then m := {m with stings := true}
    else if !m.removed.contains c.index then m := {m with removed := x.g.remove m.removed [c.index]}
  if let some s := c.solid.breaks then
    if !m.cracked.any (·.1 == c.index) then
      m := {m with cracked := (c.index,x.w.steps + (s/x.g.tick).round.toUInt64.toNat) :: m.cracked}
  -- The side and the bottom of a box throw nobody.
  let throws := if c.solid.hurts then stomp else !(c.solid.shape matches .box _) || 0.5 < n.dot f.ez
  if 0 < c.solid.launch && throws then return if m.flung.contains c.index then m else fling c f n under before m
  if (radians r.slope).cos ≤ n.z then return {m with ground := some n,base := under,grip := c.solid.grip}
  return if -0.3 < n.z then {m with wall := some (n,c.index)} else m

/-- One pass over all solids near the player in part `k`. -/
private def pass (levels : List Float) (k : Nat) (m : Motion) : Motion := Id.run do
  let mut m := {m with clear := true}
  for c in x.near do
    let f := match (m.bodies[c.index]?).join with
      | some b => b.frame
      | none => if !c.guided || k+1 = x.parts then c.next else c.solid.pose (x.g.time x.w + x.part*(k+1).real)
    for h in levels do m := meet x c f h m
  return m

/-- A player who enters a portal stays upright and leaves the other one at once. -/
private def cross (gates : Array (Scene × Scene)) (m : Motion) : Option Motion :=
  let mid : Vec := ⟨0,0,x.mid⟩
  let wide (n : Vec) : Float := x.r.radius + (x.mid-x.r.radius)*n.z.abs
  (gates.find? fun (a,_) => a.enters (m.at_ + mid) (m.v.scale x.part) wide).map fun (a,o) =>
    let ahead := (a.next.through o.next m.facing).flat
    {m with at_ := o.leaves wide - mid,v := a.next.through o.next m.v,facing := if 0.1 < ahead.length then ahead.unit else m.facing,ground := none,wall := none,thrown := true}

/-- The end of a part that began at `past` with the velocity `came`. A push of a guided solid is not longer than `most`, and nothing presses the player through a still solid.
Walls that hold a falling player stop the fall. They are no ground, so the player cannot climb by jumps. -/
private def hold (past came : Vec) (most : Float) (m : Motion) : Motion :=
  let way := m.at_ - past
  let long := m.pressed && most < way.length
  if !long && m.clear then m else
  let (at_,holds) := keep x.r x.near past (if long then past + way.unit.scale most else m.at_) came x.part
  {m with at_,v := if holds && m.v.z < 0 then {m.v with z := 0} else m.v}

/-- Move the player in all parts. Each part has up to three passes over the solids. -/
private def travel (gates : Array (Scene × Scene)) (m : Motion) : Motion := Id.run do
  let levels := x.r.levels
  let mut m := m
  for k in [0:x.parts] do
    if let some out := cross x gates m then return out
    let (past,came) := (m.at_,m.v)
    m := {m with at_ := m.at_ + m.v.scale x.part,pressed := false}
    for _ in [0:3] do
      m := pass x levels k m
      if m.clear then break
    m := hold x past came (came.length*x.part + x.lead + 0.05) m
  return m

/-! ## After the movement -/

/-- A guided solid that squeezes a player out does not make the player faster than the solid. The gravity can still make a player who slides faster. -/
private def squeeze (m : Motion) : Motion :=
  if !m.pushed || m.thrown then m else
  let dt := x.g.tick
  let p := x.p
  let push := x.near.foldl (init := (0 : Float)) fun m c => if !c.guided then m else
    let way := c.next.toWorld (c.now.toLocal p.at_) - p.at_
    max m ((if c.solid.upright then way.flat.length else way.length) + c.solid.belt.length*dt)
  let quick := max (p.velocity.flat.length + x.g.gravity*dt) (x.r.speed + push/dt)
  let v := if quick < m.v.flat.length then m.v - m.v.flat + m.v.flat.unit.scale quick else m.v
  let way := (m.at_ - p.at_).flat
  {m with v,at_ := if quick*dt + 0.05 < way.length then m.at_ - way + way.unit.scale (quick*dt + 0.05) else m.at_}

/-- A solid that hurts takes the animal, then the armor, and then it knocks the player down. The player is safe for some time after the first two. -/
private def sting (m : Motion) : Motion :=
  if !(m.stings && x.p.safe ≤ 0 && x.p.down ≤ 0) then m
  else if m.ride.isSome then {m with ride := none,safe := 1.5}
  else if 0 < m.armor then {m with armor := m.armor-1,safe := 1.5}
  else {m with blow := max m.blow (x.r.sturdy+1)}

/-- Take the items that the player touches, go through a pipe and float in water or at a vine. -/
private def collect (close : Array Scene) (m : Motion) : Motion := Id.run do
  let levels := x.r.levels
  let mut m := {m with floats := x.g.pools.any (·.holds (m.at_ + ⟨0,0,x.mid⟩))}
  for c in close do
    if !c.solid.kind.stands && levels.any fun h => (c.touch c.next (m.at_ + ⟨0,0,h⟩) x.r.radius).isSome then
      let took := {m with taken := c.index :: m.taken,removed := x.g.remove m.removed [c.index]}
      match c.solid.kind with
      | .item more time => m := {took with armor := m.armor + more,flight := m.flight + time}
      | .ride speed jump => m := {took with ride := some (speed,jump)}
      | .warp to => m := {m with at_ := to,v := {},ground := none,wall := none}
      | .vine => m := {m with floats := true}
      | .portal _ | .block | .cloud => pure ()
  return m

/-- Take, carry or throw a solid. A knock or a free button lets it go. The answer is also the solid in the hands. -/
private def carry (close : Array Scene) (able struck wants : Bool) (m : Motion) : Motion × Option Nat := Id.run do
  let chest := m.at_ + ⟨0,0,x.mid⟩
  let body (i : Nat) (m : Motion) : Option (Solid × Body) := do return (← x.g.solids[i]?,← (m.bodies[i]?).join)
  let mut m := m
  let mut held := x.p.held
  if struck || !wants then
    if let some i := held then
      if let some (s,b) := body i m then
        m := {m with bodies := m.bodies.set! i (some {b with velocity := m.v + m.facing.scale (s.toss.getD 0)})}
      held := none
  else if held.isNone && able then
    held := (close.find? fun c => c.solid.toss.isSome && !x.w.held.contains c.index &&
      ((m.bodies[c.index]?).join.any fun b => (b.frame.at_ - chest).length < c.reach + x.r.radius + 0.8)).map (·.index)
  if let some i := held then
    if let some (s,b) := body i m then
      let place := chest + m.facing.scale (x.r.radius + s.shape.reach + 0.05)
      m := {m with bodies := m.bodies.set! i (some {b with frame := {b.frame with at_ := place},velocity := m.v,spin := {}})
                   touched := if m.touched.contains i then m.touched else i :: m.touched}
  return (m,held)

/-- The plates under a player at `at_`, and the open doors that would shut on the player. -/
private def treads (scene : Array Scene) (at_ : Vec) : List Nat := Id.run do
  let g := x.g
  let w := x.w
  let r := x.r
  let mut treads := w.treads
  if g.solids.any (!·.pressed.isEmpty) then
    for c in g.plates scene do
      if !treads.contains c.index && !w.absent c.index && ((c.touch c.next (at_ + ⟨0,0,r.radius⟩) (r.radius+0.03)).any fun (_,n) => 0.7 < n.z) then
        treads := c.index :: treads
    for i in w.open_ do
      if let some c := scene[i]? then
        if !treads.contains i && r.levels.any fun h => (c.touch (c.solid.pose (g.time w + g.tick)) (at_ + ⟨0,0,h⟩) r.radius).isSome then treads := i :: treads
  return treads

/-- Prepare the step of a player with the first velocity `v`. In one part the player moves at most by the radius, so the center of the body stays above a floor that it meets.
The way of a solid near the player counts too. The answer also holds all solids that matter in this step. A solid that players can carry does not block them. Otherwise a player could climb on a thrown solid. -/
private def prepare (r : Runner) (scene : Array Scene) (w : World) (p : Player) (v : Vec) : Stride × Array Scene :=
  let dt := g.tick
  let at_ := p.at_
  let longest := scene.foldl (init := (0 : Float)) fun most c => if !c.guided then max most 0 else
    let way := (c.next.toWorld (c.now.toLocal at_) - at_).length
    max most (if c.reach + r.height + 0.5 + way + v.length*dt < (c.next.at_ - at_).length then 0 else way)
  let parts := max 1 (parts ((v.length*dt + longest)/r.radius) 1000)
  let part := dt/parts.real
  let close := scene.filter fun c =>
    let far := c.reach + r.height + 0.5 + v.length*(dt-part)
    let d := at_ + v.scale part - c.next.at_
    d.dot d ≤ far*far && !w.absent c.index
  let near := close.filter fun c => c.solid.kind.stands && c.solid.toss.isNone && p.held != some c.index
  let near := if near.any (·.guided) then near.filter (·.guided) ++ near.filter (!·.guided) else near
  ({g,r,w,p,near,inside := engulfed r p near,parts,part,lead := longest/parts.real},close)

/-- Advance one player against the solids. The bodies feel the weight and the push of the
player. Give the scene of the same step. A fast player moves in several parts, so a thin solid stops a fall from any height. -/
def stepPlayer (scene : Array Scene) (w : World) (p : Player) (input : Input) : Player × World :=
  let r := match p.ride with
    | some (speed,jump) => {g.runner with speed := g.runner.speed*speed,jump := g.runner.jump*jump}
    | none => g.runner
  let able := p.down ≤ 0
  let want := if able then
      let m := input.move.flat
      let n := m.length
      (if 1 < n then m.scale (1/n) else m).scale r.speed
    else {}
  let (v,flight) := g.steer r p want input.jump
  let (x,close) := prepare g r scene w p v
  let m : Motion := {
    at_ := p.at_,v,flight,facing := if 1e-6 < want.length then want.unit else p.facing
    armor := p.armor,safe := max 0 (p.safe-g.tick),ride := p.ride
    bodies := w.bodies,touched := w.touched,removed := w.removed,cracked := w.cracked}
  let m := collect x close (sting x (squeeze x (travel x (portals scene w) m)))
  let struck := r.sturdy < m.blow && able
  let m := if struck then {m with v := m.v + ⟨0,0,m.blow*0.4⟩,ground := none} else m
  let (m,held) := carry x close able struck input.hold m
  let treads := treads x scene m.at_
  ({at_ := m.at_,velocity := m.v,ground := m.ground,base := m.base,grip := m.grip,down := if struck then r.down else max 0 (p.down-g.tick),hits := p.hits + (if struck then 1 else 0)
    armor := m.armor,safe := m.safe,flight := m.flight,ride := m.ride,facing := m.facing,held,wall := m.wall,floats := m.floats,inside := x.inside},
    {w with bodies := m.bodies,touched := m.touched,removed := m.removed,cracked := m.cracked,treads,expired := g.lost w.removed m.removed m.taken ++ w.expired
            held := if held == p.held then w.held else held.toList ++ w.held.filter (some · != p.held)})

end Gamelib.Blockout
