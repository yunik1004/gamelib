import Gamelib.Space.Blockout.Contact

/-! Move the solids that react to forces. One step pulls the bodies down, finds their contacts, changes the speeds at the contacts and moves
the bodies. Doors with plates open and shut after that. -/

namespace Gamelib.Blockout

variable (g : Blockout)

/-- Touched solids and all solids that can reach them. A body next to a removed solid can lose its support, so it counts too.
So does a body next to a place that a touched solid has left, because `calm` still shows the solid there.
`sunk` lists the solids that `scene` already shows at `sunken`. -/
private def Scene.active (scene : Array Scene) (sunk : List Nat) (w calm : World) : List Nat := Id.run do
  let holes := scene.filter fun c => (w.removed.contains c.index || w.open_.contains c.index != calm.open_.contains c.index) && c.solid.kind == .block
  let left := w.touched.filterMap fun i => do
    let c ← scene[i]?
    let old ← (calm.bodies[i]?).join
    let new ← (w.bodies[i]?).join
    if w.held.contains i || 0.01 < (old.frame.at_ - new.frame.at_).length then some (old.frame.at_,c.reach) else none
  let mut out := w.touched
  for c in scene do
    if let some b := (w.bodies[c.index]?).join then
      if !out.contains c.index && (left.any (fun (p,r) => (p - b.frame.at_).length < c.reach + r + 0.5) ||
          holes.any fun o => o.index != c.index && (o.now.at_ + (if sunk.contains o.index then sunken else {}) - b.frame.at_).length < c.reach + o.reach + 0.5) then out := c.index :: out
  for _ in scene do
    let more := scene.toList.filterMap fun c =>
      if out.contains c.index then none else do
        let b ← (w.bodies[c.index]?).join
        guard (out.any fun i => (scene[i]?).any fun o =>
          let d := (((w.bodies[i]?).join.map (·.frame)).getD o.now).at_ - b.frame.at_
          d.length < c.reach + o.reach + 0.5)
        return c.index
    if more.isEmpty then break
    out := out ++ more
  return out

/-- Bodies that stand on plates: pairs of a free solid and a plate. -/
private def loaded (plates : Array Scene) (w : World) (c : Scene) : List (Nat × Nat) :=
  if !(c.solid.drive matches .free ..) || w.held.contains c.index || w.removed.contains c.index then [] else
  match (w.bodies[c.index]?).join with
  | none => []
  | some b => plates.toList.filterMap fun o =>
    if o.index == c.index || w.absent o.index then none else
      let e := ((w.bodies[o.index]?).join.map (·.frame)).getD o.next
      if (c.meet {b.frame with at_ := b.frame.at_ - ⟨0,0,0.03⟩} o e {}).any fun (_,n,depth) => 0 < depth && 0.7 < n.z then some (c.index,o.index) else none

/-- The solids that a door with `pressed` names. -/
def plates (scene : Array Scene) : Array Scene :=
  let names := g.solids.toList.flatMap (·.pressed)
  if names.isEmpty then #[] else scene.filter fun c => names.contains c.solid.name

/-- Open the doors whose plates are pressed, and shut the others when nothing is in their way. -/
private def latch (scene : Array Scene) (old w : World) : World :=
  if g.solids.all (·.pressed.isEmpty) then w else
  let down := w.treads ++ w.loads.map (·.2)
  let open_ := scene.toList.filterMap fun d => if d.solid.pressed.isEmpty then none else
    let ready := d.solid.pressed.all fun n => (g.index? n).any down.contains
    let shut := d.solid.pose (g.time w)
    let caught := old.open_.contains d.index && (w.treads.contains d.index || scene.any fun c =>
      (c.solid.drive matches .free ..) && !w.held.contains c.index && !w.removed.contains c.index &&
        ((w.bodies[c.index]?).join.any fun b => (c.meet b.frame d shut {}).any fun (_,_,depth) => 0 < depth))
    if ready || caught then some d.index else none
  {w with open_,treads := []}

/-! ## One step -/

/-- What the parts of one step share. -/
private structure Step where
  g : Blockout
  /-- The world at the beginning of the step, after `settle`. -/
  w : World
  /-- The solids that this step computes. -/
  active : Array Scene
  /-- The solids that a body can touch. -/
  firm : Array Scene

private abbrev Bodies := Array (Option Body)

/-- The way of the gravity in one step, as a velocity. -/
private def Step.fall (x : Step) : Vec := ⟨0,0,x.g.gravity*x.g.tick⟩

/-- Pull the bodies down, let the springs of the hinges act and return the free bodies whose period begins again. The second result lists these. -/
private def Step.pull (x : Step) (bodies : Bodies) : Bodies × List Nat := Id.run do
  let dt := x.g.tick
  let t := x.g.time x.w
  let mut bodies := bodies
  let mut back := []
  for c in x.active do
    if let some b := (bodies[c.index]?).join then
      match c.solid.drive with
      | .free _ every phase v =>
        let k (t : Float) := ((t+phase)/every).floor
        if k t != k (t-dt) && 0 < x.w.steps then
          bodies := bodies.set! c.index (some {frame := c.solid.start,velocity := v})
          back := c.index :: back
        else bodies := bodies.set! c.index (some {b with velocity := b.velocity - x.fall})
      | .hinge m axis _ spring =>
        let a := axis.unit
        bodies := bodies.set! c.index (some {b with
          spin := (b.spin - a.scale (spring*b.tilt*dt/c.solid.resistance m a)).scale 0.98})
      | _ => pure ()
  return (bodies,back)

/-- A free body that enters a portal leaves the other one at once. -/
private def Step.transfer (x : Step) (scene : Array Scene) (bodies : Bodies) : Bodies := Id.run do
  let gates := portals scene x.w
  if gates.isEmpty then return bodies
  let mut bodies := bodies
  for c in x.active do
    if let (.free ..,some b) := (c.solid.drive,(bodies[c.index]?).join) then
      if !x.w.held.contains c.index then
        let wide (f : Frame) (n : Vec) : Float := c.solid.shape.probes.foldl (fun m (q,r) => max m ((f.dir q).dot n + r)) 0
        if let some (a,o) := gates.find? fun (a,_) => a.enters b.frame.at_ (b.velocity.scale x.g.tick) (wide b.frame) then
          let turn := a.next.through o.next
          let f := {b.frame with ex := turn b.frame.ex,ey := turn b.frame.ey,ez := turn b.frame.ez}
          bodies := bodies.set! c.index (some {b with
            frame := {f with at_ := o.leaves (wide f)},velocity := turn b.velocity,spin := turn b.spin})
  return bodies

/-- The velocity of a body relative to a solid without the last pull of the gravity, which a support takes away. -/
private def Step.closing (x : Step) (bodies : Bodies) (b : Body) (o : Scene) : Vec :=
  b.velocity - match (bodies[o.index]?).join with
    | some r => if o.solid.drive matches .free .. then r.speedAt b.frame.at_ else r.speedAt b.frame.at_ - x.fall
    | none => o.surface x.g bodies b.frame.at_ - x.fall

/-- One contact of a free body with the solid `other`. `rival` is the number of the other solid if it reacts to forces too. The normal points to the body. -/
private structure Contact where
  body : Nat
  rival : Option Nat
  other : Scene
  at_ : Vec
  normal : Vec
  depth : Float

/-- The contacts of one step. -/
private structure Contacts where
  all : Array Contact := #[]
  /-- Pairs of a body and a guided solid that crosses the body within the step. -/
  swept : List (Nat × Nat) := []
  /-- Pairs of a body and a guided solid that is deep in the body. It does not push. -/
  inside : List (Nat × Nat) := []

/-- Find the contacts of the free bodies, once per step. -/
private def Step.contacts (x : Step) (bodies : Bodies) : Contacts := Id.run do
  let {g,w,active,firm} := x
  let mut out : Array Contact := #[]
  let mut swept : List (Nat × Nat) := []
  let mut inside : List (Nat × Nat) := []
  for c in active do
    if (c.solid.drive matches .free ..) && !w.held.contains c.index then
      if let some b := (bodies[c.index]?).join then
        let mut found : Array ((Option Nat × Scene) × Vec × Vec × Float) := #[]
        for o in firm do
          let rival := (bodies[o.index]?).join
          -- Two free bodies meet once.
          if o.index != c.index && !((o.solid.drive matches .free ..) && active.any (·.index == o.index) &&
              (o.solid.shape.rank < c.solid.shape.rank || o.solid.shape.rank == c.solid.shape.rank && o.index < c.index)) then
            let move := x.closing bodies b o
            -- A guided solid counts at the start of the step, as the body does. Then look for a meeting during the step.
            let still := c.meet b.frame o ((rival.map (·.frame)).getD (if o.guided then o.now else o.next)) move
            -- A guided solid that pressed deep into the body does not push it until it has left the body.
            let fast := (o.surface g w.bodies b.frame.at_).length + (b.velocity + x.fall).length + b.spin.length*c.reach
            let old := w.inside.contains (c.index,o.index)
            let deep := o.guided && still.any fun (_,_,depth) => 0.1 + fast*g.tick < depth || old && 0 < depth
            if deep then inside := (c.index,o.index) :: inside
            let still := if deep then #[] else still
            let crossed := if !o.guided || deep || !still.isEmpty then #[] else Scene.sweep g (g.time w) c b.frame o move
            if !crossed.isEmpty then swept := (c.index,o.index) :: swept
            for (p,n,depth) in still ++ crossed do
              found := found.push ((rival.map fun _ => o.index,o),p,n,depth)
        -- A moving solid cannot press a body into a still one. The body then stays inside the moving one.
        let fixed := found.filterMap fun ((_,o),_,n,_) => if o.solid.drive matches .still then some n else none
        found := found.filter fun ((_,o),_,n,depth) => !(o.guided && (0.02 < depth || swept.contains (c.index,o.index)) && fixed.any (·.dot n < -0.5))
        out := out ++ (c.solid.shape.level found).map fun ((rival,o),p,n,depth) => ⟨c.index,rival,o,p,n,depth⟩
  return ⟨out,swept,inside⟩

/-- A thrown solid removes enemies and breaks walls. Return the removed solids and the cracked ones. -/
private def Step.smash (x : Step) (scene : Array Scene) (bodies : Bodies) (l : Array Contact) : List Nat × List (Nat × Nat) := Id.run do
  let {g,w,..} := x
  let mut removed := w.removed
  let mut cracked := w.cracked
  let hits := l.toList.flatMap fun a =>
    (a.body,a.other,a.normal) :: ((a.rival.bind fun _ => scene[a.body]?).map fun c => (a.other.index,c,-a.normal)).toList
  for (i,o,n) in hits do
    if (g.solids[i]?).any (·.toss.isSome) && ((bodies[i]?).join.any fun b => b.velocity.dot n < -3) then
      if o.solid.hurts && 0 < o.solid.launch && !removed.contains o.index then removed := g.remove removed [o.index]
      if o.solid.breaks.isSome && !cracked.any (fun (k,at_) => k == o.index && at_ ≤ w.steps+1) then
        cracked := (o.index,w.steps+1) :: cracked.filter (·.1 != o.index)
  return (removed,cracked)

/-- Change the speeds of the bodies at their contacts. The second result holds the impulses along the normal and sideways. Each contact keeps its total
impulse, so later passes can take back a part of it. The order changes in every other pass and step, so that no side of a body has an advantage. -/
private def Step.solve (x : Step) (bodies : Bodies) (l : Array Contact) (swept : List (Nat × Nat)) : Bodies × Array (Float × Vec) := Id.run do
  let {g,w,..} := x
  let mut bodies := bodies
  let speedAt (bodies : Bodies) (a : Contact) : Vec :=
    let under := match a.rival.bind fun j => (bodies[j]?).join with
      | some r => r.speedAt a.at_
      | none => a.other.surface g bodies a.at_
    ((bodies[a.body]?).join.map fun b => b.speedAt a.at_ - under).getD {}
  -- A hard contact bounces with a quarter of its speed. A body may still close a small gap.
  let bounce := l.map fun a =>
    let vn := (speedAt bodies a).dot a.normal
    if vn < -2 then -vn/4 else if swept.contains (a.body,a.other.index) then 0 else min 0 (a.depth/g.tick)
  let mut total : Array (Float × Vec) := l.map fun _ => (0,{})
  -- The answer of each contact to an impulse along its normal does not change during the passes.
  let answer (a : Contact) (n : Vec) : Float :=
    (match g.solids[a.body]?,(bodies[a.body]?).join with | some s,some b => s.ease b a.at_ n | _,_ => 0) +
    ((a.rival.bind fun j => (bodies[j]?).join).map fun r => a.other.solid.ease r a.at_ n).getD 0
  let along := l.map fun a => answer a a.normal
  -- Start from the impulses of the last step at the same places.
  for h : k in [0:l.size] do
    let a := l[k]
    if let some (_,_,_,jn,side) := w.pushes.find? fun (i,o,q,_) => i == a.body && o == a.other.index && (a.at_-q).length < 0.02 then
      if let (some s,some b) := (g.solids[a.body]?,(bodies[a.body]?).join) then
        let j := a.normal.scale jn + side
        total := total.set! k (jn,side)
        bodies := bodies.set! a.body (some (s.push b a.at_ j))
        if let some k := a.rival then
          if let some r := (bodies[k]?).join then bodies := bodies.set! k (some (a.other.solid.push r a.at_ (-j)))
  -- Bodies that touch each other, also over other bodies, form a group. Solve each group on its own.
  let mut group := Array.range g.solids.size
  for a in l do
    if let some j := a.rival then
      let (p,q) := (group.getD a.body a.body,group.getD j j)
      if p != q then group := group.map fun x => if x == q then p else x
  let members := l.zipIdx.foldl (init := Array.replicate g.solids.size #[]) fun m (a,k) => m.modify (group.getD a.body a.body) (·.push k)
  for these in members do
    let mut change : Float := 1
    for pass in [0:200] do
      -- Stop when a whole pass changes no speed by more than this.
      if change < 0.0005 then break
      change := 0
      for m in [0:these.size] do
        let k := these.getD (if (pass+w.steps) % 2 = 0 then m else these.size-1-m) 0
        let some a := l[k]? | continue
        let some s := g.solids[a.body]? | continue
        let some b := (bodies[a.body]?).join | continue
        let rival := a.rival.bind fun j => (bodies[j]?).join
        let inv := along.getD k 1
        let v := speedAt bodies a
        let (jn,side) := total.getD k (0,{})
        let jn' := max 0 (jn + (bounce.getD k 0 - v.dot a.normal) / inv)
        let slip := v - a.normal.scale (v.dot a.normal)
        let speed := slip.length
        let want := if speed < 1e-6 then side else side - slip.scale (1 / answer a (slip.scale (1/speed)))
        -- Two free bodies use the smaller grip, so their order does not matter.
        let grip := if a.other.solid.drive matches .free .. then min s.grip a.other.solid.grip else a.other.solid.grip
        let most := 0.6*grip*jn'
        let side' := if want.length ≤ most then want else want.unit.scale most
        let j := a.normal.scale (jn'-jn) + (side' - side)
        total := total.set! k (jn',side')
        change := max change (j.length * inv)
        bodies := bodies.set! a.body (some (s.push b a.at_ j))
        if let (some k,some r) := (a.rival,rival) then bodies := bodies.set! k (some (a.other.solid.push r a.at_ (-j)))
  return (bodies,total)

/-- The part of the step after which a fast body stops at a new contact, and the way that it then moves with a guided solid. `after` gives the frame of the body
after a part of the step. -/
private def Step.halt (x : Step) (bodies : Bodies) (l : Contacts) (c : Scene) (b : Body) (after : Float → Frame) (free far : Float) : Float × Vec :=
  let {g,firm,..} := x
  let dt := g.tick
  let others := firm.filterMap fun o => if o.index == c.index || (l.swept ++ l.inside).contains (c.index,o.index) then none else
    let e := ((bodies[o.index]?).join.map (·.frame)).getD (if o.guided then o.now else o.next)
    if c.reach + o.reach + (b.velocity.scale dt).length + (o.next.at_ - o.now.at_).length < (e.at_ - b.frame.at_).length then none else
      let move := x.closing bodies b o
      some (o,e,move,(c.meet b.frame o e move).foldl (init := none) fun m (_,_,depth) =>
        if depth ≤ 0 then m else some (max (m.getD 0) (depth + max 0.005 (min (free - depth) (o.solid.shape.thin/2)))))
  let parts := parts (far/free) 1000
  -- Stop at a new contact, and before a contact becomes much deeper. A movement along a surface goes on. A body
  -- always moves one part, so the next step can find a second contact with the same solid.
  let part := (List.range' 1 parts).findSome? fun k =>
    let f := after (k.toFloat/parts.toFloat)
    let all := others.flatMap fun (o,e,move,most) =>
      -- A guided solid moves for the same part of the step.
      let e := if o.guided then o.solid.pose (g.time x.w + dt*k.toFloat/parts.toFloat) else e
      (c.meet f o e move).map fun (p,n,depth) => ((most,if o.guided then o.surface g bodies p else {}),p,n,depth)
    (c.solid.shape.level all).findSome? fun ((most,under),p,n,depth) =>
      if most.getD 0 < depth && (b.velocity + b.spin.cross (p - f.at_) - under).dot n*dt < -0.02 then some (if most.isSome && 1 < k then k-1 else k,under) else none
  match part with
  | some (k,under) => let share := k.toFloat/parts.toFloat; (share,under.scale (dt*(1-share)))
  | none => (1,{})

/-- The movement that takes a body out of most of its overlaps. `apart` holds the contacts that count. -/
private def Contacts.shift (l : Contacts) (apart : Array Contact) (c : Scene) : Vec :=
  apart.foldl (init := ({} : Vec)) fun s a =>
    let mine := a.body == c.index
    let its := a.rival == some c.index
    -- Of two free bodies the upper one moves. Bodies side by side share the movement.
    let (part,n) : Float × Vec := if !(a.other.solid.drive matches .free ..) then (if mine then 1 else 0,a.normal)
      else if a.normal.z.abs < 0.5 then (0.5,if mine then a.normal else -a.normal)
      else if a.normal.z < (0 : Float) then (if its then 1 else 0,-a.normal) else (if mine then 1 else 0,a.normal)
    if !mine && !its then s else
      -- A solid that crosses the body in one step takes it along the whole way.
      let crossed := l.swept.contains (a.body,a.other.index)
      let part := if crossed then part else part*0.6
      let more := part*(if crossed then a.depth else max 0 (a.depth-0.005)) - s.dot n
      if (0 < more || crossed) && 0 < part then s + n.scale more else s

/-- The part of `shift` that a body in frame `f` can move before it goes deeper into a still solid. So a shift does not move a body through a floor. -/
private def Step.clear (x : Step) (c : Scene) (f : Frame) (shift : Vec) (free : Float) : Vec :=
  let steps := parts (shift.length/free) 1000
  if steps = 0 then shift else
  let calm := x.firm.filter fun o => (o.solid.drive matches .still) && (o.next.at_ - f.at_).length < c.reach + o.reach + shift.length
  let deep (f : Frame) (o : Scene) := (c.meet f o o.next {}).foldl (fun m (_,n,depth) => if n.dot shift < 0 then max m depth else m) 0
  let most := calm.map (deep f)
  let go (k : Nat) := {f with at_ := f.at_ + shift.scale (k.toFloat/steps.toFloat)}
  let last := ((List.range' 1 steps).find? fun k => (calm.zip most).any fun (o,m) => max 0.02 m + 0.001 < deep (go k) o).getD (steps+1) - 1
  shift.scale (last.toFloat/steps.toFloat)

/-- Move the bodies with their new speeds, then remove most of the overlap. -/
private def Step.move (x : Step) (bodies : Bodies) (l : Contacts) : Bodies := Id.run do
  let dt := x.g.tick
  let mut bodies := bodies
  -- The deepest contact of two free bodies tells their sides. Contacts on the opposite side would lift both.
  let apart := l.all.filter fun a => !(a.other.solid.drive matches .free ..) ||
    l.all.all fun d => !(d.body == a.body && d.other.index == a.other.index && a.depth < d.depth && a.normal.dot d.normal < -0.5)
  for c in x.active do
    if let some b := (bodies[c.index]?).join then
      let b := c.solid.tame b
      match c.solid.drive with
      | .free _ _ _ start =>
        let rate := b.spin.length
        let way := b.velocity.scale dt
        -- A body can move this far without a check, because its center then stays outside of the solid.
        let free := max 0.02 (min 0.1 (c.solid.shape.thin/2))
        -- The frame after a part of the step, with the same part of the turn.
        let after (share : Float) : Frame :=
          let f := {b.frame with at_ := b.frame.at_ + way.scale share}
          if rate < 1e-6 then f else (f.turn f.at_ b.spin (Angle.degrees (share*rate*dt))).tidy
        let far := way.length + rate*c.reach*dt
        -- After a stop at a guided solid the body moves with it for the rest of the step.
        let (share,carry) := if far ≤ free then (1,{}) else x.halt bodies l c b after free far
        let f := after share
        -- The gravity acts only during the part of the step that the body moves. Otherwise a stop would add energy.
        let b := {b with velocity := b.velocity + Vec.up.scale (x.g.gravity*dt*(1-share))}
        let shift := x.clear c f (l.shift apart c + carry) free
        let f := {f with at_ := f.at_ + shift}
        bodies := bodies.set! c.index (some (if c.solid.pen.any (!·.holds f.at_) then c.solid.tame {frame := c.solid.start,velocity := start} else {b with frame := f}))
      | .hinge _ axis limit _ =>
        let a := axis.unit
        let rate := b.spin.dot a
        let want := b.tilt + Angle.degrees (rate*dt)
        let tilt := if want < -limit then -limit else if limit < want then limit else want
        bodies := bodies.set! c.index (some {b with
          tilt := tilt, spin := if tilt == want then a.scale rate else {}
          frame := c.solid.start.turn c.solid.at_ axis tilt})
      | _ => pure ()
  return bodies

/-- Advance the solids that react to forces. Contacts use Coulomb friction, and each hard contact bounces with a quarter of its speed. There is no wind and no
rolling resistance, so a round solid on a flat floor rolls on without an end. `calm` gives the solids
after this step if no player touches them. Then the step computes only the touched ones and those next to a removed or a moved solid.
A fast body moves until its first contact and not through a thin solid. The check of this way includes the turn. A fast thin solid takes the bodies on its way along. -/
def stepBodies (scene : Array Scene) (w : World) (calm : Option World := none) : World := Id.run do
  let old := w
  let sunk := w.removed ++ w.open_
  let w := g.settle w
  let mut bodies := w.bodies
  if bodies.all (·.isNone) then return g.latch scene old {w with steps := w.steps+1}
  let mut touched := w.touched
  let mut active := scene
  if let some calm := calm then
    let live := if touched.isEmpty && w.removed.isEmpty && w.open_ == calm.open_ then [] else Scene.active scene sunk w calm
    if live.isEmpty then return g.latch scene old {calm with removed := w.removed,cracked := w.cracked,held := w.held,expired := w.expired,treads := w.treads}
    touched := live
    active := scene.filter fun c => live.contains c.index
    bodies := calm.bodies.mapIdx fun i b => if live.contains i then w.bodies.getD i b else b
  active := active.filter fun c => !w.absent c.index
  let x : Step := {g,w,active,firm := scene.filter fun o => o.solid.kind == .block && !w.absent o.index && !w.held.contains o.index}
  let (pulled,back) := x.pull bodies
  touched := touched.filter (!back.contains ·)
  bodies := x.transfer scene pulled
  let l := x.contacts bodies
  let (removed,cracked) := x.smash scene bodies l.all
  let (solved,total) := x.solve bodies l.all l.swept
  bodies := x.move solved l
  let pushes := l.all.zipWith (bs := total) fun a (jn,side) => (a.body,a.other.index,a.at_,jn,side)
  let w := {w with steps := w.steps+1,bodies,touched,removed,cracked,pushes,inside := l.inside,expired := g.lost w.removed removed [] ++ w.expired}
  let plates := g.plates scene
  if plates.isEmpty then return w
  let rest := (calm.map fun calm => calm.loads.filter fun (i,_) => !active.any (·.index == i)).getD []
  return g.latch scene old {w with loads := active.toList.flatMap (loaded plates w) ++ rest}

end Gamelib.Blockout
