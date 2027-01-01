import Gamelib.World.Meet

/-! How bodies move in one tick. This is the only place that moves them. Forces change the speeds, contacts stop them with Coulomb friction, and legs carry a walking body over steps and slopes.

Limits: contacts are solved in a fixed number of passes, so a high stack gives way a little. A fast body stops at the first thing in the way of its center. A fixed thing that moves very fast can
pass through a thin body. A load changes the mass of its carrier and pulls at its place,
but the resistance of the carrier to turns grows only with the whole mass. -/

namespace Gamelib.World
open Blockout (Vec Frame Shape)
open Angle (radians)

/-- The volume of a shape in cubic meters. Land counts as one. -/
def volume : Shape → Float
  | .box s => s.x*s.y*s.z
  | .cylinder r h => 3.141592653589793*r*r*h
  | .capsule r h => 3.141592653589793*r*r*(max 0 (h - 2*r) + 4*r/3)
  | .ball r => 4.1887902047863905*r*r*r
  | .hills .. => 1

/-- Fill in the values that the laws need: the size of the body and its resistance to turns. -/
def Thing.ready (t : Thing) : Thing :=
  let all := t.parts.foldl (fun m p => m + volume p.shape) 0
  let i := t.parts.foldl (init := ({} : Vec)) fun s p =>
    let k := volume p.shape/max 1e-9 all
    let i := p.shape.inertia
    let d := p.frame.at_
    let turned (e : Vec) : Float := let u := p.frame.dirLocal e; i.x*u.x*u.x + i.y*u.y*u.y + i.z*u.z*u.z
    s + Vec.scale ⟨turned ⟨1,0,0⟩ + d.y*d.y + d.z*d.z,turned ⟨0,1,0⟩ + d.x*d.x + d.z*d.z,turned ⟨0,0,1⟩ + d.x*d.x + d.y*d.y⟩ k
  let t := {t with size := 0}
  {t with size := t.reach, inertia := ⟨max 1e-6 i.x,max 1e-6 i.y,max 1e-6 i.z⟩, start := t.frame}

/-- The place of a fixed thing at a time. -/
def Thing.pose (t : Thing) (time : Float) : Frame :=
  let f := t.start
  match t.drive with
  | .still => t.frame
  | .turn axis rate pivot phase => f.turn (f.at_+pivot) axis (rate*time + phase)
  | .swing axis angle period pivot phase => f.turn (f.at_+pivot) axis (angle*(radians (360*(time/period) + phase)).sin)
  | .path stops period phase =>
    let u := (time + phase)/period
    let k := (u - u.floor)*stops.size.real
    let i := k.floor.toUInt64.toNat
    let a := stops.getD (i % max 1 stops.size) {}
    let b := stops.getD ((i+1) % max 1 stops.size) {}
    {f with at_ := f.at_ + a + (b-a).scale (k - k.floor)}

/-- The velocity of a point of the world that moves with the thing. -/
@[inline] def Thing.speedAt (t : Thing) (p : Vec) : Vec := t.velocity + t.spin.cross (p - t.frame.at_)

/-- The speed of a fixed thing during a tick. -/
private def Thing.driven (t : Thing) (now tick : Float) : Thing := match t.drive with
  | .still => t
  | d =>
    let f := t.pose now
    let g := t.pose (now+tick)
    let spin := match d with
      | .turn axis rate .. => axis.unit.scale (radians rate)
      | .swing axis angle period _ phase => axis.unit.scale (radians angle*(radians (360*(now/period) + phase)).cos*6.283185307179586/period)
      | _ => {}
    {t with frame := f,velocity := (g.at_ - f.at_).scale (1/tick),spin}

/-- The change of the spin from the angular impulse `t`. -/
@[inline] def Thing.twist (b : Thing) (t : Vec) : Vec :=
  if b.upright || b.mass ≤ 0 then {} else
    let f := b.frame
    f.ex.scale (t.dot f.ex/(b.mass*b.inertia.x)) + f.ey.scale (t.dot f.ey/(b.mass*b.inertia.y)) + f.ez.scale (t.dot f.ez/(b.mass*b.inertia.z))

/-- Apply the impulse `j`, in newton seconds, at a place. -/
def Thing.struck (b : Thing) (p j : Vec) : Thing :=
  if b.mass ≤ 0 then b else {b with velocity := b.velocity + j.scale (1/b.mass),spin := b.spin + b.twist ((p - b.frame.at_).cross j)}

private def Thing.ease (b : Thing) (p n : Vec) : Float :=
  if b.mass ≤ 0 then 0 else 1/b.mass + ((b.twist ((p - b.frame.at_).cross n)).cross (p - b.frame.at_)).dot n

/-- The thing that carries `i` in the end, over all things that it is fixed to. -/
def root (things : Array Thing) (i : Id) : Id := go 16 i where
  go : Nat → Id → Id
    | 0,i => i
    | n+1,i => match (things[i]?).bind (·.on) with
      | some (j,_) => go n j
      | none => i

private structure Contact where
  a : Id
  b : Id
  /-- The bodies that take the impulses. -/
  ra : Id
  rb : Id
  p : Vec
  n : Vec
  depth : Float
  grip : Float
  bounce : Float
  belt : Vec
  solid : Bool
  pa : Nat
  pb : Nat

/-- All contacts of the bodies that forces move, and of what is fixed to them. -/
private def contacts (things : Array Thing) (roots : Array Id) : Array Contact := Id.run do
  let mut out := #[]
  let moves : Array Bool := roots.map fun r => decide (0 < (things.getD r default).mass)
  for h : i in [0:things.size] do
    let a := things[i]
    let ra := roots.getD i i
    if a.gone || !moves.getD i false || a.parts.isEmpty then continue
    for h' : j in [0:things.size] do
      let b := things[j]
      let rb := roots.getD j j
      -- Two bodies that forces move meet once.
      if b.gone || b.parts.isEmpty || ra == rb || (moves.getD j false && j < i) then continue
      let d := a.frame.at_ - b.frame.at_
      let far := a.size + b.size + 0.02
      if far*far < d.dot d then continue
      if !a.ties.isEmpty && 0 < a.tie j "through" || !b.ties.isEmpty && 0 < b.tie i "through" then continue
      for h : ka in [0:a.parts.size] do
        let pa := a.parts[ka]
        let f := pa.place a
        for h' : kb in [0:b.parts.size] do
          let pb := b.parts[kb]
          let g := pb.place b
          for (p,n,depth) in meet pa.shape f pb.shape g (a.velocity - b.velocity) do
            out := out.push ⟨i,j,ra,rb,p,n,depth,min pa.grip pb.grip,max pa.bounce pb.bounce*pa.damp*pb.damp,g.dir pb.belt - f.dir pa.belt,a.solid && b.solid,ka,kb⟩
  return out

/-- Change the speeds at the contacts. The second result holds the impulse and the speed of the approach of each contact. -/
private def solve (things : Array Thing) (l : Array Contact) (tick : Float) (pull : Vec → Vec) : Array Thing × Array (Float × Float) := Id.run do
  let mut things := things
  let closing (things : Array Thing) (c : Contact) : Vec :=
    (things.getD c.ra default).speedAt c.p - (things.getD c.rb default).speedAt c.p - c.belt
  let first := l.map fun c => (closing things c).dot c.n
  let goal := l.mapIdx fun k c =>
    -- The speed at the surface itself. A body that is already in the ground fell a little too far, and without this a ball would bounce forever.
    let v := first.getD k 0
    let v := (max 0 (v*v - 2*max 0 (-(pull c.p).dot c.n)*max 0 c.depth)).sqrt * (if v < 0 then -1 else 1)
    if v < -1 then -c.bounce*v else min 0 (c.depth/tick)
  let ease (things : Array Thing) (c : Contact) (n : Vec) : Float := max 1e-12 ((things.getD c.ra default).ease c.p n + (things.getD c.rb default).ease c.p n)
  let along := l.map fun c => ease things c c.n
  let mut total : Array (Float × Vec) := l.map fun _ => (0,{})
  let mut change : Float := 1
  for pass in [0:30] do
    if change < 0.001 then break
    change := 0
    for m in [0:l.size] do
      let k := if pass % 2 = 0 then m else l.size-1-m
      let some c := l[k]? | continue
      if !c.solid then continue
      let inv := along.getD k 1
      let v := closing things c
      let (jn,side) := total.getD k (0,{})
      let jn' := max 0 (jn + (goal.getD k 0 - v.dot c.n)/inv)
      let slip := v - c.n.scale (v.dot c.n)
      let speed := slip.length
      let want := if speed < 1e-6 then side else side - slip.scale (1/ease things c (slip.scale (1/speed)))
      let most := 0.6*c.grip*jn'
      let side' := if want.length ≤ most then want else want.unit.scale most
      let j := c.n.scale (jn'-jn) + (side' - side)
      total := total.set! k (jn',side')
      change := max change (j.length*inv)
      things := (things.modify c.ra (·.struck c.p j)).modify c.rb (·.struck c.p (-j))
  return (things,total.mapIdx fun k (jn,_) => (jn,max 0 (-(first.getD k 0))))

/-- Stand on what is under the feet: the thing, its support, and the impulse on what carries it. Nobody can stand on a loose thing that has less than a tenth of their own mass, such as a ball. -/
private def stand (w : World) (i : Id) (t : Thing) (old : Option Support) : Option (Thing × Support × Vec × Float × Nat) := do
  let tall := t.stand
  let up := w.up t.frame.at_
  -- Somebody who stood a moment ago follows the ground down.
  let snap := if old.isSome then t.legs else 0
  let s ← w.ray t.frame.at_ (-up) (tall + snap) fun k =>
    let r := root w.things k
    k == i || r == i || (let m := (w.things.getD r default).mass; 0 < m && m < 0.1*t.mass) || !t.ties.isEmpty && 0 < t.tie k "through"
  let under ← w.things[s.id]?
  let carrier := w.things.getD (root w.things s.id) under
  let v := carrier.speedAt s.at_
  let steep := s.normal.dot up
  guard (steep ≥ (radians (w.stat i "slope" 50)).cos)
  -- A jump leaves the ground, and so does a body with the stat `loose`, such as one that climbs.
  let slip := t.velocity - v
  let rise := slip.dot up
  guard (rise ≤ (if old.isSome && w.stat i "loose" ≤ 0 then 2 else 0.01) + max 0 (-(level up slip).dot s.normal)/steep)
  let slow := max 0 (-rise)
  let belt := ((under.parts[s.part]?).map fun p => (p.place under).dir p.belt).getD {}
  some ({t with frame := {t.frame with at_ := s.at_ + up.scale tall},velocity := t.velocity - up.scale rise},⟨s.id,s.normal,v + belt⟩,s.at_,slow,s.part)

/-- Move all bodies for one tick. `forces` holds the force and the torque on each thing. -/
def move (w : World) (forces : Array (Vec × Vec)) : World := Id.run do
  let dt := w.tick
  let now := w.time
  let own := w
  let roots := (Array.range w.things.size).map (root w.things)
  -- A load adds its mass to the carrier and pulls at its own place.
  let (loaded,forces) := Id.run do
    let mut things := w.things
    let mut forces := forces
    for h : i in [0:w.things.size] do
      let t := w.things[i]
      let r := roots.getD i i
      if t.gone || r == i || t.mass ≤ 0 || (w.things.getD r default).mass ≤ 0 then continue
      things := things.modify r fun u => {u with mass := u.mass + t.mass}
      forces := forces.modify r fun (f,q) => (f,q + (t.frame.at_ - (w.things.getD r default).frame.at_).cross ((w.pull t.frame.at_).scale (t.mass*w.stat i "weight" 1)))
    return (things,forces)
  let w := {w with things := loaded}
  let mut things := w.things.mapIdx fun i t => if t.gone || t.on.isSome then t else if t.mass ≤ 0 then t.driven now dt else
    let (f,torque) := forces.getD i ({},{})
    let k := dt*w.pace i
    {t with velocity := t.velocity + (f.scale (1/t.mass) + (w.pull t.frame.at_).scale (w.stat i "weight" 1)).scale k,spin := t.spin + t.twist (torque.scale k)}
  let l := contacts things roots
  let (solved,force) := solve things l dt w.pull
  things := solved
  -- The way out of overlaps.
  let mut out : Array Vec := Array.replicate things.size {}
  for c in l do
    if c.solid && 0.005 < c.depth then
      let (ma,mb) := ((things.getD c.ra default).mass,(things.getD c.rb default).mass)
      -- Of two bodies the upper one moves, so a load does not press the lower one into the ground. Bodies side by side share the way.
      let steep := c.n.dot (w.up c.p)
      let share : Float := if mb ≤ 0 || 0.5 < steep then 1 else if steep < -0.5 then 0 else mb/(ma+mb)
      let way (o : Vec) (n : Vec) (part : Float) : Vec := let more := 0.6*part*(c.depth-0.005) - o.dot n; if 0 < more then o + n.scale more else o
      if 0 < share then out := out.modify c.ra (way · c.n share)
      if share < 1 then out := out.modify c.rb (way · (-c.n) (1-share))
  let before : World := {w with things}
  for i in [0:before.things.size] do
    let t : Thing := before.things.getD i default
    if t.gone || t.on.isSome then continue
    if t.mass ≤ 0 then
      if t.drive != .still then things := things.set! i {t with frame := t.pose (now+dt)}
      continue
    let k := dt*w.pace i
    let way := t.velocity.scale k
    let far : Float := way.length
    let thin : Float := t.parts.foldl (fun m p => min m p.shape.thin) 1e9
    -- A fast body stops before the first thing in its way. Of two moving bodies only the movement toward each other counts.
    let way := if t.parts.isEmpty || !t.solid || far ≤ thin/2 then way else
      let moving (j : Id) : Bool := (before.things.getD (roots.getD j j) default).velocity != {}
      let own (j : Id) : Bool := j == i || roots.getD j j == i || !t.ties.isEmpty && 0 < t.tie j "through"
      let stopped (way : Vec) (s : Option Sight) (length : Float) : Vec := match s with
        | some s => way.scale (min 1 ((max 0 (s.way - thin*0.45))/length))
        | none => way
      let way := stopped way (before.ray t.frame.at_ (way.scale (1/far)) (far + thin/2) fun j => own j || moving j) far
      match before.ray t.frame.at_ (way.unitOr Vec.up 1e-9) (way.length + thin/2) fun j => own j || !moving j with
      | none => way
      | some s =>
        let closing := way - (before.things.getD (roots.getD s.id s.id) default).velocity.scale k
        let length := closing.length
        if length ≤ thin/2 then way else stopped way (before.ray t.frame.at_ (closing.scale (1/length)) (length + thin/2) fun j => j != s.id) length
    let f := {t.frame with at_ := t.frame.at_ + way + out.getD i {}}
    let rate := t.spin.length
    let f := if t.upright then
        -- An upright body turns with the direction up, and keeps its heading.
        if w.wells.isEmpty then f else let up := w.up f.at_; let e := (level up f.ex).unit; ⟨f.at_,e,up.cross e,up⟩
      else if rate < 1e-6 then f else (f.turn f.at_ t.spin (Angle.degrees (rate*k))).tidy
    things := things.set! i {t with frame := f,support := none}
  -- Walking bodies stand on the ground, and the ground feels their weight.
  let mut touches : Array Touch := #[]
  for h : i in [0:w.things.size] do
    let some t := things[i]? | continue
    if t.gone || t.on.isSome || t.legs ≤ 0 || t.mass ≤ 0 then continue
    if let some (t',s,p,slow,part) := stand {w with things} i t w.things[i].support then
      let up := w.up t.frame.at_
      let j := t.mass*(slow + (w.pull p).length*w.stat i "weight" 1*dt)
      things := (things.set! i {t' with support := some s}).modify (root things s.on) (·.struck p (up.scale (-j)))
      touches := touches.push ⟨i,s.on,p,s.normal,j,slow,0,part⟩
  -- What is fixed to another thing follows it.
  for _ in [0:3] do
    for h : i in [0:w.things.size] do
      let some t := things[i]? | continue
      if let some (j,f) := t.on then
        if let some p := things[j]? then
          let g : Frame := ⟨p.frame.toWorld f.at_,p.frame.dir f.ex,p.frame.dir f.ey,p.frame.dir f.ez⟩
          things := things.set! i {t with frame := g,velocity := p.speedAt g.at_,spin := p.spin,support := some ⟨j,p.frame.ez,p.speedAt g.at_⟩}
  for h : k in [0:l.size] do
    let c := l[k]
    let (j,v) := force.getD k (0,0)
    -- A contact that stopped a body counts, also if a small gap is left.
    if c.depth ≤ 0 && j ≤ 0 then continue
    match touches.findIdx? fun t => t.a == c.a && t.b == c.b with
    | some m => touches := touches.modify m fun t => {t with force := t.force + j,speed := max t.speed v}
    | none => touches := touches.push ⟨c.a,c.b,c.p,c.n,j,v,c.pa,c.pb⟩
    -- A body without legs rests on what is below it.
    let steep := c.n.dot (w.up c.p)
    if c.solid && 0.5 < steep then
      things := things.modify c.a fun t => if t.support.isSome || 0 < t.legs then t else {t with support := some ⟨c.b,c.n,(before.things.getD c.rb default).speedAt c.p + c.belt⟩}
    else if c.solid && steep < -0.5 then
      things := things.modify c.b fun t => if t.support.isSome || 0 < t.legs || t.mass ≤ 0 || t.on.isSome then t else {t with support := some ⟨c.a,-c.n,(before.things.getD c.ra default).speedAt c.p⟩}
  return {w with things := things.mapIdx fun i t => {t with mass := (own.things.getD i t).mass},touches}

end Gamelib.World
