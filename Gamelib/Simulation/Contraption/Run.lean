import Gamelib.Simulation.Contraption.Tick

/-! Start a machine, give it the orders of its plan and judge the mission. -/

namespace Gamelib.Contraption

/-- How to run a machine. -/
structure Watch where
  /-- The length of a tick in seconds. `Bench.steady` compares two lengths. -/
  tick : Float := 1/120
  /-- Follow the pieces that fell off. Without this they disappear, because they cannot change the mission. -/
  debris : Bool := false
  /-- Keep a view after each number of ticks. Zero keeps none. -/
  film : Nat := 0
  deriving Repr, Inhabited

/-- The result of one start. -/
structure Report where
  won : Bool
  view : View
  /-- The nearest state to the goal, by the measure of the mission. -/
  near : Float
  /-- The greatest use of a fixed joint, where one means that it breaks, and the greatest acceleration of the cargo. -/
  peak : Float
  felt : Float
  events : List (Float × Event)
  /-- The energy that came from nowhere in joules. A sound run has zero or less, because friction takes energy. The tick allows a small error. -/
  surplus : Float
  work : Float
  /-- What the tanks hold at the end. -/
  fill : List (String × Float)
  film : Array View := #[]
  deriving Inhabited

namespace State

/-- The machine at rest on its place. -/
def begin_ (m : Machine) (start : Vec) (plan : Plan := {}) : State :=
  let n := m.pieces.size
  let fill : FloatArray := ⟨m.pieces.map fun p => (p.kind.tank.map (·.2)).getD 0⟩
  let whole := Array.replicate m.welds.size true
  let held := Array.replicate m.movers.size true
  let all : Body := {(default : Body) with parts := Array.range n,welds := Array.range m.welds.size,com := {},at_ := start}
  let keys := m.pieces.foldl (fun k p => max k (p.key+1)) 1
  {bodies := split m fill whole all,turns := zeros n,fill,whole,held,tanks := feeds m whole held,bends := zeros m.movers.size,levels := zeros keys,gain := plan.gain,calm := plan.calm}

/-- Build the bodies again after joints went. `debris` keeps the pieces without the cargo. -/
def regroup (m : Machine) (w : World) (debris : Bool) (changed : Array Nat) (s : State) : State := Id.run do
  let mut bodies : Array Body := #[]
  for i in [0:s.bodies.size] do
    if changed.contains i then bodies := bodies ++ split m s.fill s.whole s.bodies[i]! else bodies := bodies.push s.bodies[i]!
  let owner (part : Nat) : Nat := (bodies.findIdx? (·.parts.contains part)).getD 0
  let links := (Array.range m.movers.size).filterMap fun k => if s.held[k]! then some (owner m.movers[k]!.a,owner m.movers[k]!.b) else none
  let main := ((groups bodies.size (Array.range bodies.size) links).find? (·.contains (owner m.cargo))).getD #[]
  let marked := bodies.mapIdx fun i b => {b with main := main.contains i}
  let next := {s with bodies := marked,tanks := feeds m s.whole s.held}
  if debris || marked.all (·.main) then return next
  -- The springs between lost pieces go with them.
  let held := s.held.mapIdx fun k h => h && main.contains (owner m.movers[k]!.a)
  let kept := {next with bodies := marked.filter (·.main),held,tanks := feeds m s.whole held}
  return {kept with lost := s.lost+energy m w next-energy m w kept}

/-- Open the joints of the parts whose key is on, and push both halves apart. -/
def release (m : Machine) (w : World) (debris : Bool) (s : State) : State := Id.run do
  let on (f : Option Nat) : Bool := f.any fun i => let k := m.pieces[i]!.key; k < s.levels.size && 0.5 < s.levels.get! k
  let mut s := s
  let welds := (Array.range m.welds.size).filter fun j => s.whole[j]! && on m.welds[j]!.frees
  let movers := (Array.range m.movers.size).filter fun j => s.held[j]! && on m.movers[j]!.frees
  if welds.isEmpty && movers.isEmpty then return s
  let changed := welds.map fun j => s.bodyOf m.welds[j]!.a
  let mut events := s.events
  for j in welds do
    s := {s with whole := s.whole.set! j false}
    events := events.push (s.time,.opened m.welds[j]!.a m.welds[j]!.b)
  for j in movers do
    s := {s with held := s.held.set! j false}
    events := events.push (s.time,.opened m.movers[j]!.a m.movers[j]!.b)
  s := regroup m w true changed {s with events}
  let start := energy m w s
  let joints := welds.map (fun j => let d := m.welds[j]!; (d.a,d.b,d.at_,d.frees.getD 0)) ++ movers.map fun j => let d := m.movers[j]!; (d.a,d.b,d.at_,d.frees.getD 0)
  for (a,b,at_,f) in joints do
    let p := m.pieces[f]!
    let some (side,push) := p.kind.frees | continue
    let share := push/(joints.countP (·.2.2.2 = f)).real
    let dir := match side with | .right => p.right | .up => p.up | .left => p.right.scale (-1) | .down => p.up.scale (-1)
    let other := if a = f then b else a
    let (i,j) := (s.bodyOf f,s.bodyOf other)
    if i = j then continue
    let j' := (dir.turn s.bodies[i]!.face).scale share
    let kick (b : Body) (j : Vec) : Body := let r := (at_.sub b.com).turn b.face; {b with vel := b.vel.add (j.scale (1/b.mass)),spin := b.spin+r.cross j/b.inertia}
    s := {s with bodies := (s.bodies.modify i (kick · (j'.scale (-1)))).modify j (kick · j')}
  s := {s with work := s.work+energy m w s-start}
  return regroup m w debris #[] s

/-- One tick with broken joints. -/
def advance (m : Machine) (w : World) (walls : Array Wall) (o : Watch) (s : State) : State := Id.run do
  let (next,broken,failed) := step m w walls o.tick s
  if broken.isEmpty && failed.isEmpty then return next
  let mut s := next
  for (_,j) in broken do
    let d := m.welds[j]!
    s := {s with whole := s.whole.set! j false,breaks := s.breaks+1,events := s.events.push (s.time,.broke d.a d.b)}
  -- The spring of a broken joint loses its energy.
  let start := energy m w s
  for k in failed do
    let d := m.movers[k]!
    s := {s with held := s.held.set! k false,breaks := s.breaks+1,events := s.events.push (s.time,.broke d.a d.b)}
  s := {s with lost := s.lost+start-energy m w s}
  return regroup m w o.debris (broken.map (·.1)) s

/-- What the pilot knows. -/
def view (m : Machine) (w : World) (since : Float) (s : State) : View :=
  let b := (s.bodies.find? (·.parts.contains m.cargo)).getD default
  let p := m.pieces[m.cargo]!.at_
  let at_ := b.place p
  let vel := b.speed p
  let (height,up) := w.above at_
  let (rise,along) := (vel.dot up,vel.dot ⟨up.y,-up.x⟩)
  let v : View := {time := s.time,since,at_,vel,height,rise,along,touches := s.touches,dry := s.dry,breaks := s.breaks,cracked := s.cracked}
  match w.radius with
  | none => v
  | some r =>
    let mu := w.gravity*r*r
    let d := height+r
    let e := vel.dot vel/2-mu/d
    let l := along*d
    let k := (max 0 (1+2*e*l*l/(mu*mu))).sqrt
    let low := l*l/(mu*(1+k))
    {v with low := low-r,high := if e < 0 then -mu/e-low-r else 1e18}

end State

/-- Start a machine and follow it until the mission ends. -/
def Mission.run (s : Shop) (q : Mission) (b : Build) (o : Watch := {}) : Report := Id.run do
  let m := s.assemble q.cargo b.parts
  if m.pieces.isEmpty then return default
  let walls := q.world.walls
  let mut x := State.begin_ m q.start b.plan
  let first := energy m q.world x
  let mut orders := b.plan.orders
  -- The time at which the condition of the next order was true, and the time of the last order.
  let mut ready : Option Float := none
  let mut last : Float := 0
  let mut since : Option Float := none
  let mut near : Float := 0
  let mut quiet : Float := 0
  let mut won := false
  let mut film := #[]
  let mut count := 0
  let mut v := x.view m q.world 0
  for _ in [0:(q.limit/o.tick).ceil.toUInt64.toNat] do
    for _ in [0:8] do
      let order :: rest := orders | break
      if ready.isNone && order.after v then ready := some x.time
      if ready.any fun t => t+b.plan.late ≤ x.time then
        ready := none
        last := x.time
        orders := rest
        let mut levels := x.levels
        for (k,l) in order.sets do if k < levels.size then levels := levels.set! k l
        x := {x with levels}
        if let some a := order.aim then let r := Angle.radians a; x := {x with aim := some ⟨r.sin,r.cos⟩}
        x := x.release m q.world o.debris
        v := {v with since := 0}
      else break
    x := x.advance m q.world walls o
    v := x.view m q.world (x.time-last)
    if o.film != 0 && count%o.film = 0 then film := film.push v
    count := count+1
    near := max near (q.near v)
    quiet := if v.vel.dot v.vel < 0.0025 then quiet+o.tick else 0
    if v.cracked || (q.still.any fun t => t ≤ quiet && since.isNone) || q.fails v || !v.at_.x.isFinite then break
    if q.goal v then
      let t := since.getD (x.time-o.tick)
      since := some t
      if q.holds ≤ x.time-t then
        won := true
        break
    else since := none
  let goods := (s.fuels.map (·.name)).map fun n => (n,(Array.range m.pieces.size).foldl (fun a i => if m.pieces[i]!.kind.tank.any (·.1 == n) then a+x.fill.get! i else a) 0)
  let surplus := energy m q.world x+x.lost-first-x.work
  return {won,view := v,near := if won then 1 else min near 0.999,peak := x.peak,felt := x.felt,events := x.events.toList,surplus,work := x.work,fill := goods,film}

end Gamelib.Contraption
