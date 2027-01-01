import Gamelib.Simulation.Contraption.Body

/-! One tick of a machine: forces of the air, engines and motors, then the contacts and the moving joints together, then the load in each fixed joint.

A tick moves the bodies for half of the time, changes the speeds with the forces at this place, and moves them for the other half. A free fall is exact, and an orbit keeps its size. The rows of
the
moving joints are solved exactly, and those of the ground by repetition. Only `+`, `-`, `*`, `/` and roots appear, so the result is the same on each machine. -/

namespace Gamelib.Contraption

/-! ## Ground -/

/-- An edge with its direction, its length and its normal. -/
structure Wall where
  a : Vec
  along : Vec
  length : Float
  normal : Vec
  grip : Float
  /-- The edge before it ends at `a`. -/
  linked : Bool
  /-- The normal of a corner at `a` that points out of the ground. -/
  peak : Option Vec
  deriving Inhabited

/-- The edges of the ground, ready for the contacts. -/
def World.walls (w : World) : Array Wall := Id.run do
  let mut out : Array Wall := #[]
  let mut last : Option (Vec × Vec) := none
  for e in w.ground do
    let d := e.b.sub e.a
    let along := d.unit
    let linked := last.any fun (b,_) => (b.sub e.a).size < 1e-9
    let peak := last.bind fun (_,u) => if linked && u.cross along < -1e-6 then some (u.left.add along.left).unit else none
    out := out.push {a := e.a,along,length := d.size,normal := along.left,grip := e.grip,linked,peak}
    last := some (e.b,along)
  return out

/-- The middle of a round world. -/
@[inline] def World.middle (w : World) : Vec := ⟨0,-(w.radius.getD 0)⟩
/-- The height of a place and the direction away from the ground. -/
@[inline] def World.above (w : World) (p : Vec) : Float × Vec := match w.radius with
  | none => (p.y,⟨0,1⟩)
  | some r => let d := p.sub ⟨0,-r⟩; let n := d.size; (n-r,d.scale (1/n))
/-- The gravity at a height and the energy of one kilogram there. -/
@[inline] def World.pull (w : World) (height : Float) : Float := match w.radius with
  | none => w.gravity
  | some r => let k := r/(r+height); w.gravity*k*k
/-- The energy of one kilogram at a height. -/
@[inline] def World.lift (w : World) (height : Float) : Float := match w.radius with
  | none => w.gravity*height
  | some r => w.gravity*r*height/(r+height)

/-! ## State -/

/-- What happened at which time. -/
inductive Event where
  /-- A joint between two parts broke under its load. -/
  | broke (a b : Nat)
  /-- A joint opened on a command. -/
  | opened (a b : Nat)
  /-- A fragile part felt this acceleration. -/
  | cracked (part : Nat) (felt : Float)
  deriving Repr, Inhabited

/-- Everything that changes while a machine runs. -/
structure State where
  time : Float := 0
  bodies : Array Body
  /-- The turning speed of each wheel and the content of each tank. -/
  turns : FloatArray
  fill : FloatArray
  /-- For each engine and motor the parts with its fuel that hang on it by joints that no command opens. -/
  tanks : Array (Array Nat)
  /-- The fixed and the moving joints that hold. -/
  whole : Array Bool
  held : Array Bool
  /-- The shift or the angle of each moving joint. -/
  bends : FloatArray
  /-- The level of each key. -/
  levels : FloatArray
  /-- The slope to the right of the vertical that the pilot wants: its sine and cosine. -/
  aim : Option Vec := none
  gain : Float := 4
  calm : Float := 3
  /-- The work of engines, motors, springs that open joints, and wind. -/
  work : Float := 0
  /-- The energy that left with burned fuel and with lost pieces. -/
  lost : Float := 0
  /-- The greatest use of a fixed joint. The joint breaks above one. -/
  peak : Float := 0
  /-- The greatest acceleration that the cargo felt. -/
  felt : Float := 0
  touches : Nat := 0
  dry : List Nat := []
  events : Array (Float × Event) := #[]
  breaks : Nat := 0
  cracked : Bool := false
  deriving Inhabited

/-- The kinetic energy, the energy of the height and that of the springs. Damping and friction only take from it. -/
def energy (m : Machine) (w : World) (s : State) (only : Body → Bool := fun _ => true) : Float := Id.run do
  let mut sum : Float := 0
  for b in s.bodies do
    if only b then
      sum := sum + b.mass*(b.vel.dot b.vel/2+w.lift (w.above b.at_).1) + b.inertia*b.spin*b.spin/2
      for i in b.parts do let t := s.turns.get! i; sum := sum + m.pieces[i]!.turnMass*t*t/2
  for i in [0:m.movers.size] do
    if s.held[i]! then let x := s.bends.get! i; sum := sum + m.movers[i]!.link.spring*x*x/2
  return sum

/-- The momentum of all bodies, and the turning momentum around the place zero. -/
def momentum (m : Machine) (s : State) : Vec × Float := s.bodies.foldl (fun (p,l) b =>
  (p+b.vel.scale b.mass,l+b.mass*b.at_.cross b.vel+b.inertia*b.spin+b.parts.foldl (fun x i => x+m.pieces[i]!.turnMass*s.turns.get! i) 0)) ({},0)

/-- The number of the body of a part. -/
def State.bodyOf (s : State) (part : Nat) : Nat := (s.bodies.findIdx? (·.parts.contains part)).getD 0

/-! ## Rows -/

/-- One line of the equations of a tick. It pushes body `a` along `n` with the arm `t`, body `b` the other way, and the wheel `wheel`. The kind tells the limits of the push. -/
structure Row where
  a : Nat
  b : Nat
  n : Vec
  t : Float
  u : Float
  wheel : Nat
  arm : Float
  /-- A spring with damping between the two sides, and its gap. Without both numbers the row is hard, and `gap` is the speed that repairs its error. -/
  stiff : Float
  damping : Float
  gap : Float
  /-- 0 holds always, 1 only pushes, 2 is friction with the share `rub` of the row before it. -/
  mode : Nat
  rub : Float
  /-- The parts that take the push, and the moving joint. -/
  pa : Nat
  pb : Nat
  mover : Nat
  deriving Inhabited

private def none_ : Nat := 1000000

/-- The softness and the bias of a row, where a unit push changes its speed by `ease`. A slow spring takes its force from the place in the middle of the tick, so it keeps its energy. A spring
that is too stiff for the
tick also looks at the place after it. This stays stable and takes energy. -/
@[inline] private def soften (h ease : Float) (r : Row) : Float × Float :=
  if r.stiff == 0 && r.damping == 0 then (0,r.gap) else
  let late := between 0.001 1 (1-1/(1e-9+r.stiff*h*h*ease))
  let d := h*r.stiff*late+r.damping
  (1/(h*d),r.stiff*r.gap/d)

/-- How much a unit push of row `y` changes the speed of row `x`. -/
@[inline] private def mix (m : Machine) (bodies : Array Body) (x y : Row) : Float :=
  let part (k : Nat) (n l : Vec) (t u : Float) : Float := let b := bodies[k]!; n.dot l/b.mass+t*u/b.inertia
  let sum := (if x.a = y.a then part x.a x.n y.n x.t y.t else 0)-(if x.a = y.b then part x.a x.n y.n x.t y.u else 0)
  let sum := if x.b = none_ then sum else sum-(if x.b = y.a then part x.b x.n y.n x.u y.t else 0)+(if x.b = y.b then part x.b x.n y.n x.u y.u else 0)
  if x.wheel = none_ || x.wheel ≠ y.wheel then sum else sum+x.arm*y.arm/m.pieces[x.wheel]!.turnMass

/-- `sum` without the products of a line of the matrix with the pushes from `j` to `n`. A loop of `do` would make an object for each number, so the small loops here are functions. -/
private def less (a x : FloatArray) (line j n : Nat) (sum : Float) : Float :=
  if j < n then less a x line (j+1) n (sum-a.get! (line+j)*x.get! j) else sum
/-- Take `f` times line `k` from line `i`, from place `j` on. -/
private def reduce (a : FloatArray) (i k j n : Nat) (f : Float) : FloatArray :=
  if j < n then reduce (a.set! (i*n+j) (a.get! (i*n+j)-f*a.get! (k*n+j))) i k (j+1) n f else a
/-- One pass over the rows from `i` on. The answer also holds the sum of the changes and of the pushes. -/
private def pass (rows : Array Row) (a b : FloatArray) (fixed i : Nat) (x : FloatArray) (change size : Float) : FloatArray × Bool :=
  let n := rows.size
  if i < n then
    let r := rows[i]!
    let p := a.get! (i*n+i)
    if p < 1e-18 then pass rows a b fixed (i+1) x change size else
    let old := x.get! i
    let new := old+less a x (i*n) fixed n (b.get! i)/p
    let new := if r.mode = 1 then (if new < 0 then 0 else new) else if r.mode = 2 then let most := r.rub*x.get! (i-1); between (-most) most new else new
    pass rows a b fixed (i+1) (x.set! i new) (change+(new-old).abs) (size+new.abs)
  else (x,change ≤ 1e-5*size)
termination_by rows.size-i
private def passes (rows : Array Row) (a b : FloatArray) (fixed : Nat) (x : FloatArray) : Nat → FloatArray
  | 0 => x
  | k+1 => let (x,done) := pass rows a b fixed fixed x 0 0; if done then x else passes rows a b fixed x k

/-- The pushes of all rows. The first `fixed` rows hold always and are solved exactly. The others repeat until almost nothing changes. -/
private def solve (m : Machine) (bodies : Array Body) (turns : FloatArray) (rows : Array Row) (fixed : Nat) (h : Float) : FloatArray := Id.run do
  let n := rows.size
  let mut a := FloatArray.emptyWithCapacity (n*n)
  let mut b := FloatArray.emptyWithCapacity n
  let mut x := FloatArray.emptyWithCapacity n
  for i in [0:n] do
    let r := rows[i]!
    let (soft,bias) := soften h (mix m bodies r r) r
    for j in [0:n] do
      let v := mix m bodies r rows[j]!
      -- Friction is a little soft, because two points of one body share it in any way.
      a := a.push (if i = j then v*(if r.mode = 2 then 1.001 else 1.0000001)+soft else v)
    let p := bodies[r.a]!
    let v := r.n.dot p.vel+r.t*p.spin
    let v := if r.b = none_ then v else let q := bodies[r.b]!; v-r.n.dot q.vel-r.u*q.spin
    let v := if r.wheel = none_ then v else v+r.arm*turns.get! r.wheel
    b := b.push (-(v+bias))
    x := x.push 0
  for k in [0:fixed] do
    let p := a.get! (k*n+k)
    if p < 1e-18 then continue
    for i in [k+1:n] do
      let f := a.get! (i*n+k)/p
      if f != 0 then
        a := reduce a i k (k+1) n f
        b := b.set! i (b.get! i-f*b.get! k)
  if fixed < n then x := passes rows a b fixed x 60
  for back in [0:fixed] do
    let k := fixed-1-back
    let p := a.get! (k*n+k)
    x := x.set! k (if p < 1e-18 then 0 else less a x (k*n) (k+1) n (b.get! k)/p)
  return x

/-! ## Contacts -/

/-- The contact of a point with the edges: the gap, the normal and the grip. The edge with the greatest gap counts, so a point in front of a wall is not below the ground on top of it. -/
@[inline] private def pointGap (deep margin : Float) (near : Array Wall) (p : Vec) : Option (Float × Vec × Float) := Id.run do
  let mut best : Float := -1e18
  let mut out := none
  for w in near do
    let d := p.sub w.a
    let t := d.dot w.along
    if 0 ≤ t && t ≤ w.length then
      let g := d.dot w.normal
      if -deep < g && g < deep && best < g then
        best := g
        out := if g < margin then some (g,w.normal,w.grip) else none
  return out

/-- The rows of one contact: the push and the friction. `at_` is the point in the world, relative to the middle of the body. A wheel takes the friction at its axle and turns with it. -/
@[inline] private def contactRows (w : World) (m : Machine) (i part : Nat) (r : Vec) (gap : Float) (n : Vec) (grip : Float) (rows : Array Row) : Array Row :=
  let p := m.pieces[part]!
  let damping := if 0 < gap then 0 else w.damping
  let side : Vec := ⟨n.y,-n.x⟩
  let rows := rows.push {a := i,b := none_,n,t := r.cross n,u := 0,wheel := none_,arm := 0,stiff := w.stiff,damping,gap,mode := 1,rub := 0,pa := part,pb := none_,mover := none_}
  let rub := w.grip*grip*p.kind.grip
  if p.kind.round then
    let center := r.add (n.scale p.half.x)
    rows.push {a := i,b := none_,n := side,t := center.cross side,u := 0,wheel := part,arm := p.half.x,stiff := 0,damping := 0,gap := 0,mode := 2,rub,pa := part,pb := none_,mover := none_}
  else rows.push {a := i,b := none_,n := side,t := r.cross side,u := 0,wheel := none_,arm := 0,stiff := 0,damping := 0,gap := 0,mode := 2,rub,pa := part,pb := none_,mover := none_}

/-- All contacts of a body. -/
private def contacts (m : Machine) (w : World) (walls : Array Wall) (h : Float) (i : Nat) (b : Body) (rows : Array Row) : Array Row := Id.run do
  let margin := b.vel.size*h+0.01
  let mut rows := rows
  if let some radius := w.radius then
    let (height,_) := w.above b.at_
    if height < b.reach+margin then
      let gapAt (p : Vec) (extra : Float) : Option (Float × Vec) := let (g,n) := w.above p; if g-extra < margin && -radius/2 < g then some (g-extra,n) else none
      for (part,c) in b.corners do
        let r := (c.sub b.com).turn b.face
        if let some (g,n) := gapAt (b.at_.add r) 0 then rows := contactRows w m i part r g n 1 rows
      for part in b.parts do
        let p := m.pieces[part]!
        if p.kind.round then
          let r := (p.at_.sub b.com).turn b.face
          if let some (g,n) := gapAt (b.at_.add r) p.half.x then rows := contactRows w m i part (r.sub (n.scale p.half.x)) g n 1 rows
  let within (far : Float) (q : Wall) : Bool := let d := b.at_.sub q.a; let e := d.sub (q.along.scale (between 0 q.length (d.dot q.along))); e.dot e < far*far
  let behind (q : Wall) : Bool := let d := b.at_.sub q.a; 0 ≤ d.dot q.along && d.dot q.along ≤ q.length && d.dot q.normal < 0 && -w.deep-b.reach < d.dot q.normal
  -- A body behind an edge can also stand in front of another one, such as the other side of a wall. So this case needs all edges around it.
  let near := walls.filter (within (if walls.any behind then b.reach+margin+w.deep else b.reach+margin))
  if near.isEmpty then return rows
  for (part,c) in b.corners do
    let r := (c.sub b.com).turn b.face
    if let some (g,n,grip) := pointGap w.deep margin near (b.at_.add r) then rows := contactRows w m i part r g n grip rows
  for part in b.parts do
    let p := m.pieces[part]!
    if p.kind.round then
      let r := (p.at_.sub b.com).turn b.face
      let at_ := b.at_.add r
      if let some (g,n,grip) := pointGap w.deep (p.half.x+margin) near at_ then
        rows := contactRows w m i part (r.sub (n.scale p.half.x)) (g-p.half.x) n grip rows
        -- A wheel in a corner touches a second edge.
        for q in near do
          let d := at_.sub q.a
          let t := d.dot q.along
          let e := d.dot q.normal
          if 0 ≤ t && t ≤ q.length && 0 < e && e < p.half.x+margin && !(q.normal == n) then rows := contactRows w m i part (r.sub (q.normal.scale p.half.x)) (e-p.half.x) q.normal q.grip rows
      for q in near do
        if q.peak.isSome then
          let d := at_.sub q.a
          let n := d.size
          if n < p.half.x+margin && d.dot q.along < 0 && 1e-9 < n then
            let before := near.any fun o => let e := at_.sub o.a; let t := e.dot o.along; 0 ≤ t && t ≤ o.length && (o.a.add (o.along.scale o.length) |>.sub q.a).size < 1e-9
            if !before then let u := d.scale (1/n); rows := contactRows w m i part (r.sub (u.scale p.half.x)) (n-p.half.x) u q.grip rows
    else
      -- A corner of the ground can press into the side of a part.
      for q in near do
        if let some peak := q.peak then
          let r := q.a.sub b.at_
          let l := (r.back b.face).add b.com |>.sub p.at_
          if l.x.abs < p.half.x && l.y.abs < p.half.y then
            let out := peak.back b.face
            let mut best : Float := 1e18
            let mut normal : Vec := {}
            for (dir,depth) in [((⟨1,0⟩ : Vec),p.half.x-l.x),(⟨-1,0⟩,p.half.x+l.x),(⟨0,1⟩,p.half.y-l.y),(⟨0,-1⟩,p.half.y+l.y)] do
              if dir.dot out < -0.5 && depth < best then
                best := depth
                normal := dir.scale (-1)
            if best < 1e17 then rows := contactRows w m i part r (-best) (normal.turn b.face) q.grip rows
  return rows

/-! ## One tick -/

/-- Turn a direction by a small angle. The length stays one. -/
@[inline] private def swing (face : Vec) (angle : Float) : Vec :=
  let q := angle/2
  let d := 1/(1+q*q)
  let f := face.turn ⟨(1-q*q)*d,2*q*d⟩
  f.scale ((3-f.dot f)/2)

/-- Take fuel from the tanks in proportion to their content. The answer holds the share of the wish that they gave. -/
private def draw (tanks : Array Nat) (wish : Float) (fill : FloatArray) : Float × FloatArray := Id.run do
  let have_ := tanks.foldl (fun n t => n+fill.get! t) 0
  if have_ ≤ 0 then return (0,fill)
  let part := if have_ ≤ wish then 1 else wish/have_
  let mut fill := fill
  for t in tanks do let x := fill.get! t; fill := fill.set! t (if have_ ≤ wish then 0 else x-x*part)
  return (if wish ≤ 0 then 1 else min 1 (have_/wish),fill)

@[inline] private def push3 (l : FloatArray) (i : Nat) (f : Vec) (m : Float) : FloatArray :=
  let l := l.set! (3*i) (l.get! (3*i)+f.x)
  let l := l.set! (3*i+1) (l.get! (3*i+1)+f.y)
  l.set! (3*i+2) (l.get! (3*i+2)+m)

/-- What a body had before the push of the tick, for the loads and the work. -/
private structure Before where
  vel : Vec
  spin : Float
  pull : Vec
  /-- The force and the torque of the engines. -/
  push : Vec
  torque : Float
  deriving Inhabited

/-- Advance the machine by `h` seconds. This function does not open joints. It lists the fixed joints and the moving joints that fail. -/
def step (m : Machine) (w : World) (walls : Array Wall) (h : Float) (s : State) : State × Array (Nat × Nat) × Array Nat := Id.run do
  let count := m.pieces.size
  let mut loads := FloatArray.emptyWithCapacity (3*count)
  for _ in [0:3*count] do loads := loads.push 0
  let mut bodies := s.bodies
  let mut before : Array Before := Array.mkEmpty bodies.size
  let mut turns := s.turns
  let mut fill := s.fill
  let mut work := s.work
  let mut lost := s.lost
  let mut dry : List Nat := []
  let mut motors : Array (Nat × Nat × Float) := #[]
  let mut less := false
  let owner (part : Nat) : Nat := (s.bodies.findIdx? (·.parts.contains part)).getD 0
  let level (k : Nat) : Float := if k < s.levels.size then s.levels.get! k else 0
  for index in [0:bodies.size] do
    let b := bodies[index]!
    let at_ := b.at_.add (b.vel.scale (h/2))
    let face := swing b.face (b.spin*h/2)
    let (height,up) := w.above at_
    let pull := up.scale (-(w.pull height))
    let mut force : Vec := {}
    let mut torque : Float := 0
    let mut push : Vec := {}
    let mut twist : Float := 0
    -- The wish of the pilot to turn to the left, from minus one to one.
    let steer : Float := match s.aim with
      | none => 0
      | some a =>
        let want := up.turn ⟨a.y,-a.x⟩
        let now := (⟨0,1⟩ : Vec).turn face
        let e := now.cross want
        let e := if now.dot want < 0 then (if e < 0 then -1 else 1) else e
        between (-1) 1 (s.gain*e-s.calm*b.spin)
    let density := if b.wings.isEmpty && b.engines.isEmpty then 0 else w.air height
    if 0 < density then
      let wind := (b.vel.sub w.wind).back face
      let gust := w.wind.back face
      for i in b.wings do
        let p := m.pieces[i]!
        let r := p.at_.sub b.com
        let v : Vec := ⟨wind.x-b.spin*r.y,wind.y+b.spin*r.x⟩
        let slope := p.kind.tilt + (if p.kind.flap == 0 then 0 else (if r.dot p.right < 0 then -steer else steer)*p.kind.flap)
        let along := if slope == 0 then p.right else (p.right.add (p.up.scale slope)).unit
        let n := along.left
        let k := -density*v.size/2
        let f := (along.scale (k*p.kind.drag.x*v.dot along)).add (n.scale (k*p.kind.drag.y*v.dot n))
        force := force.add f
        torque := torque + r.cross f
        work := work + f.dot gust*h
        loads := push3 loads i f 0
    for i in b.engines do
      let p := m.pieces[i]!
      let some e := p.kind.engine | continue
      let u := between 0 1 (level p.key)
      let (part,fill') := draw s.tanks[i]! (e.flow*u*h) fill
      if part == 0 then dry := p.key :: dry
      if u == 0 || part == 0 then continue
      let r := p.at_.sub b.com
      let v : Vec := let q := b.vel.back face; ⟨q.x-b.spin*r.y,q.y+b.spin*r.x⟩
      for t in s.tanks[i]! do
        let gone := (fill.get! t-fill'.get! t)*m.pieces[t]!.weight
        if 0 < gone then
          less := true
          let c := s.bodies[owner t]!
          lost := lost + gone*((c.speed m.pieces[t]!.at_).dot (c.speed m.pieces[t]!.at_)/2+w.lift (w.above (c.place m.pieces[t]!.at_)).1)
      fill := fill'
      let share := match e.top with | none => 1 | some top => density*between 0 1 (1-v.dot p.up/top)
      let slope := if e.swivel == 0 then 0 else (if r.dot p.up < 0 then -steer else steer)*e.swivel
      let f := (p.up.add (p.up.left.scale slope)).unit.scale (e.thrust*u*part*share)
      force := force.add f
      torque := torque + r.cross f
      push := push.add f
      twist := twist + r.cross f
      loads := push3 loads i f 0
    for i in b.motors do
      let p := m.pieces[i]!
      let some e := p.kind.motor | continue
      let u := between (-1) 1 (level p.key)
      let have_ := 0 < s.tanks[i]!.foldl (fun n t => n+fill.get! t) 0
      if !have_ then dry := p.key :: dry
      if u == 0 || !have_ then continue
      -- A wheel that rolls to the right turns to the right.
      let turn := turns.get! i-b.spin
      let t := -(e.torque*between (-u.abs) u.abs (u+turn*u.abs/e.top))/(1+h*e.torque*u.abs/(e.top*p.turnMass))
      motors := motors.push (i,none_,t)
      turns := turns.set! i (turns.get! i+h*t/p.turnMass)
      torque := torque-t
      loads := push3 loads i {} (-t)
    let out := force.turn face
    before := before.push {vel := b.vel,spin := b.spin,pull,push := push.turn face,torque := twist}
    bodies := bodies.set! index {b with at_,face,vel := (b.vel.add (out.scale (h/b.mass))).add (pull.scale h),spin := b.spin+h*torque/b.inertia}
  -- The joints that move.
  let mut fixedRows : Array Row := #[]
  let mut freeRows : Array Row := #[]
  for k in [0:m.movers.size] do
    if s.held[k]! then
      let j := m.movers[k]!
      let (a,b) := (owner j.a,owner j.b)
      if a = b then continue
      let (p,q) := (bodies[a]!,bodies[b]!)
      let rb := (j.at_.sub q.com).turn q.face
      let place := q.at_.add rb
      let gap := (p.at_.add ((j.at_.sub p.com).turn p.face)).sub place
      let line (n : Vec) (ra : Vec) (stiff damping gap : Float) (mode : Nat) : Row :=
        {a,b,n,t := ra.cross n,u := rb.cross n,wheel := none_,arm := 0,stiff,damping,gap,mode,rub := 0,pa := j.a,pb := j.b,mover := k}
      let twist (d stiff damping gap : Float) (mode : Nat) : Row := {a,b,n := {},t := d,u := d,wheel := none_,arm := 0,stiff,damping,gap,mode,rub := 0,pa := j.a,pb := j.b,mover := k}
      let x := s.bends.get! k + h/2*(if j.link.slides then 0 else q.spin-p.spin)
      if j.link.slides then
        let axis := j.axis.turn p.face
        let n := axis.left
        let ra := place.sub p.at_
        let x := -(gap.dot axis)
        fixedRows := (fixedRows.push (line n ra 0 0 (0.2/h*gap.dot n) 0)).push (twist 1 0 0 (0.2/h*(q.face.cross p.face)) 0)
        if 0 < j.link.spring || 0 < j.link.damping then
          fixedRows := fixedRows.push (line axis ra j.link.spring j.link.damping (-x) 0)
        if 0 < j.link.travel then
          let k := j.limit*50
          if j.link.travel < x then freeRows := freeRows.push (line axis ra k (k/50) (j.link.travel-x) 1)
          else if x < -j.link.travel then freeRows := freeRows.push (line (axis.scale (-1)) ra k (k/50) (j.link.travel+x) 1)
      else
        let ra := (j.at_.sub p.com).turn p.face
        fixedRows := (fixedRows.push (line ⟨1,0⟩ ra 0 0 (0.2/h*gap.x) 0)).push (line ⟨0,1⟩ ra 0 0 (0.2/h*gap.y) 0)
        if 0 < j.link.spring || 0 < j.link.damping then
          fixedRows := fixedRows.push (twist 1 j.link.spring j.link.damping (-x) 0)
        if 0 < j.link.travel then
          let k := j.limit*10
          if j.link.travel < x then freeRows := freeRows.push (twist 1 k (k/50) (j.link.travel-x) 1)
          else if x < -j.link.travel then freeRows := freeRows.push (twist (-1) k (k/50) (j.link.travel+x) 1)
        let part := m.pieces[j.owner]!
        if let some e := part.kind.motor then
          let u := between (-1) 1 (level part.key)
          let have_ := 0 < s.tanks[j.owner]!.foldl (fun n t => n+fill.get! t) 0
          if !have_ then dry := part.key :: dry
          if u != 0 && have_ then
            let ease := 1/p.inertia+1/q.inertia
            let t := -(e.torque*between (-u.abs) u.abs (u+(q.spin-p.spin)*u.abs/e.top))/(1+h*e.torque*u.abs*ease/e.top)
            motors := motors.push (j.owner,k,t)
            bodies := (bodies.set! a {p with spin := p.spin-h*t/p.inertia}).modify b fun q => {q with spin := q.spin+h*t/q.inertia}
            loads := push3 (push3 loads j.a {} (-t)) j.b {} t
  let fixed := fixedRows.size
  let mut rows := fixedRows ++ freeRows
  let stops := rows.size
  let mut touches := 0
  for i in [0:bodies.size] do
    rows := contacts m w walls h i bodies[i]! rows
  let mut failed : Array Nat := #[]
  if !rows.isEmpty then
    let pushes := solve m bodies turns rows fixed h
    let mut strain := FloatArray.emptyWithCapacity (4*m.movers.size)
    for _ in [0:4*m.movers.size] do strain := strain.push 0
    for i in [0:rows.size] do
      let r := rows[i]!
      let x := pushes.get! i
      if x == 0 then continue
      if stops ≤ i && r.mode = 1 && bodies[r.a]!.main then touches := touches+1
      let p := bodies[r.a]!
      bodies := bodies.set! r.a {p with vel := p.vel.add (r.n.scale (x/p.mass)),spin := p.spin+r.t*x/p.inertia}
      let f := r.n.scale (x/h)
      loads := push3 loads r.pa (f.back p.face) (x/h*(r.t-((m.pieces[r.pa]!.at_.sub p.com).turn p.face).cross r.n))
      if r.b != none_ then
        let q := bodies[r.b]!
        bodies := bodies.set! r.b {q with vel := q.vel.sub (r.n.scale (x/q.mass)),spin := q.spin-r.u*x/q.inertia}
        loads := push3 loads r.pb ((f.back q.face).scale (-1)) (-(x/h)*(r.u-((m.pieces[r.pb]!.at_.sub q.com).turn q.face).cross r.n))
        strain := push3 strain r.mover f (if r.n.x == 0 && r.n.y == 0 && m.movers[r.mover]!.link.slides then x*r.t/h else 0)
      if r.wheel != none_ then turns := turns.set! r.wheel (turns.get! r.wheel+r.arm*x/m.pieces[r.wheel]!.turnMass)
    for k in [0:m.movers.size] do
      let j := m.movers[k]!
      let (x,y,t) := (strain.get! (3*k),strain.get! (3*k+1),strain.get! (3*k+2))
      if 1 < (x*x+y*y).sqrt/j.limit+t.abs/(j.limit*m.cell) then failed := failed.push k
  -- The work of engines and motors with the mean speed of the tick.
  let mut bends := s.bends
  for (i,k,t) in motors do
    let c := bodies[owner i]!
    let turn := if k = none_ then (turns.get! i+s.turns.get! i)/2-(c.spin+before[owner i]!.spin)/2 else
      let j := m.movers[k]!
      let (a,b) := (owner j.a,owner j.b)
      ((bodies[b]!.spin+before[b]!.spin)-(bodies[a]!.spin+before[a]!.spin))/2
    let done := t*turn*h
    work := work+done
    if 0 < done then fill := (draw s.tanks[i]! (done/m.pieces[i]!.worth) fill).2
  for k in [0:m.movers.size] do
    let j := m.movers[k]!
    let (a,b) := (owner j.a,owner j.b)
    let (p,q) := (bodies[a]!,bodies[b]!)
    if j.link.slides then
      -- The place after the second half of the tick.
      let r := ((j.at_.sub q.com).turn q.face)
      let l := ((j.at_.sub p.com).turn p.face)
      let gap := (q.at_.add r).sub (p.at_.add l)
      let axis := j.axis.turn p.face
      let v := (q.vel.add (r.left.scale q.spin)).sub (p.vel.add ((r.add (q.at_.sub p.at_)).left.scale p.spin))
      bends := bends.set! k (gap.dot axis+h/2*v.dot axis)
    else bends := bends.set! k (bends.get! k+h/2*(q.spin-p.spin+before[b]!.spin-before[a]!.spin))
  -- The load in the fixed joints, and the second half of the way.
  let mut peak := s.peak
  let mut felt := s.felt
  let mut events := s.events
  let mut cracked := s.cracked
  let mut broken : Array (Nat × Nat) := #[]
  for index in [0:bodies.size] do
    let b := bodies[index]!
    let old := before[index]!
    let spin := (old.spin+b.spin)/2
    work := work+h*(old.push.dot (b.vel.add old.vel)/2+old.torque*spin)
    let a := (((b.vel.sub old.vel).scale (1/h)).sub old.pull).back b.face
    let alpha := (b.spin-old.spin)/h
    let mut bound : Float := 0
    let mut row := 0
    for i in b.parts do
      let p := m.pieces[i]!
      let r := p.at_.sub b.com
      let c : Vec := ⟨a.x-alpha*r.y-spin*spin*r.x,a.y+alpha*r.x-spin*spin*r.y⟩
      let mass := massOf m s.fill i
      if i = m.cargo || p.kind.bears.isSome then
        let g := c.size
        if i = m.cargo && felt < g then felt := g
        if let some most := p.kind.bears then
          if most < g && !cracked then
            cracked := true
            events := events.push (s.time,.cracked i g)
      let x := loads.get! (3*i)-mass*c.x
      let y := loads.get! (3*i+1)-mass*c.y
      let z := loads.get! (3*i+2)-mass*p.own*alpha
      loads := ((loads.set! (3*i) x).set! (3*i+1) y).set! (3*i+2) z
      bound := bound+x.abs*b.worst.get! row+y.abs*b.worst.get! (row+1)+z.abs*b.worst.get! (row+2)
      row := row+3
    if peak < bound || 1 < bound then
      let size := 3*b.parts.size
      let mut most : Float := 0
      let mut which := 0
      for j in [0:b.welds.size] do
        let d := m.welds[b.welds[j]!]!
        let mut fx : Float := 0
        let mut fy : Float := 0
        let mut fm : Float := 0
        let mut col := 0
        let start := 3*j*size
        for i in b.parts do
          for c in [0:3] do
            let l := loads.get! (3*i+c)
            fx := fx+l*b.table.get! (start+col)
            fy := fy+l*b.table.get! (start+size+col)
            fm := fm+l*b.table.get! (start+2*size+col)
            col := col+1
        let use := (fx*fx+fy*fy).sqrt/d.limit+fm.abs/(d.limit*d.arm)
        if most < use then
          most := use
          which := b.welds[j]!
      if peak < most then peak := most
      if 1 < most then broken := broken.push (index,which)
    let c := {b with at_ := b.at_.add (b.vel.scale (h/2)),face := swing b.face (b.spin*h/2)}
    bodies := bodies.set! index (if less then c.weigh m fill else c)
  return ({s with time := s.time+h,bodies,turns,fill,bends,work,lost,peak,felt,events,cracked,touches,dry},broken,failed)

end Gamelib.Contraption
