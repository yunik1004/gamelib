import Gamelib.Simulation.Contraption.Basic

/-! Turn a build into rigid bodies. All parts that hang together by fixed joints are one body, so a stiff machine costs one body and not one for each part.

The forces inside of a body come from a table. Each fixed joint is a stiff spring between two parts, and the table holds the solution of these springs for a unit force on each part. In a machine
without
closed loops the result does not depend on the springs. In a loop the load goes to the joints by their strength. -/

namespace Gamelib.Contraption

/-- A part in the machine. All vectors belong to the grid, and its body turns them. -/
structure Piece where
  kind : Kind
  key : Nat
  /-- The middle and half of the size. -/
  at_ : Vec
  half : Vec
  /-- The directions right and up of the part. -/
  right : Vec
  up : Vec
  /-- The own moment of inertia for each kilogram. The wheel has it as `turnMass`, because it turns alone. -/
  own : Float
  turnMass : Float
  /-- The mass of one unit in the tank. -/
  weight : Float
  /-- The work of one unit that the motor burns. -/
  worth : Float
  deriving Inhabited

/-- A fixed joint. `arm` is half of its length, so a joint of two edges holds more bending. -/
structure Weld where
  a : Nat
  b : Nat
  at_ : Vec
  limit : Float
  arm : Float
  /-- The part that opens this joint on its command. -/
  frees : Option Nat := none
  deriving Inhabited

/-- A joint that moves. `axis` is the direction of a slide. `owner` is the part with the link and perhaps with a motor. -/
structure Mover where
  a : Nat
  b : Nat
  at_ : Vec
  axis : Vec
  link : Link
  limit : Float
  owner : Nat
  frees : Option Nat := none
  deriving Inhabited

/-- The machine without its state. -/
structure Machine where
  pieces : Array Piece
  welds : Array Weld
  movers : Array Mover
  /-- The number of the cargo. -/
  cargo : Nat
  /-- The edge of a cell. -/
  cell : Float
  deriving Inhabited

/-- Make the machine of a build. Parts with an unknown kind disappear, so call `Mission.faults` first. -/
def Shop.assemble (s : Shop) (cargo : String) (parts : List Placed) : Machine := Id.run do
  let placed := (parts.filterMap fun p => (s.kind? p.kind).map (p,·)).toArray
  let cell := s.cell
  let pieces := placed.map fun (p,k) =>
    let (w,h) := k.sizeAt p.turn
    let half : Vec := ⟨w.real*cell/2,h.real*cell/2⟩
    let r := (Side.right.turned p.turn).vec
    let own := if k.round then 0 else (half.x*half.x+half.y*half.y)/3
    { kind := k,key := p.key,at_ := ⟨p.x.real*cell+half.x,p.y.real*cell+half.y⟩,half,right := r,up := r.left,own
      turnMass := if k.round then k.mass*half.x*half.x/2 else 0
      weight := ((k.tank.bind fun t => s.fuel? t.1).map (·.weight)).getD 0
      worth := ((k.motor.bind fun e => s.fuel? e.burns).map (·.energy)).getD 1 : Piece }
  let mut welds : Array Weld := #[]
  let mut movers : Array Mover := #[]
  for i in [0:placed.size] do
    for j in [i+1:placed.size] do
      let (p,k) := placed[i]!
      let (q,l) := placed[j]!
      let some (side,first,edges) := touching? p q k l | continue
      let a := pieces[i]!
      let middle := (first.real+edges.real/2)*cell
      let at_ : Vec := match side with
        | .right => ⟨a.at_.x+a.half.x,middle⟩ | .left => ⟨a.at_.x-a.half.x,middle⟩
        | .up => ⟨middle,a.at_.y+a.half.y⟩ | .down => ⟨middle,a.at_.y-a.half.y⟩
      let limit := (min k.strength l.strength)*edges.real
      let opens (k : Kind) (p : Placed) (s : Side) := k.frees.any fun f => f.1.turned p.turn == s
      let frees := if opens k p side then some i else if opens l q side.opposite then some j else none
      let moves (k : Kind) (p : Placed) (s : Side) := k.link.filter fun f => f.side.turned p.turn == s
      if let some link := moves k p side then
        movers := movers.push {a := i,b := j,at_,axis := side.vec,link,limit,owner := i,frees}
      else if let some link := moves l q side.opposite then
        movers := movers.push {a := j,b := i,at_,axis := side.opposite.vec,link,limit,owner := j,frees}
      else welds := welds.push {a := i,b := j,at_,limit,arm := edges.real*cell/2,frees}
  return {pieces,welds,movers,cargo := (placed.findIdx? (·.2.name == cargo)).getD 0,cell}

/-! ## Loads -/

/-- Solve `a x = b` for `wide` right sides. The matrix has `n` rows, is symmetric and has only positive values on its main line after each step. Both arrays go by rows. -/
def solveMany (n wide : Nat) (a b : FloatArray) : FloatArray := Id.run do
  let mut a := a
  let mut b := b
  for k in [0:n] do
    let p := a.get! (k*n+k)
    if p.abs < 1e-18 then continue
    for i in [k+1:n] do
      let f := a.get! (i*n+k)/p
      if f != 0 then
        for j in [k+1:n] do a := a.set! (i*n+j) (a.get! (i*n+j) - f*a.get! (k*n+j))
        for j in [0:wide] do b := b.set! (i*wide+j) (b.get! (i*wide+j) - f*b.get! (k*wide+j))
  for back in [0:n] do
    let k := n-1-back
    let p := a.get! (k*n+k)
    for j in [0:wide] do
      let mut sum := b.get! (k*wide+j)
      for i in [k+1:n] do sum := sum - a.get! (k*n+i)*b.get! (i*wide+j)
      b := b.set! (k*wide+j) (if p.abs < 1e-18 then 0 else sum/p)
  return b

/-- An array of `n` zeros. -/
def zeros (n : Nat) : FloatArray := ⟨Array.replicate n 0⟩

/-- The force and the bending moment in each joint for a unit load on each part. The row of joint `j` starts at `9*n*j` and holds the force along x, the force along y and the moment for the loads
`fx`, `fy` and `m` of each part. The force is the pull of part `b` on part `a`. -/
def influence (m : Machine) (parts welds : Array Nat) : FloatArray := Id.run do
  let n := parts.size
  let size := 3*n
  let place (i : Nat) : Nat := (parts.findIdx? (· == i)).getD 0
  -- One joint gives three equations with six numbers each. The rows are the shift along x, the shift along y and the turn.
  let rows : Array (Nat × Nat × Weld × Float × Float × Array (Array Float)) := welds.map fun j =>
    let w := m.welds[j]!
    let ra := w.at_ - m.pieces[w.a]!.at_
    let rb := w.at_ - m.pieces[w.b]!.at_
    (place w.a,place w.b,w,w.limit,w.limit*w.arm*w.arm/3,#[#[-1,0,ra.y,1,0,-rb.y],#[0,-1,-ra.x,0,1,rb.x],#[0,0,-1,0,0,1]])
  let mut k := zeros (size*size)
  let mut unit := zeros (size*size)
  for (a,b,_,pull,bend,r) in rows do
    for line in [0:3] do
      let stiff := if line = 2 then bend else pull
      for i in [0:6] do
        for j in [0:6] do
          let at_ (c : Nat) := if c < 3 then 3*a+c else 3*b+c-3
          let spot := at_ i*size+at_ j
          k := k.set! spot (k.get! spot + stiff*(r[line]!)[i]!*(r[line]!)[j]!)
  for i in [0:size] do unit := unit.set! (i*size+i) 1
  -- The first part stands still. The loads of a free body cancel, so this support carries nothing.
  for i in [0:3] do
    for j in [0:size] do
      k := (k.set! (i*size+j) 0).set! (j*size+i) 0
      unit := unit.set! (i*size+j) 0
    k := k.set! (i*size+i) 1
  let moved := solveMany size size k unit
  let mut out := zeros (3*size*welds.size)
  let mut index := 0
  for (a,b,_,pull,bend,r) in rows do
    for line in [0:3] do
      let stiff := if line = 2 then bend else pull
      for load in [0:size] do
        let mut sum : Float := 0
        for c in [0:6] do
          let at_ := if c < 3 then 3*a+c else 3*b+c-3
          sum := sum + (r[line]!)[c]!*moved.get! (at_*size+load)
        out := out.set! ((3*index+line)*size+load) (stiff*sum)
    index := index+1
  return out

/-- A rigid body in motion. `com` is its middle of mass on the grid, `at_` the same point in the world, and `face` the cosine and sine of its turn. -/
structure Body where
  parts : Array Nat
  welds : Array Nat
  /-- Corners that can touch the ground, with their part. -/
  corners : Array (Nat × Vec)
  /-- Parts with drag or lift, engines, and wheels with a motor. -/
  wings : Array Nat
  engines : Array Nat
  motors : Array Nat
  table : FloatArray
  /-- For each load the greatest use of any joint by a unit of it. -/
  worst : FloatArray
  /-- The parts belong to the cargo or hang on it by joints that move. -/
  main : Bool := true
  com : Vec := {}
  mass : Float := 1
  inertia : Float := 1
  reach : Float := 0
  at_ : Vec := {}
  face : Vec := ⟨1,0⟩
  vel : Vec := {}
  spin : Float := 0
  deriving Inhabited

/-- The place in the world of a point of the grid, and the speed of the body there. -/
@[inline] def Body.place (b : Body) (p : Vec) : Vec := b.at_.add ((p.sub b.com).turn b.face)
/-- The speed of a point of the grid in the world. -/
@[inline] def Body.speed (b : Body) (p : Vec) : Vec := let r := (p.sub b.com).turn b.face; ⟨b.vel.x-b.spin*r.y,b.vel.y+b.spin*r.x⟩

/-- The mass of a part with the present content of its tank. -/
@[inline] def massOf (m : Machine) (fill : FloatArray) (i : Nat) : Float := let p := m.pieces[i]!; p.kind.mass+p.weight*fill.get! i

/-- Find the mass, the middle and the inertia again after the tanks have changed. The body keeps its place and the speed of each point. -/
def Body.weigh (b : Body) (m : Machine) (fill : FloatArray) : Body := Id.run do
  let mut mass : Float := 0
  let mut x : Float := 0
  let mut y : Float := 0
  for i in b.parts do
    let w := massOf m fill i
    let p := m.pieces[i]!.at_
    mass := mass+w
    x := x+w*p.x
    y := y+w*p.y
  let com : Vec := ⟨x/mass,y/mass⟩
  let mut inertia : Float := 0
  for i in b.parts do
    let w := massOf m fill i
    let p := m.pieces[i]!
    let r := p.at_.sub com
    inertia := inertia + w*(r.dot r+p.own)
  -- A single wheel has no inertia besides its own turn.
  return {b with mass,com,inertia := max inertia (1e-3*mass),at_ := b.place com,vel := b.speed com}

/-- The groups of the listed parts that hang together. `next` gives the neighbors. -/
def groups (count : Nat) (chosen : Array Nat) (pairs : Array (Nat × Nat)) : Array (Array Nat) := Id.run do
  let mut label := Array.replicate count count
  for i in chosen do label := label.set! i i
  for _ in chosen do
    let mut same := true
    for (a,b) in pairs do
      let (x,y) := (label[a]!,label[b]!)
      if x < y then label := label.set! b x; same := false
      else if y < x then label := label.set! a y; same := false
    if same then break
  return (chosen.filter fun i => label[i]! = i).map fun r => chosen.filter fun i => label[i]! = r

/-- The corners of a body that can touch flat ground first. A corner inside of the body or on a straight side is left out. -/
private def cornersOf (m : Machine) (parts : Array Nat) : Array (Nat × Vec) := Id.run do
  let boxes := parts.filter fun i => !m.pieces[i]!.kind.round
  let eps := m.cell/8
  let filled (p : Vec) : Bool := boxes.any fun i => let q := m.pieces[i]!; (p.x-q.at_.x).abs < q.half.x && (p.y-q.at_.y).abs < q.half.y
  let mut out : Array (Nat × Vec) := #[]
  for i in boxes do
    let q := m.pieces[i]!
    for (sx,sy) in [((-1 : Float),(-1 : Float)),(1,-1),(1,1),(-1,1)] do
      let c : Vec := ⟨q.at_.x+sx*q.half.x,q.at_.y+sy*q.half.y⟩
      if out.any fun (_,d) => (c.sub d).size < eps then continue
      let l := [((1 : Float),(1 : Float)),(-1,1),(-1,-1),(1,-1)].map fun (x,y) => filled ⟨c.x+x*eps,c.y+y*eps⟩
      if l.countP id = 1 || l == [true,false,true,false] || l == [false,true,false,true] then out := out.push (i,c)
  return out

/-- Make the bodies of the parts in `chosen` with the fixed joints that still hold. The new bodies take the motion of `old`. -/
def split (m : Machine) (fill : FloatArray) (whole : Array Bool) (old : Body) : Array Body :=
  let welds := old.welds.filter fun j => whole[j]!
  let pairs := welds.map fun j => let w := m.welds[j]!; (w.a,w.b)
  (groups m.pieces.size old.parts pairs).map fun parts => Id.run do
    let welds := welds.filter fun j => parts.contains m.welds[j]!.a
    let size := 3*parts.size
    let table := influence m parts welds
    let mut worst := zeros size
    for j in [0:welds.size] do
      let w := m.welds[welds[j]!]!
      for i in [0:size] do
        let (x,y,z) := (table.get! (3*j*size+i),table.get! ((3*j+1)*size+i),table.get! ((3*j+2)*size+i))
        let use := (x*x+y*y).sqrt/w.limit+z.abs/(w.limit*w.arm)
        if worst.get! i < use then worst := worst.set! i use
    let body : Body := {old with
      parts,welds,table,worst,corners := cornersOf m parts
      wings := parts.filter fun i => let d := m.pieces[i]!.kind.drag; d.x != 0 || d.y != 0
      engines := parts.filter fun i => m.pieces[i]!.kind.engine.isSome
      motors := parts.filter fun i => m.pieces[i]!.kind.round && m.pieces[i]!.kind.motor.isSome}
    let body := body.weigh m fill
    let reach := parts.foldl (fun r i => let p := m.pieces[i]!; max r ((p.at_-body.com).size+p.half.size)) 0
    return {body with reach}

/-- For each engine and motor the parts that feed it. Fuel passes fixed and moving joints, but not the joints that open on a command. -/
def feeds (m : Machine) (whole held : Array Bool) : Array (Array Nat) :=
  let fixed := (Array.range m.welds.size).filterMap fun j => let w := m.welds[j]!; if whole[j]! && w.frees.isNone then some (w.a,w.b) else none
  let moving := (Array.range m.movers.size).filterMap fun j => let w := m.movers[j]!; if held[j]! && w.frees.isNone then some (w.a,w.b) else none
  let all := groups m.pieces.size (Array.range m.pieces.size) (fixed ++ moving)
  m.pieces.mapIdx fun i p =>
    let burns := (p.kind.engine.map (·.burns)).toList ++ (p.kind.motor.map (·.burns)).toList
    if burns == [] then #[] else ((all.find? (·.contains i)).getD #[]).filter fun t => m.pieces[t]!.kind.tank.any fun (n,_) => burns.contains n

end Gamelib.Contraption
