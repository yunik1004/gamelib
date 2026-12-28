import Gamelib.Core.Decimal
import Gamelib.Space.Blockout.Rig.Solver

/-! Advance a level with joints, ropes and a soft player body by one tick. `Rig.Model` holds the level and the body, and `Rig.Solver` the forces. -/

namespace Gamelib.Blockout.Rig

variable (r : Rig) (g : Ground)

private def bodyAt (l : Array Body) (i : Nat) : Body := l.getD i default

/-- The parts of the player body. -/
private def members : Array Nat := #[r.torso,r.foot,r.leftHand,r.rightHand]

/-- The speed that the player wants, at most the greatest speed of the puppet. -/
private def wish (e : Effort) : Vec := let m := e.move.flat; (if 1 < m.length then m.unit else m).scale r.puppet.speed

/-! ## Before the short steps -/

/-- Solids with their own movement get the speed that leads to their next place. -/
private def guide (t : Float) (bodies : Array Body) : Array Body := Id.run do
  let dt := r.level.tick
  let mut bodies := bodies
  for i in g.guided do
    let solid := r.level.solids[i]!
    let a := solid.pose t
    let b := solid.pose (t+dt)
    let w := (a.ex.cross b.ex + a.ey.cross b.ey + a.ez.cross b.ez).scale (0.5/dt)
    bodies := bodies.set! i {frame := a,velocity := (b.at_-a.at_).scale (1/dt),spin := w}
  return bodies

private def Touch.of (bodies : Array Body) (a b k : Nat) (at_ n : Vec) (gap rub : Float) (belt : Vec) : Touch :=
  ⟨((a*512+b)*256+k)*4+3,a,b,(bodyAt bodies a).frame.toLocal at_,(bodyAt bodies b).frame.toLocal at_,n,gap,rub,belt⟩

/-- Two shapes can meet within `margin` meters, and the second one is no open door. -/
private def near (s : State) (margin : Float) (c o : Scene) : Bool :=
  let d := c.now.at_ - o.now.at_
  let far := c.reach + o.reach + margin
  d.dot d ≤ far*far && !s.open_.contains o.index

private def gripOf (i : Nat) : Float := (r.level.solids[i]?.map (·.grip)).getD 1
private def beltOf (i : Nat) : Vec := (r.level.solids[i]?.map (·.belt)).getD {}

/-- The contacts of the free solids with each other and with the level. Solids of one joint do not meet, and a hinge meets only free solids. -/
private def collide (s : State) (scenes : Array Scene) (bodies : Array Body) : Array Touch := Id.run do
  let level := r.level
  let mut touches : Array Touch := #[]
  for i in g.free do
    let c := scenes[i]!
    if s.open_.contains i then continue
    for o in scenes[:r.torso] do
      if o.index != i && !(o.index < i && o.solid.reacts) && near s 0.02 c o && !g.apart.any (fun (a,b) => a == i && b == o.index || a == o.index && b == i) &&
          !(level.solids[i]!.drive matches .hinge .. && !(o.solid.drive matches .free ..)) then
        let mut k := 0
        for (at_,n,depth) in c.meet c.now o o.now ((bodyAt bodies i).velocity - (bodyAt bodies o.index).velocity) do
          touches := touches.push (Touch.of bodies i o.index k at_ n (-depth) (0.6*min (gripOf r i) (gripOf r o.index)) (beltOf r o.index))
          k := k+1
  return touches

/-- What the player body feels: its contacts beside those of the solids, a floor below any part, a floor below the foot with its number, and what each hand holds. -/
private structure Senses where
  touches : Array Touch
  grounded : Bool := false
  stands : Bool := false
  under : Nat
  held : Array (Option Grasp)

/-- Find the contacts of the player body. A hand without a task touches nothing, so a limp arm does not hook under an edge. A hand that touches a solid with enough grip takes it. -/
private def feel (s : State) (e : Effort) (scenes : Array Scene) (bodies : Array Body) (touches : Array Touch) : Senses := Id.run do
  let p := r.puppet
  let (torso,foot) := (r.torso,r.foot)
  let wish := wish r e
  let solids := scenes[:torso].toArray.map fun c => (c,c.index)
  let mut touches := touches
  let mut grounded := false
  let mut stands := false
  let mut under := torso + 4
  let mut held : Array (Option Grasp) := #[s.left,s.right]
  for i in members r do
    if i == r.leftHand && e.left.aim.isNone || i == r.rightHand && e.right.aim.isNone then continue
    let c := scenes[i]!
    let margin := 0.02 + (bodyAt bodies i).velocity.length*r.level.tick
    let mine := (if i == r.leftHand then s.left else if i == r.rightHand then s.right else none).map (·.solid)
    let l := solids.filter fun (o,j) => near s margin c o && mine != some j
    for (j,k,at_,n,gap) in balls l c.now c.solid.shape.probes margin do
      let walk := (i == foot || i == torso) && 0.6 < n.z
      if walk && gap < 0.03 then
        grounded := true
        if i == foot then
          stands := true
          under := j
      let grip := gripOf r j
      let rub := if walk then p.tread*grip*(if i == foot then 1 else 0.6) else if i == torso || i == foot then p.skin*grip else 0.6*grip
      -- A body that lies on its torso crawls at half speed.
      let along := if walk then (wish - n.scale (wish.dot n)).scale (if i == foot then 1 else 0.5) else {}
      touches := touches.push (Touch.of bodies i j k at_ n gap rub (beltOf r j + along))
      if i == r.leftHand || i == r.rightHand then
        let side := if i == r.leftHand then 0 else 1
        let hand := if side = 0 then e.left else e.right
        if hand.grip && held[side]!.isNone && gap < 0.03 && 0.3 ≤ grip then
          held := held.set! side (some {solid := j,at_ := (bodyAt bodies j).frame.toLocal c.now.at_})
  for (side,hand) in [(0,e.left),(1,e.right)] do
    if !hand.grip || hand.aim.isNone || held[side]!.any (fun k => s.open_.contains k.solid) then held := held.set! side none
  touches := touches.filter fun c => !((c.a == r.leftHand && held[0]!.any (·.solid == c.b)) || (c.a == r.rightHand && held[1]!.any (·.solid == c.b)))
  return {touches,grounded,stands,under,held}

/-- A jump gives the body one impulse and pushes the solid `under` it back. -/
private def leap (s : State) (under : Nat) (bodies : Array Body) : Array Body := Id.run do
  let p := r.puppet
  let mut bodies := bodies
  let up := max 0 (p.jump - max 0 ((bodyAt bodies r.torso).velocity.z - (bodyAt bodies under).velocity.z))
  for i in members r do
    let b := bodyAt bodies i
    bodies := bodies.set! i {b with velocity := b.velocity + ⟨0,0,up⟩}
  let (m,_) := g.ease.getD under (0,{})
  if 0 < m || (g.axles.getD under none).isSome then
    let b := bodyAt bodies under
    let j : Vec := ⟨0,0,-up*p.mass⟩
    bodies := bodies.set! under {b with velocity := b.velocity + j.scale m,spin := b.spin + spun (g.ease[under]!) b.frame (g.axles.getD under none) ((r.feet s - b.frame.at_).cross j)}
  return bodies

/-! ## The short steps -/

/-- The impulses that the rows and the contacts have given in the present short step. The rows have a key, because a hand can let go between two steps. -/
private structure Totals where
  keys : Array Nat := #[]
  rows : Array Float := #[]
  /-- The impulse along the normal and the impulse of the friction of each contact. -/
  touches : Array (Float × Vec)

/-- A contact at the places of one short step: its row, the arms from both bodies to the point and the gap. -/
private abbrev Spot := Row × Vec × Vec × Float

/-- The impulses of the last tick for a key. -/
private def saved (s : State) (key : Nat) : Float × Vec := match s.memory.find? (·.1 == key) with | some (_,x) => x | none => (0,{})

/-- Weight, the springs of hinges and the force of the player in the air. `h` is the time of the short step. -/
private def weigh (s : State) (h : Float) (live : Array Nat) (bodies : Array Body) (wish : Vec) (grounded hanging : Bool) (speeds : Speeds) : Speeds := Id.run do
  let p := r.puppet
  let mut speeds := speeds
  for i in live do
    if 0 < (g.ease[i]!).1 && !s.open_.contains i then
      let v := speeds.linear i
      speeds := speeds.set i (v - ⟨0,0,r.level.gravity*h⟩) ((speeds.turn i).scale (1-0.1*h))
    else if let some (a,_,k) := g.axles.getD i none then
      speeds := speeds.set i {} ((speeds.turn i).scale (1-0.3*h) - a.scale (k*(bodyAt bodies i).tilt*h*(g.ease[i]!).2.x))
  if !grounded && 0 < wish.length then
    let v := speeds.linear r.torso
    if v.dot wish.unit < p.speed || hanging then
      speeds := speeds.set r.torso (v + wish.scale (p.air*h/(p.torso*p.speed))) (speeds.turn r.torso)
  return speeds

/-- Start the rows from the impulses of the last short step. The first one takes them from the last tick. -/
private def warm (s : State) (first : Bool) (rows : Array Row) (x : Totals) : Totals :=
  let start := if first then rows.map fun x => (saved s x.key).1
    else if x.keys.size != rows.size || (x.keys.zip rows).any fun (k,x) => k != x.key then
      let old := x.keys.zip x.rows
      rows.map fun x => ((old.find? (·.1 == x.key)).map (·.2)).getD 0
    else x.rows
  {x with keys := rows.map (·.key),rows := start.zipWith (bs := rows) fun j x => max x.low (min x.high j)}

/-- The place of a contact in a short step. An open gap may close. A depth above four millimeters pushes the bodies apart. -/
private def spot (m : Moment) (press : Float × Float × Float) (c : Touch) : Spot :=
  let (fa,fb) := (m.frame c.a,m.frame c.b)
  let (x,y) := (fa.toWorld c.pa,fb.toWorld c.pb)
  let gap := c.gap + (x-y).dot c.n
  let (ra,rb) := (x - fa.at_,y - fb.at_)
  let ta := ra.cross c.n
  let tb := rb.cross c.n
  let (ia,ib) := (m.turn c.a ta,m.turn c.b tb)
  let (ma,mb) := ((m.ease[c.a]!).1,(m.ease[c.b]!).1)
  let sum := ma + mb + ia.dot ta + ib.dot tb
  let mass := if sum < 1e-9 then 0 else 1/sum
  let row : Row := if 0 < gap then ⟨c.key,c.a,c.b,c.n,ta,-c.n,-tb,ma,ia,mb,-ib,mass,gap/m.h,1,0,0,many,false,0⟩
    else ⟨c.key,c.a,c.b,c.n,ta,-c.n,-tb,ma,ia,mb,-ib,mass,max (-3) (press.1*min 0 (gap+0.004)),press.2.1,press.2.2,0,many,false,0⟩
  (row,ra,rb,gap)

/-- Give the impulse `j` to both bodies of a contact. The foot and the hands do not turn. -/
@[inline] private def kick (torso : Nat) (m : Moment) (speeds : Speeds) (c : Touch) (ra rb j : Vec) : Speeds :=
  let speeds := if torso < c.a then speeds.add c.a j (m.ease[c.a]!).1 {} 0 else speeds.add c.a j (m.ease[c.a]!).1 (m.turn c.a (ra.cross j)) 1
  if (m.ease[c.b]!).1 == 0 && (m.axles.getD c.b none).isNone then speeds else speeds.add c.b j (-(m.ease[c.b]!).1) (m.turn c.b (rb.cross j)) (-1)

/-- Give the impulses again that the rows and the contacts start with. -/
private def restore (torso : Nat) (m : Moment) (rows : Array Row) (touches : Array Touch) (spots : Array Spot) (x : Totals) (speeds : Speeds) : Speeds := Id.run do
  let mut speeds := speeds
  let mut index := 0
  for row in rows do
    speeds := speeds.push row (x.rows[index]!)
    index := index+1
  for i in [0:touches.size] do
    let (row,ra,rb,_) := spots[i]!
    let (jn,side) := x.touches[i]!
    speeds := kick torso m (speeds.push row jn) (touches[i]!) ra rb side
  return speeds

/-- Move all bodies for `h` seconds with their speeds. A hinge only tilts. -/
private def advance (h : Float) (moving : Array Nat) (speeds : Speeds) (bodies : Array Body) : Array Body := Id.run do
  let mut bodies := bodies
  for i in moving do
    let b := bodyAt bodies i
    let v := speeds.linear i
    let w := speeds.turn i
    let angle := Angle.degrees (w.length*h)
    let f := {b.frame with at_ := b.frame.at_ + v.scale h}
    bodies := bodies.set! i (match g.axles.getD i none with
      | some (a,_) =>
        let tilt := b.tilt + Angle.degrees (w.dot a*h)
        {b with tilt,frame := (r.level.solids[i]!).start.turn (r.level.solids[i]!).at_ a tilt}
      | none => {b with frame := if angle < 1e-7 || r.torso < i then f else f.turn f.at_ w angle})
  return bodies

/-- One pass over the rows of the muscles and joints. A row with `ball` shares its greatest impulse with the two rows before it. -/
private def pull (relax : Bool) (rows : Array Row) (totals : Array Float) (speeds : Speeds) : Array Float × Speeds := Id.run do
  let mut totals := totals
  let mut speeds := speeds
  let mut row := 0
  for x in rows do
    let (next,total) := speeds.solve x (totals[row]!) relax
    speeds := next
    totals := totals.set! row total
    if 0 < x.ball then
      let (a,b) := (totals[row-2]!,totals[row-1]!)
      let size := (a*a + b*b + total*total).sqrt
      if x.ball < size then
        let k := x.ball/size
        speeds := ((speeds.push rows[row-2]! (a*(k-1))).push rows[row-1]! (b*(k-1))).push x (total*(k-1))
        totals := ((totals.set! (row-2) (a*k)).set! (row-1) (b*k)).set! row (total*k)
    row := row+1
  return (totals,speeds)

/-- One pass over the contacts, first along the normal and then the friction. A gap stays a gap in the last pass, so a resting contact does not lift. -/
private def rub (torso : Nat) (relax : Bool) (m : Moment) (touches : Array Touch) (spots : Array Spot) (totals : Array (Float × Vec)) (speeds : Speeds) : Array (Float × Vec) × Speeds := Id.run do
  let mut totals := totals
  let mut speeds := speeds
  for i in [0:touches.size] do
    let c := touches[i]!
    let (line,ra,rb,gap) := spots[i]!
    let (jn,side) := totals[i]!
    let (next,jn') := speeds.solve {line with spring := 0 < gap} jn relax
    speeds := next
    let slip := speeds.linear c.a + (speeds.turn c.a).cross ra - speeds.linear c.b - (speeds.turn c.b).cross rb - c.belt
    let slip := slip - c.n.scale (slip.dot c.n)
    let size := slip.length
    let want := if size < 1e-9 then side else
      let u := slip.scale (1/size)
      let sum := (m.ease[c.a]!).1 + (m.ease[c.b]!).1 + (m.turn c.a (ra.cross u)).dot (ra.cross u) + (m.turn c.b (rb.cross u)).dot (rb.cross u)
      if sum < 1e-9 then side else side - slip.scale (1/sum)
    let most := c.rub*jn'
    let side' := if want.length ≤ most then want else want.unit.scale most
    speeds := kick torso m speeds c ra rb (side'-side)
    totals := totals.set! i (jn',side')
  return (totals,speeds)

/-- One short step: forces, two passes, the movement, and a last pass that takes away the speed that only repaired errors. -/
private def shortStep (s : State) (h : Float) (first : Bool) (live : Array Nat) (wish : Vec) (touches : Array Touch) (posture : Posture) (hanging : Bool)
    (bodies : Array Body) (speeds : Speeds) (x : Totals) : Array Body × Speeds × Totals :=
  let speeds := weigh r g s h live bodies wish posture.grounded hanging speeds
  let m : Moment := {ease := g.ease,axles := g.axles,bodies,h}
  let rows := muscleRows r m speeds posture ++ jointRows g m r.level
  let x := warm s first rows x
  let spots := touches.map (spot m (soft (min 30 (0.25/h)) 10 h))
  let speeds := restore r.torso m rows touches spots x speeds
  let {keys,rows := totals,touches := sides} := x
  let (totals,speeds) := pull false rows totals speeds
  let (sides,speeds) := rub r.torso false m touches spots sides speeds
  let (totals,speeds) := pull false rows totals speeds
  let (sides,speeds) := rub r.torso false m touches spots sides speeds
  let bodies := advance r g h (live ++ g.guided) speeds bodies
  let (totals,speeds) := pull true rows totals speeds
  let (sides,speeds) := rub r.torso true m touches spots sides speeds
  (bodies,speeds,{keys,rows := totals,touches := sides})

/-! ## After the short steps -/

/-- Take the speeds and limit them. A free solid outside its pen or at the end of its round returns to its start, and the hands lose it. -/
private def settle (s : State) (live : Array Nat) (speeds : Speeds) (bodies : Array Body) (held : Array (Option Grasp)) : Array Body × Array (Option Grasp) × List (Nat × Nat) := Id.run do
  let level := r.level
  let dt := level.tick
  let t := r.time s
  let cap (v : Vec) (most : Float) := if most < v.length then v.unit.scale most else v
  let mut bodies := bodies
  let mut held := held
  let mut returned := s.returned
  for i in live do
    let b := bodyAt bodies i
    let most := ((level.solids[i]?).bind (·.cap)).getD 25
    let frame : Frame := if r.torso < i then {at_ := b.frame.at_} else if (g.axles.getD i none).isSome then b.frame else b.frame.tidy
    bodies := bodies.set! i {b with velocity := cap (speeds.linear i) most,spin := cap (speeds.turn i) 25,frame}
    if let some solid := level.solids[i]? then
      if let .free _ every phase v := solid.drive then
        let round (t : Float) := ((t+phase)/every).floor
        if solid.pen.any (!·.holds b.frame.at_) || round t != round (t+dt) then
          bodies := bodies.set! i {frame := solid.start,velocity := v}
          returned := (i,s.steps+1) :: returned
          held := held.map fun k => if k.any (·.solid == i) then none else k
  for i in g.guided do
    bodies := bodies.set! i {bodyAt bodies i with frame := (level.solids[i]!).pose (t+dt)}
  return (bodies,held,returned)

/-- A hand that carries too much for a tenth of a second slips. -/
private def slip (h : Float) (x : Totals) (held : Array (Option Grasp)) : Array (Option Grasp) :=
  let force (key : Nat) : Float := Id.run do
    let mut sum := 0
    for i in [0:x.keys.size] do
      if key ≤ x.keys[i]! && x.keys[i]! < key+3 then sum := sum + (x.rows[i]!/h)*(x.rows[i]!/h)
    return sum.sqrt
  held.mapIdx fun i k => k.bind fun k =>
    let strain := if 0.97*r.puppet.hold ≤ force (if i = 0 then 14 else 24) then k.strain + r.level.tick else 0
    if 0.1 ≤ strain then none else some {k with strain}

/-- Doors open while each of their plates carries its weight. A door does not close into the body or a free solid. -/
private def doors (s : State) (h : Float) (live : Array Nat) (bodies : Array Body) (touches : Array Touch) (x : Totals) : List Nat := Id.run do
  let level := r.level
  let mut open_ := s.open_
  for (d,plates) in g.doors do
    let ready := plates.all fun q =>
      let weight := (touches.zip x.touches).foldl (init := (0 : Float)) fun m (c,(jn,_)) =>
        if c.b == q && 0.7 < c.n.z then m + jn*c.n.z/h else if c.a == q && c.n.z < -0.7 then m - jn*c.n.z/h else m
      0 < weight && ((r.plates.find? fun (n,_) => some n == (level.solids[q]?).map (·.name)).map (·.2)).getD 0 ≤ weight
    if ready then
      if !open_.contains d then open_ := d :: open_
    else if open_.contains d then
      let shut := (level.solids[d]!).pose (r.time s+level.tick)
      let door := {g.scenes[d]! with now := shut,next := shut}
      let blocked := live.any fun i => i != d &&
        let f := (bodyAt bodies i).frame
        if i < r.torso then !((g.scenes[i]!).meet f door shut {}).isEmpty
        else (g.scenes[i]!).solid.shape.probes.any fun (q,k) => (door.touch shut (f.toWorld q) k).isSome
      if !blocked then open_ := open_.filter (· != d)
  return open_

/-- Advance the level and the body by one tick. The result depends only on its arguments. -/
def step (g : Ground) (s : State) (e : Effort) : State := Id.run do
  let h := r.level.tick/r.parts.real
  let live := g.free ++ members r
  let wish := wish r e
  let mut bodies := guide r g (r.time s) s.bodies
  -- Find the contacts once per tick.
  let scenes := g.scenes.mapIdx fun i c => {c with now := (bodyAt bodies i).frame,next := (bodyAt bodies i).frame,index := i}
  let {touches,grounded,stands,under,held} := feel r s e scenes bodies (collide r g s scenes bodies)
  -- Turn to the movement or to the wanted side.
  let facing := match e.face with
    | some f => if 1e-6 < f.flat.length then f.flat.unit else s.facing
    | none => if 0.1 < wish.length then wish.unit else s.facing
  let jumps := e.jump && stands && s.rest = 0 && 0 < r.puppet.jump
  let rest := if jumps then (0.4/r.level.tick).ceil.toUInt64.toNat else s.rest - 1
  if jumps then bodies := leap r g s under bodies
  let mut speeds : Speeds := ⟨bodies.foldl (init := FloatArray.emptyWithCapacity (6*bodies.size)) fun a b =>
    (((((a.push b.velocity.x).push b.velocity.y).push b.velocity.z).push b.spin.x).push b.spin.y).push b.spin.z⟩
  let mut totals : Totals := {touches := touches.map fun c => saved s c.key}
  let posture : Posture := {facing,grounded,stands,lift := e.jump && !grounded && rest = 0,held,hands := #[(r.leftHand,-1,e.left),(r.rightHand,1,e.right)]}
  let hanging := !grounded && held.any (·.isSome)
  for part in [0:r.parts] do
    (bodies,speeds,totals) := shortStep r g s h (part = 0) live wish touches posture hanging bodies speeds totals
  let (bodies',held,returned) := settle r g s live speeds bodies held
  let held := slip r h totals held
  let open_ := doors r g s h live bodies' touches totals
  let memory := (totals.keys.zip totals.rows).map (fun (k,j) => (k,j,(Vec.mk 0 0 0))) ++ (touches.zip totals.touches).map fun (c,(jn,side)) => (c.key,jn,side)
  return {steps := s.steps+1,bodies := bodies',left := held[0]!,right := held[1]!,grounded,stands,facing,rest,open_,returned,memory}

/-- The kinetic and potential energy of all bodies with a mass, in joules. The height zero has no potential energy. A solid with
`Drive.hinge` counts only its turn. -/
def energy (g : Ground) (s : State) : Float :=
  (g.free ++ #[r.torso,r.foot,r.leftHand,r.rightHand]).foldl (init := 0) fun sum i =>
    let b := s.bodies.getD i default
    let (m,k) := g.ease.getD i (0,{})
    let turn (w e : Float) := if e == 0 then 0 else w*w/e
    sum + (if m == 0 then 0 else (b.velocity.dot b.velocity/2 + r.level.gravity*b.frame.at_.z)/m) +
      (if (g.axles.getD i none).isSome then turn b.spin.length k.x else
        turn (b.spin.dot b.frame.ex) k.x + turn (b.spin.dot b.frame.ey) k.y + turn (b.spin.dot b.frame.ez) k.z)/2

/-- The greatest error of the joints in meters: the distance of two points that belong together, or the part of a rope beyond its length. The
turn of a hinge out of its axis counts as the way of a point one meter from the axis. -/
def drift (g : Ground) (s : State) : Float :=
  g.joints.foldl (init := 0) fun most (a,b,j) =>
    let frame (i : Nat) := (s.bodies.getD i default).frame
    let start (i : Nat) : Frame := (r.level.solids[i]?.map (·.start)).getD {}
    let now (i : Nat) (q : Vec) := (frame i).toWorld ((start i).toLocal q)
    let along (i : Nat) (v : Vec) := now i ((start i).at_ + v) - now i (start i).at_
    max most (match j.link with
      | .ball q => (now a q - now b q).length
      | .hinge q axis .. => max (now a q - now b q).length ((along a axis.unit).cross (along b axis.unit)).length
      | .slide q axis low high _ =>
        let d := now a q - now b q
        let n := along b axis.unit
        max (max (d - n.scale (d.dot n)).length ((along a axis.unit).cross n).length) (max (low - d.dot n) (d.dot n - high))
      | .rope q q' l => (now a q - now b q').length - l
      | .pulley q o o' q' l => (now a q - o).length + (now b q' - o').length - l)

end Gamelib.Blockout.Rig
