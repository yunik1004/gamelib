import Gamelib.World.Rules.MatterGoods

/-! Joints between bodies: machines from parts, ropes, chains, nets and cloth. A joint is a tie of the world. Its axis is the name of a kind of joint, and its value is above zero while it holds.
So everybody can see
which parts hang together, and anybody can make a joint or cut it with the change `tie`.

All parts stay real bodies. So they touch the ground, swim, burn, get hit and carry people, and a wheel drives because its surface rubs on the ground.
All joints together are one system of equations, and
the rule solves it in each tick by conjugate gradients. It guesses the speeds at the end of the tick from gravity and from the contacts of the last tick. Other forces show one tick later.

Limits: joined bodies push each other away if they overlap. Leave a gap, or add the tie `through`. Stiff joints hold within about a centimeter.
A rope is a row of bodies and does not bend smoothly, and
a fast thin thing can pass between them. Joints do not get tired. -/

namespace Gamelib.World.Matter
open Blockout (Vec Frame)

/-- How two bodies move against each other. The axis is a direction in the axes of the first body, the one that owns the tie.
* `weld` holds the place and the direction, `ball` only the place. `hinge` turns around the axis. `slide` moves along it.
* `rope` holds the distance below the value of the tie, in meters, and `rod` keeps it equal to it. With a `spring` they stretch. -/
inductive JointKind where
  | weld
  | ball
  | hinge (axis : Vec)
  | slide (axis : Vec)
  | rope
  | rod
  deriving Repr, BEq, Inhabited

/-- A kind of joint. `at_` is the place of the joint in the axes of the first body. Without it, a weld holds in the middle between both surfaces and all others at the center of the first body.
* `strength` is the force in newtons at which it breaks, and zero never breaks. Force and bending add up: the joint bears a bending moment of `strength` times `arm` meters.
* For a hinge or a slide: `spring` and `damping` pull it back to the pose at the start, `travel` is the way to both stops, in newtons, meters, radians and seconds. Zero means none.
A rope or a rod with a `spring` is an elastic band or a spring, and both numbers work along it.
* `motor` is the force or the torque at rest. It falls to zero at the speed `top`. It runs with the stat `throttle` of the first body (1) and stands while the fact `on` is `no`. With `burns` it takes
`eats` units of this meter for each joule, from the first body, or from the second one. -/
structure Joint where
  name : String
  kind : JointKind
  at_ : Option Vec := none
  strength : Float := 0
  arm : Float := 0.25
  spring : Float := 0
  damping : Float := 0
  travel : Float := 0
  motor : Float := 0
  top : Float := 1
  burns : String := ""
  eats : Float := 1
  deriving Repr, BEq, Inhabited

/-- What the rule remembers of a joint: its places in both bodies, the directions of the second body seen from the first one, the pull of the last tick in newtons and the mean load, where one breaks.
-/
structure Link where
  a : Id
  b : Id
  joint : Joint
  pa : Vec
  pb : Vec
  pose : Frame
  pull : Float := 0
  load : Float := 0
  deriving Repr, Inhabited

/-- One equation. An impulse of one pushes body `a` along `n` with the angular impulse `ta`, and body `b` the other way.
The speed `n·(va-vb) + ta·wa - tb·wb` plus `soft` times the impulse becomes `goal`.
`sign` allows only impulses of this sign, or all for zero. -/
private structure Row where
  link : Nat
  a : Nat
  b : Nat
  n : Vec
  ta : Vec
  tb : Vec
  -- The change of the speeds for an impulse of one.
  da : Vec := {}
  db : Vec := {}
  ma : Float := 0
  mb : Float := 0
  goal : Float
  soft : Float := 0
  sign : Float := 0
  motor : Bool := false
  deriving Inhabited

@[inline] private def Row.speed (r : Row) (v s : Array Vec) : Float :=
  r.n.dot (v.getD r.a {} - v.getD r.b {}) + r.ta.dot (s.getD r.a {}) - r.tb.dot (s.getD r.b {})

/-- The speeds that impulses give to the bodies. -/
private def spread (rows : Array Row) (x : FloatArray) (n : Nat) : Array Vec × Array Vec := Id.run do
  let mut v := Array.replicate n ({} : Vec)
  let mut s := Array.replicate n ({} : Vec)
  for h : k in [0:rows.size] do
    let r := rows[k]
    let y := x.get! k
    if y == 0 then continue
    if 0 < r.ma then
      v := v.modify r.a (· + r.n.scale (y*r.ma))
      s := s.modify r.a (· + r.da.scale y)
    if 0 < r.mb then
      v := v.modify r.b (· - r.n.scale (y*r.mb))
      s := s.modify r.b (· - r.db.scale y)
  return (v,s)

/-- Solve all equations by conjugate gradients. Rows with the wrong sign leave, and the rest is solved again. -/
private def solve (rows : Array Row) (v s : Array Vec) (n tries : Nat) : FloatArray := Id.run do
  let m := rows.size
  let mut on := Array.replicate m true
  let mut x : FloatArray := .mk (.replicate m 0)
  let want := rows.map fun r => r.goal - r.speed v s
  let ease := rows.map fun r => 1/max 1e-12 (r.n.dot r.n*(r.ma + r.mb) + r.ta.dot r.da + r.tb.dot r.db + r.soft)
  for _ in [0:5] do
    x := .mk (.replicate m 0)
    let mut rest : FloatArray := .mk (Array.ofFn fun k : Fin m => if on.getD k true then want.getD k 0 else 0)
    let mut way : FloatArray := .mk (Array.ofFn fun k : Fin m => rest.get! k*ease.getD k 0)
    let mut size : Float := Id.run do
      let mut t := 0
      for k in [0:m] do t := t + rest.get! k*way.get! k
      return t
    let goal := 1e-10*size
    for _ in [0:tries] do
      if !(goal < size) || size < 1e-18 then break
      let (dv,ds) := spread rows way n
      let mut out : FloatArray := .emptyWithCapacity m
      let mut curve : Float := 0
      for h : k in [0:rows.size] do
        let r := rows[k]
        let y := if on.getD k true then r.speed dv ds + r.soft*way.get! k else 0
        out := out.push y
        curve := curve + y*way.get! k
      if !(0 < curve) then break
      let a := size/curve
      let mut now : Float := 0
      for k in [0:m] do
        x := x.set! k (x.get! k + a*way.get! k)
        let y := rest.get! k - a*out.get! k
        rest := rest.set! k y
        now := now + y*y*ease.getD k 0
      let b := now/size
      size := now
      for k in [0:m] do way := way.set! k (rest.get! k*ease.getD k 0 + b*way.get! k)
    let mut wrong := false
    for h : k in [0:rows.size] do
      if on.getD k true && rows[k].sign*x.get! k < -1e-9 then
        on := on.set! k false
        wrong := true
    unless wrong do break
  for k in [0:m] do if !(on.getD k true) then x := x.set! k 0
  return x

/-- The equations of one joint. `u` is the share of an error that goes away in a tick. -/
private def equations (w : World) (k : Nat) (l : Link) (a b : Thing) (value : Float) (level : Float) : Array Row := Id.run do
  let dt := w.tick
  let u := 0.3/dt
  let p := a.frame.toWorld l.pa
  let q := b.frame.toWorld l.pb
  let gap := p - q
  let pull (n : Vec) (goal : Float) (soft sign : Float) (motor : Bool := false) : Row := {link := k,a := l.a,b := l.b,n,ta := (p - a.at_).cross n,tb := (q - b.at_).cross n,goal,soft,sign,motor}
  let turn (n : Vec) (goal : Float) (soft sign : Float) (motor : Bool := false) : Row := {link := k,a := l.a,b := l.b,n := {},ta := n,tb := n,goal,soft,sign,motor}
  let hold : Array Row := #[⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩].map fun n => pull n (-u*gap.dot n) 0 0
  -- The rotation that brings the second body back to its direction, in radians.
  let (ex,ey,ez) := (a.frame.dir l.pose.ex,a.frame.dir l.pose.ey,a.frame.dir l.pose.ez)
  let off := (b.frame.ex.cross ex + b.frame.ey.cross ey + b.frame.ez.cross ez).scale 0.5
  -- Springs, stops and motors along one free way: the way from the start, its speed and the direction.
  let free (x : Float) (row : Float → Float → Float → Bool → Row) : Array Row := Id.run do
    let j := l.joint
    let mut out := #[]
    if 0 < j.spring || 0 < j.damping then
      let d := dt*j.spring + j.damping
      out := out.push (row (-(j.spring*x)/d) (1/(dt*d)) 0 false)
    if 0 < j.travel then
      if j.travel*0.8 < x then out := out.push (row ((j.travel - x)*(if x < j.travel then 1/dt else u)) 0 (-1) false)
      if x < -j.travel*0.8 then out := out.push (row ((-j.travel - x)*(if -j.travel < x then 1/dt else u)) 0 1 false)
    if 0 < j.motor && level != 0 then out := out.push (row (level*j.top) (j.top/(j.motor*dt*level.abs)) 0 true)
    return out
  match l.joint.kind with
  | .ball => return hold
  | .weld => return hold ++ #[ex,ey,ez].map fun n => turn n (-u*off.dot n) 0 0
  | .hinge axis =>
    let n := a.frame.dir axis.unit
    let e := n.across
    let f := n.cross e
    -- The angle of the first body, seen from the second one.
    let mine := a.frame.dir axis.unit.across
    let r := axis.unit.across
    let other := b.frame.dir ⟨r.dot l.pose.ex,r.dot l.pose.ey,r.dot l.pose.ez⟩
    let angle := ((other.cross mine).dot n).atan2 (other.dot mine)
    return hold ++ #[e,f].map (fun n => turn n (-u*off.dot n) 0 0) ++ free angle fun goal soft sign motor => turn n goal soft sign motor
  | .slide axis =>
    let n := a.frame.dir axis.unit
    let e := n.across
    let f := n.cross e
    return #[e,f].map (fun n => pull n (-u*gap.dot n) 0 0) ++ #[ex,ey,ez].map (fun n => turn n (-u*off.dot n) 0 0) ++ free (gap.dot n) fun goal soft sign motor => pull n goal soft sign motor
  | .rope | .rod =>
    let long := gap.length
    if long < 1e-6 then return #[]
    let n := gap.scale (1/long)
    let rod := l.joint.kind == .rod
    if !rod && long + 0.1 + dt*(a.velocity - b.velocity).length < value then return #[]
    if 0 < l.joint.spring then
      let d := dt*l.joint.spring + l.joint.damping
      return if !rod && long ≤ value then #[] else #[pull n (-(l.joint.spring*(long - value))/d) (1/(dt*d)) (if rod then 0 else -1)]
    let along := pull n ((value - long)*(if value < long || rod then u else 1/dt)) 0 (if rod then 0 else -1)
    -- A light knot under a great pull would swing faster than the ticks, so the pull at the end of the tick counts for its way across.
    let side := l.pull.abs/long
    let ease (t : Thing) : Float := if t.mass ≤ 0 then 0 else 1/t.mass
    if side*dt*dt*(ease a + ease b) < 0.2 then return #[along]
    let e := n.across
    return #[along,pull e 0 (1/(dt*dt*side)) 0,pull (n.cross e) 0 (1/(dt*dt*side)) 0]

/-- The distance between two straight pieces. -/
private def gapOf (p q a b : Vec) : Float :=
  let clip (x : Float) : Float := max 0 (min 1 x)
  let (u,v) := (q - p,b - a)
  let (e,f,g) := (u.dot u,v.dot v,u.dot v)
  let off := p - a
  let down := e*f - g*g
  let s := if down < 1e-12 then 0 else clip ((g*(v.dot off) - f*(u.dot off))/down)
  let t := if f < 1e-12 then 0 else clip ((v.dot off + s*g)/f)
  let s := if e < 1e-12 then 0 else clip ((t*g - u.dot off)/e)
  (p + u.scale s - (a + v.scale t)).length

/-- All joints of the world. The list gives the kinds, and a tie with another axis is no joint.
Orders: `join` with a kind in `what` joins `target` to the one who orders, or to what its hands hold. A rope or a rod gets the present distance as its length.
`cut` cuts all joints of `target`, and without a target the ropes and rods that come nearer than 0.1 meters to the way `aim` from the body.
`reel` makes the ropes
and rods between the two, or all own ones, longer by `amount` meters per second.
A body with the stat `frees` opens its joints when its fact `on` becomes `yes`, and this number is the impulse in newton seconds that drives both halves apart.
The event `broke` tells who lost which joint. -/
def joints (kinds : List Joint) (reach : Float := 0.8) (memory : Float := 0.05) (tries : Nat := 120) : Rule (Array Link) := .keep "joints" (fun _ => #[]) fun w s => Id.run do
  let mut out : Array Change := #[]
  let mut links : Array Link := #[]
  let mut values : Array Float := #[]
  let dt := w.tick
  -- Ties come in the same order in each tick, so the old joint is almost always the next one.
  let mut at_ := 0
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.ties.isEmpty then continue
    for (j,axis,v) in t.ties do
      if v ≤ 0 then continue
      let here (l : Link) : Bool := l.a == i && l.b == j && l.joint.name == axis
      let old := if (s[at_]?).any here then some at_ else s.findIdx? here
      if let some k := old then
        if (w.thing? j).isNone then continue
        links := links.push (s.getD k default)
        at_ := k+1
      else
        let some joint := kinds.find? (·.name == axis) | continue
        let some u := w.thing? j | continue
        let way := (u.at_ - t.at_)
        let p := match joint.at_ with
          | some p => t.frame.toWorld p
          | none => if joint.kind == .weld then let d := way.unit; t.at_ + d.scale ((edge t d + way.length - edge u (-d))/2) else t.at_
        let q := if joint.kind == .rope || joint.kind == .rod then u.at_ else p
        let g := t.frame
        links := links.push {a := i,b := j,joint,pa := g.toLocal p,pb := u.frame.toLocal q,pose := ⟨{},g.dirLocal u.frame.ex,g.dirLocal u.frame.ey,g.dirLocal u.frame.ez⟩}
      values := values.push v
  let mine (i : Id) : Id := ((held w i).back?).getD i
  -- Orders.
  let mut cuts : List Nat := []
  for o in acts w do
    if o.verb == "join" then
      let (some j,some c,some t) := (o.target,kinds.find? (·.name == o.what),w.thing? o.who) | continue
      let i := if 0 < t.base "lift" then mine o.who else o.who
      let some a := w.thing? i | continue
      let some b := w.thing? j | continue
      if i == j || 0 < a.tie j c.name || !reaches w o.who j reach then continue
      let far := match c.kind with | .rope | .rod => max 0.05 (a.at_ - b.at_).length | _ => 1
      if i != o.who then out := out.push (.free i)
      out := out ++ #[.tie i j c.name (far - a.tie j c.name),.event {kind := "joined",who := some i,whom := some j,at_ := a.at_,what := c.name}]
    else if o.verb == "cut" then
      let some j := o.target | do
        let some t := w.thing? o.who | continue
        if o.aim.length ≤ reach + t.reach then for h : k in [0:links.size] do
          let l := links[k]
          if let (some a,some b) := (w.thing? l.a,w.thing? l.b) then
            if (l.joint.kind == .rope || l.joint.kind == .rod) && gapOf t.at_ (t.at_ + o.aim) (a.frame.toWorld l.pa) (b.frame.toWorld l.pb) < 0.1 then cuts := k :: cuts
        continue
      if reaches w o.who j reach then for h : k in [0:links.size] do if links[k].a == j || links[k].b == j then cuts := k :: cuts
    else if o.verb == "reel" then
      for h : k in [0:links.size] do
        let l := links[k]
        let v := values.getD k 0
        if (l.joint.kind == .rope || l.joint.kind == .rod) && (l.a == o.who && o.target.all (· == l.b) || l.b == o.who && o.target.all (· == l.a)) then
          out := out.push (.tie l.a l.b l.joint.name (max (0.05 - v) (o.amount*dt)))
  if links.isEmpty then return (out,links)
  for h : k in [0:links.size] do
    let l := links[k]
    for (i,j) in [(l.a,l.b),(l.b,l.a)] do
      let some t := w.thing? i | continue
      if 0 < t.base "frees" && t.fact? "on" == some "yes" then
        cuts := k :: cuts
        if let some u := w.thing? j then
          let f := (u.at_ - t.at_).unit.scale (w.stat i "frees"/dt)
          out := out ++ #[.push j f,.push i (-f)]
  -- The speeds at the end of the tick without the joints. What is fixed to a body moves with it.
  let roots := links.map fun l => (root w.things l.a,root w.things l.b)
  let n := w.things.size
  let mut heavy := w.things
  for h : i in [0:w.things.size] do
    let r := root w.things i
    if r != i && !w.things[i].gone && 0 < (w.things.getD r default).mass then heavy := heavy.modify r fun t => {t with mass := t.mass + w.things[i].mass}
  let mut guess := heavy.map fun t => if t.gone || t.mass ≤ 0 then t else {t with velocity := t.velocity + (w.pull t.at_).scale (t.base "weight" 1*dt)}
  for c in w.touches do
    guess := (guess.modify (root w.things c.a) (·.struck c.at_ (c.normal.scale c.force))).modify (root w.things c.b) (·.struck c.at_ (c.normal.scale (-c.force)))
  let mut rows : Array Row := #[]
  for h : k in [0:links.size] do
    if cuts.contains k then continue
    let l := links[k]
    let (i,j) := roots.getD k (0,0)
    let some own := w.thing? l.a | continue
    let some a := heavy[i]? | continue
    let some b := heavy[j]? | continue
    if i == j || a.mass ≤ 0 && b.mass ≤ 0 then continue
    -- The places in the axes of the bodies that really move.
    let l' : Link := if i == l.a && j == l.b then l else
      let other := w.things.getD l.b default
      {l with a := i,b := j,pa := a.frame.toLocal (own.frame.toWorld l.pa),pb := b.frame.toLocal (other.frame.toWorld l.pb)}
    let level := if l.joint.motor ≤ 0 || own.fact? "on" == some "no" then 0 else
      let level := max (-1) (min 1 (w.stat l.a "throttle" 1))*(if 0 < own.base "draw" then min 1 (w.stat l.a "live" 1) else 1)
      if l.joint.burns == "" || 0 < own.level l.joint.burns || 0 < ((w.thing? l.b).map (·.level l.joint.burns)).getD 0 then level else 0
    for r in equations w k l' a b (values.getD k 0) level do
      rows := rows.push {r with da := a.twist r.ta,db := b.twist r.tb,ma := if a.mass ≤ 0 then 0 else 1/a.mass,mb := if b.mass ≤ 0 then 0 else 1/b.mass}
  let x := solve rows (guess.map (·.velocity)) (guess.map (·.spin)) n (min tries (2*rows.size + 10))
  -- One force and one torque for each body.
  let mut force := Array.replicate n ({} : Vec)
  let mut torque := Array.replicate n ({} : Vec)
  let mut use := Array.replicate links.size (({},{}) : Vec × Vec)
  for h : k in [0:rows.size] do
    let r := rows[k]
    let y := x.get! k/dt
    force := (force.modify r.a (· + r.n.scale y)).modify r.b (· - r.n.scale y)
    torque := (torque.modify r.a (· + r.ta.scale y)).modify r.b (· - r.tb.scale y)
    let moment := if r.n == {} then r.ta.scale y else {}
    use := use.modify r.link fun (f,t) => (f + r.n.scale y,t + moment)
    if r.motor then
      let l := links.getD r.link default
      if l.joint.burns != "" then
        let tank := if ((w.thing? l.a).map (·.level l.joint.burns)).getD 0 ≤ 0 then l.b else l.a
        out := out.push (.fill tank l.joint.burns (-(y*(r.speed (w.things.map (·.velocity)) (w.things.map (·.spin)))).abs*dt*l.joint.eats))
  for i in [0:n] do
    let f := force.getD i {}
    let t := torque.getD i {}
    if f != {} then out := out.push (.push i f)
    if 1e-9 < t.length then
      -- Two opposite forces make a torque.
      let e := t.unit.across
      let g := (t.cross e).scale 0.5
      let p := (w.things.getD i default).at_
      out := out ++ #[.push i g (some (p+e)),.push i (-g) (some (p-e))]
  -- Of the joints at one body only the one with the greatest load breaks in a tick.
  let mut next : Array Link := #[]
  for h : k in [0:links.size] do
    let l := links[k]
    let (f,t) := use.getD k ({},{})
    let now := if l.joint.strength ≤ 0 then 0 else (f.length + t.length/max 1e-6 l.joint.arm)/l.joint.strength
    next := next.push {l with pull := f.length,load := l.load + (now - l.load)*min 1 (dt/max dt memory)}
  let mut broken : List Nat := []
  for k in ((List.range next.size).filter fun k => 1 < (next.getD k default).load).mergeSort fun a b => (next.getD b default).load ≤ (next.getD a default).load do
    let l := next.getD k default
    if !broken.any fun m => let o := next.getD m default; [o.a,o.b].any fun i => i == l.a || i == l.b then broken := k :: broken
  for k in (cuts ++ broken).eraseDups do
    let l := next.getD k default
    let p := ((w.thing? l.a).map fun t => t.frame.toWorld l.pa).getD {}
    out := out ++ #[.tie l.a l.b l.joint.name (-(values.getD k 0)),.event {kind := "broke",who := some l.a,whom := some l.b,at_ := p,what := l.joint.name,amount := l.load}]
  return (out,(next.zipIdx.filter fun (_,k) => !cuts.contains k && !broken.contains k).map (·.1))

end Gamelib.World.Matter
