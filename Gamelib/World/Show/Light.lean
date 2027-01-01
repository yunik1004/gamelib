import Gamelib.Space.Viewpoint
import Gamelib.World.Show.Watch

/-! Light, smoke and sparks for the picture. Lamps, the sun, walls, fires and fans are the things and areas of the world, so a lamp on a cart moves with the cart, a door throws a shadow, and smoke
fills a hall below its roof and leaves through a window. Nothing here changes the world. A rule that needs light for a plant or a guard has its own law and can ask the same questions.

Limits: light goes straight and does not bounce, `sky` stands for the light of the whole sky. Smoke is an amount in cells. It keeps its total amount, rises, spreads and follows the air and the
bodies, but it has no swirls. Sparks are points that hit solid things and not each other. -/

namespace Gamelib.World.Show
open Blockout (Vec)

/-- The sun at a heading and a height in degrees. `sky` is the light that comes from everywhere. -/
structure Sun where
  heading : Float := 0
  height : Float := 50
  strength : Float := 1
  sky : Float := 0.2
  deriving Repr, BEq, Inhabited

/-- The sun for an hour of the day from 0 to 24. It rises at 6 and sets at 18. -/
def Sun.at_ (hour : Float) (noon : Float := 60) (strength : Float := 1) (sky : Float := 0.2) : Sun :=
  let u := Angle.radians ((hour - 6)*15)
  let h := noon*u.sin
  let day := max 0 (min 1 (h/10 + 0.5))
  {heading := (hour - 6)*15,height := h,strength := if h ≤ 0 then 0 else strength*(min 1 (h/20)),sky := 0.02 + sky*day}

/-- The part of the light that passes the areas between two places. `fog` gives the loss for each meter by the kind of the area, for example `smoke` with 0.5. -/
def passes (w : World) (fog : List (String × Float)) (a b : Vec) : Float :=
  let d := b - a
  w.areas.foldl (init := 1) fun k x => match fog.lookup x.kind with
    | none => k
    | some per =>
      -- The part of the way inside of the box.
      let cut (s : Float × Float) (p v at_ size : Float) : Float × Float :=
        if v.abs < 1e-9 then (if (p - at_).abs ≤ size/2 then s else (1,0)) else
          let (u,t) := ((at_ - size/2 - p)/v,(at_ + size/2 - p)/v)
          (max s.1 (min u t),min s.2 (max u t))
      let (u,t) := cut (cut (cut (0,1) a.x d.x x.at_.x x.size.x) a.y d.y x.at_.y x.size.y) a.z d.z x.at_.z x.size.z
      k*(-per*(max 0 (t - u))*d.length).exp

/-- The light of a lamp at a distance: one at the lamp and zero at its range. -/
def falloff (range way : Float) : Float := if range ≤ way then 0 else let u := 1 - (way/range)*(way/range); u*u

/-- The light at a place from the sun and from all things with the stat `glow`, which is the range in meters. The stat `beam` makes a spotlight along the first axis of the lamp with this whole angle
in degrees. With `normal`, a surface gets less light from the side. `skip` leaves out the thing that is lit. A lamp does not throw a shadow of itself. -/
def lit (w : World) (sun : Sun) (p : Vec) (normal : Option Vec := none) (fog : List (String × Float) := []) (skip : Id → Bool := fun _ => false) : Float := Id.run do
  let slope (d : Vec) : Float := match normal with | some n => max 0 (n.dot d) | none => 1
  -- A place on a surface must not lie in the shadow of this surface.
  let p := match normal with | some n => p + n.scale 0.01 | none => p
  let d := gaze_ sun.heading sun.height
  let mut out := sun.sky
  if 0 < sun.strength && 0 < slope d && clear w p (p + d.scale 1000) skip then out := out + sun.strength*slope d*passes w fog p (p + d.scale 1000)
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || skip i then continue
    let range := w.stat i "glow"
    let d := t.at_ - p
    let way := d.length
    if range ≤ way then continue
    let u := if way < 1e-6 then Vec.up else d.unit
    let beam := w.stat i "beam" 360
    if beam < 360 && 1e-6 < way && !(-u).within t.frame.ex (beam/2) then continue
    if slope u ≤ 0 || !clear w p t.at_ fun j => j == i || skip j || root w.things i == j && t.on.isSome then continue
    out := out + falloff range way*slope u*passes w fog p t.at_
  return out
where gaze_ (h a : Float) : Vec := let a := Angle.radians a; (Vec.heading h).scale a.cos + ⟨0,0,a.sin⟩

/-- Times at which a thing that the player must see is too dark: the thing, the first time and the light. `who` chooses the things. -/
def dark (reel : Array World) (sun : World → Sun) (who : State) (least : Float := 0.1) (fog : List (String × Float) := []) : List (Id × Float × Float) := Id.run do
  let mut out := #[]
  for w in reel do
    for (t,i) in w.things.zipIdx do
      if t.gone || t.parts.isEmpty || out.any (·.1 == i) || !who.holds w i t then continue
      let l := lit w (sun w) t.at_ none fog (· == i)
      if l < least then out := out.push (i,w.time,l)
  return out.toList

/-! ## Smoke -/

/-- A box of cells. `low` is its lowest corner, `cell` the size of a cell in meters and `n` the numbers of cells. `rise` is the speed of smoke upward in meters per second and `spread` the part of a
difference that evens out in a second. `thin` is the part that fades in a second. The border of the box is open. The amount that leaves counts in `Smoke.out`. -/
structure Air where
  low : Vec
  cell : Float := 1
  n : Nat × Nat × Nat
  rise : Float := 0.8
  spread : Float := 0.5
  thin : Float := 0
  deriving Repr, BEq, Inhabited

/-- `fixed` are the cells inside of things that never move. -/
structure Smoke where
  amount : Array Float
  fixed : Array Bool
  out : Float := 0
  deriving Repr, Inhabited

namespace Air
variable (a : Air)
/-- The number of cells. -/
def size : Nat := a.n.1*a.n.2.1*a.n.2.2
/-- The number of a cell in the arrays. -/
def index (x y z : Nat) : Nat := x + a.n.1*(y + a.n.2.1*z)
/-- The middle of a cell in the world. -/
def middle (x y z : Nat) : Vec := a.low + ⟨(x.real + 0.5)*a.cell,(y.real + 0.5)*a.cell,(z.real + 0.5)*a.cell⟩
/-- The cell of a place, if it lies in the box. -/
def cell? (p : Vec) : Option Nat :=
  let q := (p - a.low).scale (1/a.cell)
  if q.x < 0 || q.y < 0 || q.z < 0 then none else
  let (x,y,z) := (q.x.toUInt64.toNat,q.y.toUInt64.toNat,q.z.toUInt64.toNat)
  if x < a.n.1 && y < a.n.2.1 && z < a.n.2.2 then some (a.index x y z) else none

/-- Mark the cells whose middle lies in a solid thing. -/
private def fill (w : World) (keep : Id → Thing → Bool) (l : Array Bool) : Array Bool := Id.run do
  let mut l := l
  for (t,i) in w.things.zipIdx do
    if t.gone || !t.solid || t.parts.isEmpty || !keep i t then continue
    let r := t.reach
    let from_ (x low : Float) : Nat := Blockout.parts ((x - r - low)/a.cell - 1)
    let to (x low : Float) (n : Nat) : Nat := min n (Blockout.parts ((x + r - low)/a.cell + 1))
    for z in [from_ t.at_.z a.low.z:to t.at_.z a.low.z a.n.2.2] do
      for y in [from_ t.at_.y a.low.y:to t.at_.y a.low.y a.n.2.1] do
        for x in [from_ t.at_.x a.low.x:to t.at_.x a.low.x a.n.1] do
          let k := a.index x y z
          if !l.getD k false && t.parts.any fun p => (p.shape.gap ((p.place t).toLocal (a.middle x y z))).1 < 0 then l := l.set! k true
  return l

private def still (_ : Id) (t : Thing) : Bool := t.mass ≤ 0 && t.drive == .still && t.on.isNone

private def start (w : World) : Smoke := {amount := Array.replicate a.size 0,fixed := a.fill w still (Array.replicate a.size false)}

private def step (fires : List (String × Float)) (w : World) (s : Smoke) : Smoke := Id.run do
  let dt := w.tick
  let solid := a.fill w (fun i t => !still i t) s.fixed
  let mut now := s.amount
  -- What makes smoke: things with the stat `smoke`, and areas of these kinds.
  for (t,i) in w.things.zipIdx do
    if t.gone then continue
    let per := w.stat i "smoke"
    if 0 < per then
      -- A solid thing gives its smoke to the first open cell above it.
      let spot := (List.range 8).findSome? fun k : Nat => (a.cell? (t.at_ + (w.up t.at_).scale (k.real*a.cell))).filter fun c => !solid.getD c false
      if let some c := spot then now := now.modify c (· + per*dt)
  for x in w.areas do
    if let some per := fires.lookup x.kind then
      if let some c := a.cell? x.at_ then now := now.modify c (· + per*dt)
  let winds := w.areas.filter fun x => x.kind != "water" && x.flow != {}
  let bodies := w.things.filter fun t => !t.gone && !t.parts.isEmpty && 0.3 < t.velocity.length
  let (nx,ny,nz) := a.n
  let mut next := now
  let mut out := s.out
  for z in [0:nz] do
    for y in [0:ny] do
      for x in [0:nx] do
        let k := a.index x y z
        let m := now.getD k 0
        if m < 1e-9 then continue
        let p := a.middle x y z
        let wind := winds.foldl (fun v u => if u.holds w.gravity w.time p then v + u.flow else v) ((w.up p).scale a.rise)
        let v := bodies.foldl (fun v t => if (t.at_ - p).length < t.reach + a.cell/2 then v + t.velocity.scale 0.5 else v) wind
        let open_ (c : Nat) : Bool := !solid.getD c false
        -- The neighbors: inside of the box or not, the number of the cell and the speed toward it.
        let sides : List (Bool × Nat × Float) := [(x + 1 < nx,k+1,v.x),(0 < x,k-1,-v.x),(y + 1 < ny,k+nx,v.y),(0 < y,k-nx,-v.y),(z + 1 < nz,k+nx*ny,v.z),(0 < z,k-nx*ny,-v.z)]
        let flow : List Float := sides.map fun (inside,c,u) =>
          if inside && !open_ c then 0 else (max 0 u)*dt/a.cell + a.spread*dt*max 0 (m - if inside then now.getD c 0 else 0)/m
        let all : Float := flow.foldl (· + ·) 0
        let scale : Float := if 0.9 < all then 0.9/all else 1
        for (inside,c,_) in sides, f in flow do
          let q := m*f*scale
          if 0 < q then
            next := next.modify k (· - q)
            if inside then next := next.modify c (· + q) else out := out + q
  if 0 < a.thin then next := next.map (· *(1 - min 1 (a.thin*dt)))
  return {s with amount := next,out}

/-- The smoke of a world. `fires` gives for kinds of areas the amount of smoke in a second. The stat `smoke` of a thing gives the same for a thing. -/
def smoke (fires : List (String × Float) := [("fire",1)]) : View Smoke Smoke := ⟨a.start,fun w s => let s := step a fires w s; (s,s)⟩
end Air

/-- All smoke in the cells. -/
def Smoke.total (s : Smoke) : Float := s.amount.foldl (· + ·) 0
/-- The amount at a place for each cubic meter. -/
def Smoke.at_ (s : Smoke) (a : Air) (p : Vec) : Float := ((a.cell? p).map fun k => s.amount.getD k 0/(a.cell*a.cell*a.cell)).getD 0
/-- The part of the light that passes the smoke between two places. `per` is the loss for each meter and unit of smoke. -/
def Smoke.passes (s : Smoke) (a : Air) (p q : Vec) (per : Float := 1) : Float :=
  let d := q - p
  let n := max 1 (Blockout.parts (2*d.length/a.cell) 1000)
  let step := d.length/n.real
  (-per*step*(List.range n).foldl (fun m k => m + s.at_ a (p + d.scale ((k.real + 0.5)/n.real))) 0).exp

/-! ## Sparks -/

/-- A small piece of an effect. `weight` is a factor on gravity, `drag` the part of the speed that is lost in a second and `bounce` the part that a hit leaves. A piece with `bounce` zero ends at the
hit. -/
structure Spark where
  at_ : Vec
  velocity : Vec
  life : Float
  weight : Float := 1
  drag : Float := 0
  bounce : Float := 0
  name : String := ""
  deriving Repr, BEq, Inhabited

/-- One tick of all sparks. The second result holds the sparks that hit something, at the place of the hit and with the way off the surface as the velocity. Use it for marks on a wall or for a second
burst. -/
def fly (w : World) (l : Array Spark) : Array Spark × Array Spark := Id.run do
  let mut out := #[]
  let mut hits := #[]
  for s in l do
    let life := s.life - w.tick
    if life ≤ 0 then continue
    let v := (s.velocity + (w.pull s.at_).scale (s.weight*w.tick)).scale (max 0 (1 - s.drag*w.tick))
    let way := v.length*w.tick
    match if way < 1e-9 then none else w.ray s.at_ v.unit way with
    | none => out := out.push {s with at_ := s.at_ + v.scale w.tick,velocity := v,life}
    | some h =>
      hits := hits.push {s with at_ := h.at_,velocity := h.normal,life}
      if 0 < s.bounce then out := out.push {s with at_ := h.at_ + h.normal.scale 0.005,velocity := (v - h.normal.scale (2*v.dot h.normal)).scale s.bounce,life}
  return (out,hits)

/-- A view that adds the new sparks of each tick and moves the old ones. At most `most` sparks live. The oldest ones go first. -/
def sparks (new : World → Array Spark) (most : Nat := 2000) : View (Array Spark) (Array Spark) := ⟨fun _ => #[],fun w l =>
  let l := (fly w l).1 ++ new w
  let l := l.extract (l.size - most) l.size
  (l,l)⟩

end Gamelib.World.Show
