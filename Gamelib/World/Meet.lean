import Gamelib.World.Basic

/-! Where bodies meet, and what a ray meets. All shapes of `Blockout.Shape` work with each other. -/

namespace Gamelib.World
open Blockout (Vec Frame Shape boxContact parts)

/-- A ball at `p` touches a shape: the depth and the direction to the ball. -/
def ballMeets (s : Shape) (f : Frame) (p : Vec) (r : Float) : Option (Float × Vec) :=
  let (gap,n) := s.gap (f.toLocal p)
  if gap < r then some (r-gap,f.dir n) else none

/-- The contacts of a shape in frame `f` with a shape in frame `g`: the points, the directions to the first shape and the depths. Two boxes meet with their faces and edges.
Otherwise the balls or corners of one shape touch the other. `move` is the velocity of the first shape relative to the second one. -/
def meet (a : Shape) (f : Frame) (b : Shape) (g : Frame) (move : Vec) : Array (Vec × Vec × Float) :=
  match a,b with
  | .box s,.box r => match boxContact s f r g move with
    | some (n,_,points) => points.map fun (p,depth) => (p,n,depth)
    | none => #[]
  | _,_ =>
    let probe (a : Shape) (f : Frame) (b : Shape) (g : Frame) (turn : Float) : Array (Vec × Vec × Float) :=
      -- The balls of a flat cylinder are larger than the cylinder, so it uses points on its rims.
      let own : List (Vec × Float) := match a with
        | .cylinder k h => if 2*k ≤ h then a.probes else
          [-h/2,h/2].flatMap fun z => (⟨0,0,z⟩,0) :: (List.range 8).map fun (i : Nat) =>
            let u := i.real*0.7853981633974483; (⟨k*u.cos,k*u.sin,z⟩,0)
        | .hills cell h => (Shape.peaks cell h (f.toLocal g.at_) b.reach).map (·,0)
        | _ => a.probes
      let own : List (Vec × Float) := own ++ match a,b with | .box s,.hills cell _ => (s.along (cell/2)).map (·,0) | _,_ => []
      own.toArray.filterMap fun (q,r) =>
        let p := f.toWorld q
        -- The point lies on the surface of the ball, also if a fast ball is deep in the ground. Otherwise its spin after a bounce would be wrong.
        (ballMeets b g p r).map fun (depth,n) => (p - n.scale (r - (if 0 < r then min depth (0.1*r) else depth)/2),n.scale turn,depth)
    -- Round shapes look for the other one. A box and land also do that, because their corners can be the first to touch.
    let round (s : Shape) := s matches .ball _ | .capsule .. || match s with | .cylinder r h => 2*r ≤ h | _ => false
    if round a then probe a f b g 1 else if round b then probe b g a f (-1) else probe a f b g 1 ++ probe b g a f (-1)

/-- The way along a ray to a shape, up to `far`. The direction is a unit vector. -/
def rayShape (s : Shape) (f : Frame) (from_ dir : Vec) (far : Float) : Option (Float × Vec) := Id.run do
  let p := f.toLocal from_
  let d := f.dirLocal dir
  match s with
  | .box size =>
    let mut near : Float := -1e18
    let mut out : Float := 1e18
    let mut n : Vec := {}
    for (x,v,h,e) in [(p.x,d.x,size.x/2,Vec.mk 1 0 0),(p.y,d.y,size.y/2,Vec.mk 0 1 0),(p.z,d.z,size.z/2,Vec.mk 0 0 1)] do
      if v.abs < 1e-12 then
        if h < x.abs then return none
      else
        let a := (-h - x)/v
        let b := (h - x)/v
        let (a,b) := if a < b then (a,b) else (b,a)
        if near < a then near := a; n := if 0 < v then -e else e
        if b < out then out := b
    if out < near || out < 0 || far < near then return none
    return if near < 0 then some (0,-dir) else some (near,f.dir n)
  | _ =>
    -- Go on by the distance to the surface. For land the distance is only exact on a plane, so go by a part of it.
    let hills := s matches .hills ..
    let mut t : Float := 0
    for _ in [0:400] do
      let q := p + d.scale t
      let (gap,n) := s.gap q
      if gap < 0.002 then return some (t,f.dir n)
      -- Above a hole or outside of the land there is no distance.
      t := t + if hills then (if 1e8 < gap then 0.25 else max 0.01 (gap*0.5)) else max 0.002 gap
      if far < t then return none
    return none

@[inline] def Part.place (p : Part) (t : Thing) : Frame :=
  if p.frame == {} then t.frame else ⟨t.frame.toWorld p.frame.at_,t.frame.dir p.frame.ex,t.frame.dir p.frame.ey,t.frame.dir p.frame.ez⟩

/-- What a ray meets first. -/
structure Sight where
  id : Id
  way : Float
  at_ : Vec
  normal : Vec
  /-- The number of the part. -/
  part : Nat := 0
  deriving Repr, Inhabited

/-- The first body along a ray. `skip` leaves things out, for example the one who looks. Things that are not solid do not stop a ray unless `all` is set. -/
def ray (w : World) (from_ dir : Vec) (far : Float) (skip : Id → Bool := fun _ => false) (all : Bool := false) : Option Sight := Id.run do
  let mut best : Option Sight := none
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.parts.isEmpty || !(t.solid || all) then continue
    let most := (best.map (·.way)).getD far
    let c := t.frame.at_ - from_
    let r := t.reach
    let k := c.dot dir
    if k < -r || most + r < k || r*r < c.dot c - k*k || skip i then continue
    for h : k in [0:t.parts.size] do
      let p := t.parts[k]
      if let some (way,n) := rayShape p.shape (p.place t) from_ dir most then
        if best.all (way < ·.way) then best := some ⟨i,way,from_ + dir.scale way,n,k⟩
  return best

/-- Somebody at `i` sees the center of `j`: no other body lies between them. -/
def sees (w : World) (i j : Id) (far : Float := 1e6) : Bool := match w.thing? i,w.thing? j with
  | some a,some b =>
    let d := b.at_ - a.at_
    let n := d.length
    n ≤ far && (n < 1e-6 || (w.ray a.at_ (d.scale (1/n)) n (fun k => k == i || k == j)).isNone)
  | _,_ => false

/-- The things whose bodies come nearer than `far` to a place, the nearest first. -/
def near (w : World) (p : Vec) (far : Float) (keep : Id → Thing → Bool := fun _ _ => true) : Array (Id × Float) :=
  let l := w.things.zipIdx.filterMap fun (t,i) =>
    if t.gone || t.parts.isEmpty || far + t.reach < (t.at_ - p).length || !keep i t then none else
      let gap := t.parts.foldl (fun m q => min m (q.shape.gap ((q.place t).toLocal p)).1) 1e9
      if gap ≤ far then some (i,gap) else none
  l.qsort fun a b => a.2 < b.2 || a.2 == b.2 && a.1 < b.1

end Gamelib.World
