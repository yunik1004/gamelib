import Gamelib.Space.Blockout.Basic

/-! Roads, rails and walking ways with real sizes. A road is a list of straight pieces and arcs, or a list of corners.

`Road.lane` computes the start of each piece once. All questions go to the lane: the place at a distance, the bend, the nearest point, the stretch inside a circle, the travel time and the solids of the road.
Lengths are meters and angles are degrees. Distances run along the middle line and on the ground, so a slope does not make a piece longer. Places on lines and arcs come from exact formulas in floating-point numbers and not from samples.

Limits: a line meets an arc without a transition curve, the bank belongs to a whole piece, and no road turns over in the vertical. -/

namespace Gamelib
open Blockout (Vec)

/-- One part of a road. `turn` is the change of the direction and positive to the left. `rise` is the change of the height. The width changes evenly to `widthEnd`.
A positive `bank` lifts the right side, as in a fast corner to the left. `tag` is free for the ground, for example "sand". A piece without a length and with a turn is a sharp corner. -/
structure Road.Piece where
  length : Float
  turn : Float := 0
  rise : Float := 0
  width : Float := 2
  widthEnd : Option Float := none
  bank : Float := 0
  tag : String := ""
  deriving Repr, BEq, Inhabited

/-- `heading` is the direction of the first piece. Zero points along the first axis. -/
structure Road where
  start : Vec := {}
  heading : Float := 0
  pieces : List Road.Piece
  closed : Bool := false
  deriving Repr, BEq, Inhabited

namespace Road

/-- A straight piece. -/
def go (length : Float) (width : Float := 2) (rise : Float := 0) : Piece := {length, width, rise}
/-- A corner with the radius of its middle line. -/
def arc (radius turn : Float) (width : Float := 2) (rise : Float := 0) (bank : Float := 0) : Piece :=
  {length := radius*(Blockout.radians turn).abs, turn, width, rise, bank}

def degrees (radians : Float) : Float := radians*180/3.141592653589793
/-- The same angle between -180 and 180 degrees. -/
def wrap (angle : Float) : Float := angle - 360*((angle+180)/360).floor
def direction (heading : Float) : Vec := let a := Blockout.radians heading; ⟨a.cos,a.sin,0⟩

/-- The bend of the circle through three points on the ground, in one per meter. It is positive to the left and zero on a line. Use it for a line that a driver chooses. -/
def bend3 (a b c : Vec) : Float :=
  let (u,v,w) := ((b-a).flat,(c-b).flat,(c-a).flat)
  2*(u.x*v.y-u.y*v.x)/max 1e-9 (u.length*v.length*w.length)

/-- A place on a road. `slope` is the rise for each meter, and `bend` is one divided by the radius, positive to the left. `piece` is the position in the list of pieces. -/
structure Pose where
  at_ : Vec := {}
  heading : Float := 0
  slope : Float := 0
  bank : Float := 0
  bend : Float := 0
  width : Float := 0
  tag : String := ""
  piece : Nat := 0
  deriving Repr, BEq, Inhabited

/-- The place after `t` meters of a piece that starts at `p`. -/
def Piece.at_ (q : Piece) (p : Pose) (t : Float) : Pose :=
  let part := if q.length ≤ 0 then 1 else t/q.length
  let k := if q.length ≤ 0 then 0 else Blockout.radians q.turn/q.length
  let a := Blockout.radians p.heading
  let b := a+k*t
  let d : Vec := if k.abs < 1e-9 then ⟨t*a.cos,t*a.sin,0⟩ else ⟨(b.sin-a.sin)/k,(a.cos-b.cos)/k,0⟩
  {p with at_ := p.at_+d+⟨0,0,q.rise*part⟩, heading := p.heading+q.turn*part, slope := if q.length ≤ 0 then 0 else q.rise/q.length, bank := q.bank, bend := k
          width := q.width+(q.widthEnd.getD q.width-q.width)*part, tag := q.tag}

/-- The place after all pieces. -/
def ending (t : Road) : Pose := t.pieces.foldl (fun p q => q.at_ p q.length) {at_ := t.start, heading := t.heading}

/-- Why `closing` cannot close a road. -/
inductive Gap where
  /-- One of the two pieces is no straight piece, or both are the same one. -/
  | piece
  /-- Both pieces have the same or the opposite direction, so they cannot move the end to all places. -/
  | parallel
  /-- The end has another direction than the start. The number counts the degrees from the start to the end. -/
  | turn (degrees : Float)
  /-- The end is higher than the start by this many meters, or lower for a negative number. -/
  | rise (meters : Float)
  /-- The lengths that the two pieces would need. At least one of them is zero or less. -/
  | short (a b : Float)
  deriving Repr, BEq

/-- Change the lengths of the straight pieces `i` and `j` so that the road ends at its start, or tell why this is not possible. The heights and the directions must already close. -/
def closing (t : Road) (i j : Nat) : Except Gap Road := do
  let some a := t.pieces[i]? | throw .piece
  let some b := t.pieces[j]? | throw .piece
  if i == j || a.turn != 0 || b.turn != 0 then throw .piece
  let e := t.ending
  let turn := wrap (e.heading-t.heading)
  if 1e-3 < turn.abs then throw (.turn turn)
  let rise := e.at_.z-t.start.z
  if 1e-6 < rise.abs then throw (.rise rise)
  let d := (e.at_-t.start).flat
  let dir (n : Nat) := direction ({t with pieces := t.pieces.take n} : Road).ending.heading
  let (u,v) := (dir i,dir j)
  let det := u.x*v.y-u.y*v.x
  if det.abs < 1e-6 then throw .parallel
  let x := a.length+(d.y*v.x-d.x*v.y)/det
  let y := b.length+(d.x*u.y-d.y*u.x)/det
  if x ≤ 0 || y ≤ 0 then throw (.short x y)
  return {t with closed := true, pieces := (t.pieces.set i {a with length := x}).set j {b with length := y}}

/-- `closing` without the reason of a failure. -/
def close? (t : Road) (i j : Nat) : Option Road := (t.closing i j).toOption

/-- Join corners with lines and give each corner in between a radius. The radius gets smaller where a neighbor corner is too near. With the radius zero the corners are sharp. The heights change evenly on the lines.
With `closed` the last corner joins the first one, and the road starts in the middle of the first line. Two equal corners in a row count once. -/
def rounded (corners : List Vec) (radius : Float) (width : Float := 2) (closed : Bool := false) : Road := Id.run do
  let far (a b : Vec) := 1e-6 < (b-a).flat.length
  let l := corners.foldl (fun l c => match l with | [] => [c] | a :: _ => if far a c then c :: l else l) ([] : List Vec)
  let l := l.reverse
  let l := if closed && 1 < l.length && !(far (l.headD {}) (l.getLastD {})) then l.dropLast else l
  let some first := l[0]? | return {pieces := []}
  let some second := l[1]? | return {start := first, pieces := []}
  let l := if closed then let m := (first+second).scale 0.5; m :: l.drop 1 ++ [first,m] else l
  let angle (a b : Vec) := let d := b-a; degrees (d.y.atan2 d.x)
  let a := l.toArray
  let n := a.size
  let p (i : Nat) := a[i]?.getD {}
  -- The length that each corner takes away from the lines on both sides.
  let cut := (Array.range n).map fun i =>
    if i == 0 || n ≤ i+1 then 0 else
    let turn := wrap (angle (p i) (p (i+1)) - angle (p (i-1)) (p i))
    -- The first and the last line have only one corner.
    let room (j k : Nat) := (p k-p j).flat.length*(if j == 0 || k+1 == n then 1 else 0.5)
    min (radius*(Blockout.radians turn.abs/2).tan) (min (room (i-1) i) (room i (i+1)))
  let mut out : Array Piece := #[]
  for i in [0:n-1] do
    let (c,d) := (cut[i]?.getD 0,cut[i+1]?.getD 0)
    let long := (p (i+1)-p i).flat.length
    if 1e-9 < long-c-d then out := out.push {length := long-c-d, width, rise := (p (i+1)).z-(p i).z}
    else if (p (i+1)).z != (p i).z then out := out.push {length := 0, width, rise := (p (i+1)).z-(p i).z}
    if i+2 < n then
      let turn := wrap (angle (p (i+1)) (p (i+2)) - angle (p i) (p (i+1)))
      if 1e-6 < turn.abs then
        let r := if d ≤ 1e-9 then 0 else d/(Blockout.radians turn.abs/2).tan
        out := out.push {length := r*Blockout.radians turn.abs, turn, width}
  return {start := p 0, heading := angle (p 0) (p 1), pieces := out.toList, closed}

/-- Join corners with lines. The corners are sharp. -/
def through (corners : List Vec) (width : Float := 2) (closed : Bool := false) : Road := rounded corners 0 width closed

/-- A road with the start of each piece: the distance and the place. -/
structure Lane where
  road : Road
  legs : Array (Float × Pose × Piece)
  length : Float
  deriving Repr, Inhabited

/-- Compute the starts of all pieces. Do this once for each road. -/
def lane (t : Road) : Lane :=
  let (l,s,_) := t.pieces.foldl (init := ((#[] : Array (Float × Pose × Piece)),(0 : Float),({at_ := t.start, heading := t.heading} : Pose))) fun (l,s,p) q =>
    (l.push (s,{p with piece := l.size},q),s+max 0 q.length,q.at_ p q.length)
  {road := t, legs := l, length := s}

namespace Lane
variable (l : Lane)

/-- A distance on the road. A closed road starts again after its length, and an open one stops at its ends. -/
def fit (s : Float) : Float :=
  if l.length ≤ 0 then 0 else if l.road.closed then let r := s-l.length*(s/l.length).floor; if l.length ≤ r then 0 else r else max 0 (min l.length s)

/-- The piece at a distance. At a border it is the later one. -/
private def leg (s : Float) : Nat := Id.run do
  let mut lo := 0
  let mut hi := l.legs.size
  for _ in [0:40] do
    if hi ≤ lo+1 then break
    let m := (lo+hi)/2
    if (l.legs[m]?.getD default).1 ≤ s then lo := m else hi := m
  -- A sharp corner at the end has no length, so step back to a piece with one.
  while 0 < lo && (l.legs[lo]?.getD default).2.2.length ≤ 0 do lo := lo-1
  return lo

/-- The place at a distance. -/
def at_ (s : Float) : Pose :=
  let s := l.fit s
  match l.legs[l.leg s]? with
  | some (a,p,q) => q.at_ p (max 0 (min q.length (s-a)))
  | none => {at_ := l.road.start, heading := l.road.heading}

/-- The place `side` meters to the left of the middle line and `up` meters above the road. The bank tilts both directions, and the slope does not tilt them. -/
def point (s : Float) (side : Float := 0) (up : Float := 0) : Vec :=
  let p := l.at_ s
  let left := direction (p.heading+90)
  let b := Blockout.radians p.bank
  p.at_+left.scale (side*b.cos+up*b.sin)+⟨0,0,-side*b.sin+up*b.cos⟩

/-- The radius of the middle line. A straight piece has none. -/
def radius? (s : Float) : Option Float := let k := (l.at_ s).bend.abs; if k < 1e-9 then none else some (1/k)

/-- Meters from here to the end of the last piece in a row that `same` accepts, after the piece at this distance. -/
private def run (s : Float) (same : Piece → Piece → Bool) : Float := Id.run do
  let s := l.fit s
  let i := l.leg s
  let some (a,_,q) := l.legs[i]? | return 0
  let mut out := a+q.length-s
  for j in [1:l.legs.size] do
    if !l.road.closed && l.legs.size ≤ i+j then break
    let (_,_,r) := l.legs[(i+j)%l.legs.size]?.getD default
    if same q r then out := out+max 0 r.length else break
  return out

/-- Meters from here to the end of the bend with this direction, also over the start of a closed road. The answer is zero on a straight piece, and at most one round. -/
def left (s : Float) : Float := if (l.at_ s).bend == 0 then 0 else l.run s fun q r => 0 < r.turn*q.turn

/-- Meters from here to the end of the ground with the same tag, for example the rest of a gap or of the sand. It goes over the start of a closed road, and it is at most one round. -/
def tagLeft (s : Float) : Float := l.run s fun q r => q.tag == r.tag

/-- The way from `a` to `b`. On a closed road it is the shorter one and negative for the way back. -/
def ahead (a b : Float) : Float :=
  let d := l.fit b-l.fit a
  if !l.road.closed || l.length ≤ 0 then d else d-l.length*(d/l.length+0.5).floor

/-- The sum of all turns from `a` up to `b` without their signs, in degrees. A snake thus counts in full. On a closed road `b` can be greater than the length, for example after two rounds. -/
def turned (a b : Float) : Float :=
  let part (a b : Float) := l.legs.foldl (fun n (s,_,q) =>
    if q.length ≤ 0 then (if a < s && s ≤ b then n+q.turn.abs else n) else n+q.turn.abs*max 0 (min b (s+q.length)-max a s)/q.length) 0
  if b ≤ a then 0 else if !l.road.closed || l.length ≤ 0 then part a b else
  let rounds := ((b-a)/l.length).floor
  let x := l.fit a
  let y := x+(b-a)-rounds*l.length
  rounds*part (-1) (l.length+1)+(if y ≤ l.length then part x y else part x l.length+part (-1) (y-l.length))

/-- The nearest point of the middle line. `side` is the distance beside it and positive to the left. `gap` is the full distance with the height. -/
structure Near where
  s : Float
  side : Float
  gap : Float
  deriving Repr, BEq, Inhabited

/-- Distances on a leg at which the ground distance to `p` can be least. -/
private def feet (leg : Float × Pose × Piece) (p : Vec) : List Float :=
  let (_,a,q) := leg
  let dir := direction a.heading
  let d := (p-a.at_).flat
  if q.length ≤ 0 then [0] else
  let k := Blockout.radians q.turn/q.length
  if k.abs < 1e-9 then [max 0 (min q.length (d.dot dir))] else
  -- The angle around the middle of the circle, from the start of the arc and in its direction.
  let c := (direction (a.heading+90)).scale (1/k)
  let v := d-c
  if v.length < 1e-9 then [0] else
  let u := -c
  let s := if k < 0 then -1 else 1
  let φ := (s*(u.x*v.y-u.y*v.x)).atan2 (u.dot v)
  let t := (if φ < 0 then φ+2*3.141592653589793 else φ)/k.abs
  0 :: q.length :: if t ≤ q.length then [t] else []

/-- The nearest point of the road. On each piece it is the nearest point on the ground, and the height decides only between pieces, for example at a bridge. On a loop or at a bridge two parts of the road can be near. Give the last distance as `hint`, and the search looks only `window` meters ahead and back. A road without pieces answers with its start. -/
def nearest (p : Vec) (hint : Option Float := none) (window : Float := 20) : Near := Id.run do
  let mut best : Near := {s := 0, side := 0, gap := 1/0}
  let read (s : Float) : Near :=
    let q := l.at_ s
    let d := p-q.at_
    {s, side := (direction (q.heading+90)).dot d.flat, gap := d.length}
  let mut tries := l.legs.toList.flatMap fun e => (feet e p).map (e.1+·)
  if let some h := hint then
    tries := (tries ++ [l.fit (h-window),l.fit (h+window)]).filter fun s => (l.ahead h s).abs ≤ window+1e-6
  for s in tries do
    let n := read s
    if n.gap < best.gap then best := n
  return if tries.isEmpty then read 0 else best

/-- Join stretches that touch. -/
private def join (l : List (Float × Float)) : List (Float × Float) :=
  ((l.mergeSort fun a b => a.1 ≤ b.1).foldl (fun out (a,b) => match out with
    | (c,d) :: rest => if a ≤ d+1e-6 then (c,max b d) :: rest else (a,b) :: out
    | [] => [(a,b)]) ([] : List (Float × Float))).reverse

/-- The stretches of the middle line whose ground distance to `center` is at most `r`. The height does not count. A closed road can give one stretch at its end and one at its start for the same bow. -/
def covered (center : Vec) (r : Float) : List (Float × Float) := join (l.legs.toList.flatMap fun (s,a,q) =>
  let d := (center-a.at_).flat
  if q.length ≤ 0 || r < 0 then [] else
  let k := Blockout.radians q.turn/q.length
  let keep (x y : Float) := let (x,y) := (max 0 x,min q.length y); if x < y then [(s+x,s+y)] else []
  if k.abs < 1e-9 then
    let along := d.dot (direction a.heading)
    let off := r*r-(d.dot d-along*along)
    if off < 0 then [] else keep (along-off.sqrt) (along+off.sqrt)
  else
    let c := (direction (a.heading+90)).scale (1/k)
    let v := d-c
    let (rad,far) := (c.length,v.length)
    if far < 1e-9 then (if rad ≤ r then keep 0 q.length else []) else
    let x := (rad*rad+far*far-r*r)/(2*rad*far)
    if 1 < x then [] else if x ≤ -1 then keep 0 q.length else
    let u := -c
    let sg := if k < 0 then -1 else 1
    let mid := (sg*(u.x*v.y-u.y*v.x)).atan2 (u.dot v)
    let half := x.acos
    [-1,0,1,2].flatMap fun n => let m := mid+n*2*3.141592653589793; keep ((m-half)*rad) ((m+half)*rad))

/-- The length of all stretches. -/
def total (l : List (Float × Float)) : Float := (l.map fun (a,b) => b-a).sum

/-- Seconds from `a` to `b`. `speed` gives meters per second at each distance. The sum uses parts of at most `step` meters and the speed in the middle of each part. On a closed road `b` can be greater than the length, for example after two rounds. A speed of zero gives an endless time. -/
def time (speed : Float → Float) (a b : Float) (step : Float := 0.5) : Float :=
  let n := max 1 (Blockout.parts ((b-a)/step))
  if b ≤ a then 0 else (List.range n).foldl (fun t i => let d := (b-a)/n.toFloat; t+d/max 0 (speed (l.fit (a+(i.toFloat+0.5)*d)))) 0

/-- The free ground between a disc of radius `r` and the edge of the road at its nearest point. It is negative if the disc stands on the road. -/
def clear (p : Vec) (r : Float) : Float := let n := l.nearest p; n.gap-(l.at_ n.s).width/2-r

/-- The distances 0, `step`, 2·`step` and so on, without the end of the road. -/
def marks (step : Float) : List Float := if step ≤ 0 then [] else (List.range (Blockout.parts (l.length/step))).map fun i => i.toFloat*step

/-- The places at the marks in whole centimeters, for rules that calculate with whole numbers. -/
def grid (step : Float := 0.5) : Array (Int × Int × Int) :=
  let cm (x : Float) : Int := (x*100).round.toInt64.toInt
  ((l.marks step).map fun s => let p := (l.at_ s).at_; (cm p.x,cm p.y,cm p.z)).toArray

/-- Pairs of distances at which two parts of the road touch. Neighbors on one bend never count: half a circle is only 1.6 times as long as wide. `apart` asks for more meters of way between the two parts. A bridge needs at least `free` meters of height. `margin` is the space beside the road on each side, for example for rails. The check looks at each `step` meters. -/
def crossings (free : Float := 4) (apart : Float := 0) (step : Float := 1) (margin : Float := 0) : List (Float × Float) :=
  let ps := ((l.marks step).map fun s => (s,l.at_ s)).toArray
  (List.range ps.size).flatMap fun i => (List.range ps.size).filterMap fun j =>
    let ((s,a),(t,b)) := (ps[i]?.getD default,ps[j]?.getD default)
    let wide := (a.width+b.width)/2+2*margin
    if i < j && 3.2*wide+apart < (l.ahead s t).abs && (a.at_.z-b.at_.z).abs < free && (a.at_-b.at_).flat.length < wide then some (s,t) else none

/-- How to build a road from boxes. Boxes are `tile` meters long and `thick` meters thick, and their top is the road. `rail` is the height of a border on both sides, and zero means none. The road has no boxes on pieces with a tag in `skip`,
and no border next to the boxes in `gaps`. `edge` widens the road on both sides. -/
structure Build where
  tile : Float := 4
  thick : Float := 0.4
  edge : Float := 0
  rail : Float := 0
  gaps : List Nat := []
  skip : List String := []
  deriving Repr, Inhabited

/-- The road as solids. Boxes overlap a little in corners, so the ground has no gaps there. A sharp corner gets a square of the road width. -/
def solids (name : String) (b : Build := {}) : List Blockout.Solid :=
  if b.tile ≤ 0 then [] else
  let pieces := l.legs.toList.flatMap fun (s,p,q) =>
    let n := max 1 (Blockout.parts (q.length/b.tile-1e-6))
    if b.skip.contains q.tag then [] else if q.length ≤ 0 then (if q.turn == 0 then [] else [(p.at_,p.heading,p.slope,0.0,0.0,q.width,q.width)]) else (List.range n).map fun i =>
      let long := q.length/n.toFloat
      let m := l.at_ (s+(i.toFloat+0.5)*long)
      (m.at_,m.heading,m.slope,m.bank,m.bend,m.width,long)
  pieces.zipIdx.flatMap fun ((at_,heading,slope,bank,bend,width,long),i) =>
    let turns := [(⟨1,0,0⟩,-bank),(⟨0,1,0⟩,-degrees slope.atan),((⟨0,0,1⟩ : Vec),heading)]
    let wide := width+2*b.edge
    let frame := ({name := "", shape := .box {}, at_, turns} : Blockout.Solid).start
    let box (n : String) (side up : Float) (size : Vec) : Blockout.Solid := {name := s!"{name} {n}{i}", shape := .box size, at_ := frame.toWorld ⟨0,side,up⟩, turns}
    -- The outer side of a bend is longer than the middle line.
    let stretch (side : Float) := long*(1+slope*slope).sqrt*(1+side.abs*bend.abs)+0.02
    box "" 0 (-b.thick/2) ⟨stretch (wide/2),wide,b.thick⟩ ::
    if b.rail ≤ 0 || b.gaps.contains i then [] else
      [box "left " (wide/2) (b.rail/2) ⟨stretch (wide/2),0.3,b.rail⟩,box "right " (-wide/2) (b.rail/2) ⟨stretch (wide/2),0.3,b.rail⟩]

end Lane

inductive Issue where
  | empty
  /-- The piece has no length and no turn, a length below zero or a number that is not finite. -/
  | piece (i : Nat)
  | width (i : Nat)
  /-- The inner edge of the bend would run backwards. The number is the radius of the middle line. -/
  | tight (i : Nat) (radius : Float)
  /-- A closed road does not end where it starts. The numbers are meters and degrees. -/
  | open_ (gap turn : Float)
  deriving Repr, BEq

/-- Faults of a road. A sharp corner is allowed only with `sharp`. `Lane.crossings` finds parts that touch each other. -/
def issues (t : Road) (sharp : Bool := false) : List Issue :=
  (if t.pieces.all (·.length ≤ 0) then [.empty] else []) ++
  (t.pieces.zipIdx.flatMap fun (q,i) =>
    let ends := [q.width,q.widthEnd.getD q.width]
    let r := if q.turn == 0 then 1/0 else q.length/(Blockout.radians q.turn).abs
    (if [q.length,q.turn,q.rise,q.bank].all Float.isFinite && 0 ≤ q.length && (0 < q.length || (sharp && q.turn != 0)) then [] else [.piece i]) ++
    (if ends.all fun w => w.isFinite && 0 < w then [] else [.width i]) ++
    if 0 < q.length && r < ends.foldl max 0/2 then [.tight i r] else []) ++
  if !t.closed then [] else
    let e := t.ending
    let (gap,turn) := ((e.at_-t.start).length,(wrap (e.heading-t.heading)).abs)
    if gap ≤ 0.01 && turn ≤ 0.1 then [] else [.open_ gap turn]

end Gamelib.Road
