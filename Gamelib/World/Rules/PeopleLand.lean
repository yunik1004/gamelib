import Gamelib.Space.Continent.World
import Gamelib.World.Rules.PeopleBase

/-! Put a large land of `Continent` into the world, so that people, riders and armies walk on it. This file has no rule. It gives things and areas:

* `tiles` are pieces of ground with the heights of the land. Each one is a fixed thing of the kind `land`.
* `waters`, `grounds?` and `shutters` are boxes of water, of one kind of ground and of a zone that is still shut. `realms` are the boxes of a region.
* `places` and `roads` are things. A road is a row of things with the tie `road`, which the rule `marches` and the function `route` use, and a road also is a fact of each of them.

Use a `window` to load only the land near the players. The same land gives the same things.

Limits: a bridge is a dam with water on both sides, and boats do not pass it. The ground between the middles of four cells is even, so a small thing in one cell looks like a hill. An area is a box,
so its edge has steps. -/

namespace Gamelib.World.Rules.People.Land
open Gamelib.Blockout (Vec Shape)
open Gamelib.Continent (Ground Road)

/-- A part of the grid: the first cell and the size, to the east and to the north. -/
structure Window where
  x : Nat := 0
  y : Nat := 0
  wide : Nat
  deep : Nat
  deriving Repr, BEq, Inhabited

/-- The whole land. -/
def whole (g : Ground) : Window := {wide := g.across,deep := g.down}
/-- The cells within `far` meters of a place, moved to the grid of tiles with `size` cells. -/
def window (g : Ground) (p : Vec) (far : Float) (size : Nat := 32) : Window :=
  let side (x : Float) (most : Nat) : Nat × Nat :=
    let c := (max 1 g.cell).real*(max 1 size).real
    let a := (max 0 ((x - far)/c)).floor.toUInt64.toNat*max 1 size
    let b := (max 0 ((x + far)/c)).ceil.toUInt64.toNat*max 1 size
    (min a most,min b most - min a most)
  let ((x,wide),(y,deep)) := (side p.x g.across,side p.y g.down)
  {x,y,wide,deep}

/-- The height of the ground in the middle of a cell, in meters. A bridge lies half a meter over the water. -/
def height (g : Ground) (x y : Nat) : Float :=
  let i := min y (g.down-1)*g.across + min x (g.across-1)
  Float.ofInt (if g.made.getD i 0 == 2 then max (g.height.getD i 0) (g.water.getD i Continent.dry + 50) else g.height.getD i 0)/100
/-- The point of the ground below a place. Use it to put somebody on the land. -/
def surface (g : Ground) (x y : Float) : Vec :=
  let c := (max 1 g.cell).real
  let (u,v) := (max 0 (x/c + 0.5),max 0 (y/c + 0.5))
  let (i,j) := (u.floor,v.floor)
  let (s,t) := (u - i,v - j)
  let h (i j : Nat) : Float := height g (i-1) (j-1)
  let (i,j) := (i.toUInt64.toNat,j.toUInt64.toNat)
  ⟨x,y,(h i j*(1-s) + h (i+1) j*s)*(1-t) + (h i (j+1)*(1-s) + h (i+1) (j+1)*s)*t⟩

/-- The ground as pieces of `size` by `size` cells. -/
def tiles (g : Ground) (w : Window := whole g) (size : Nat := 32) (grip : Float := 1) : Array Thing := Id.run do
  let c := (max 1 g.cell).real
  let n := max 1 size
  let mut out := #[]
  for b in [0:(w.deep + n - 1)/n] do
    for a in [0:(w.wide + n - 1)/n] do
      let (x,y) := (w.x + a*n,w.y + b*n)
      let (p,q) := (min n (w.x + w.wide - x),min n (w.y + w.deep - y))
      let rows := (Array.range (q+1)).map fun j => (Array.range (p+1)).map fun i => height g (x + i - 1) (y + j - 1)
      out := out.push {name := s!"land {x} {y}",kind := "land",parts := #[{shape := .hills c rows,grip}],frame := {at_ := ⟨(x.real - 0.5)*c,(y.real - 0.5)*c,0⟩}}
  return out

/-- Cover all cells that have a label with few boxes of one label: first to the east, and then to the north. -/
def boxes [BEq α] (g : Ground) (w : Window) (label : Nat → Option α) : Array (α × Window) := Id.run do
  let mut used : Array Bool := .replicate (w.wide*w.deep) false
  let mut out := #[]
  let get (x y : Nat) : Option α := label ((w.y + y)*g.across + w.x + x)
  for y in [0:w.deep] do
    for x in [0:w.wide] do
      if used.getD (y*w.wide + x) true then continue
      let some l := get x y | continue
      let fits (u : Array Bool) (x y : Nat) : Bool := !u.getD (y*w.wide + x) true && get x y == some l
      let mut wide := 1
      while x + wide < w.wide && fits used (x + wide) y do wide := wide + 1
      let mut deep := 1
      while y + deep < w.deep && (List.range wide).all (fun k => fits used (x + k) (y + deep)) do deep := deep + 1
      for v in [0:deep] do for u in [0:wide] do used := used.setIfInBounds ((y + v)*w.wide + x + u) true
      out := out.push (l,{x := w.x + x,y := w.y + y,wide,deep})
  return out

private def area (g : Ground) (name kind : String) (b : Window) (low high : Float) : Area :=
  let c := (max 1 g.cell).real
  {name := s!"{name} {b.x} {b.y}",kind,at_ := ⟨(b.x.real + b.wide.real/2)*c,(b.y.real + b.deep.real/2)*c,(low + high)/2⟩,size := ⟨b.wide.real*c,b.deep.real*c,high - low⟩}

/-- Seas, lakes and rivers as areas of the kind `water`, `deep` meters deep. The ground ends them. -/
def waters (g : Ground) (w : Window := whole g) (deep : Float := 60) (density : Float := 1000) (drag : Float := 0.3) : Array Area :=
  (boxes g w fun i => if g.depth i == 0 || g.made.getD i 0 == 2 then none else some (g.water.getD i 0)).map fun (z,b) =>
    let z := Float.ofInt z/100
    {area g "water" "water" b (z - deep) z with density,drag}
/-- The kinds of ground in `names`, for example a wood that slows a march. Each area has the name of the ground as its kind. -/
def grounds? (g : Ground) (names : List String) (w : Window := whole g) : Array Area :=
  (boxes g w fun i => (g.covers[g.cover.getD i 0]?).bind fun c => if names.contains c.name then some c.name else none).map fun (n,b) => area g n n b (-1000) 9000
/-- The zones that stay shut for a player with these facts, each with its name as the kind. -/
def shutters (w : Continent.World) (held : List String := []) (v : Window := whole w.ground) : Array Area :=
  w.design.land.zones.toArray.zipIdx.flatMap fun (z,k) => if z.opens.any held.contains then #[] else
    (boxes w.ground v fun i => if (w.ground.zones.getD i 0).testBit k then some () else none).map fun (_,b) => area w.ground z.name z.name b (-1000) 9000
/-- The regions of the land, each with the kind `region` and with its name at the beginning of the name. Sea does not count. -/
def realms (w : Continent.World) (v : Window := whole w.ground) : Array Area :=
  (boxes w.ground v fun i => if w.ground.land i then w.region[i]? else none).map fun (k,b) => area w.ground ((w.design.regions[k]?.map (·.name)).getD "") "region" b (-1000) 9000
/-- The region at a place, by the areas of `realms`. -/
def realm? (w : World) (p : Vec) : Option String := ((w.areasAt "region" p)[0]?).map fun a => " ".intercalate ((a.name.splitOn " ").dropLast.dropLast)

/-- The points of all roads where a way can turn: their corners, their ends, where two roads meet or cross, and the nearest point for each place of `stops` within `join` meters. Each point has the
names of its roads, and the pairs are the parts of the roads. Two points closer than half of `near` meters are one point. -/
def crossings (roads : List Road) (near : Float := 40) (stops : List (Float × Float) := []) (join : Float := 400) : Array (Float × Float × List String) × Array (Nat × Nat) := Id.run do
  let num (p : Int × Int) : Float × Float := (Float.ofInt p.1,Float.ofInt p.2)
  let far (p q : Float × Float) : Float := ((p.1-q.1)^2 + (p.2-q.2)^2).sqrt
  let parts := roads.flatMap fun r => (r.points.zip (r.points.drop 1)).map fun (a,b) => (r.name,num a,num b)
  -- The part of a road at a place: how far along it, and the distance.
  let along (a b e : Float × Float) : Float × Float :=
    let d := (b.1-a.1,b.2-a.2)
    let s := max 0 (min 1 (((e.1-a.1)*d.1 + (e.2-a.2)*d.2)/max 1e-9 (d.1*d.1 + d.2*d.2)))
    (s,far e (a.1 + s*d.1,a.2 + s*d.2))
  let joins := stops.filterMap fun e => (parts.zipIdx.foldl (init := (none : Option (Float × Nat × Float))) fun m ((_,a,b),k) =>
    let (s,d) := along a b e; if d ≤ join && m.all (d < ·.1) then some (d,k,s) else m).map (·.2)
  let mut nodes : Array (Float × Float × List String) := #[]
  let mut pairs : Array (Nat × Nat) := #[]
  for ((name,a,b),k) in parts.zipIdx do
    let d := (b.1-a.1,b.2-a.2)
    let mut on : Array (Float × (Float × Float)) := #[(0,a),(1,b)] ++ ((joins.filter (·.1 == k)).map fun (_,s) => (s,(a.1 + s*d.1,a.2 + s*d.2))).toArray
    for (other,p,q) in parts do
      if other == name then continue
      -- An end of the other road on this part.
      for e in [p,q] do
        let (s,x) := along a b e
        if 0 < s && s < 1 && x ≤ near then on := on.push (s,e)
      let f := (q.1-p.1,q.2-p.2)
      let det := d.1*f.2 - d.2*f.1
      if 1e-9 < det.abs then
        let s := ((p.1-a.1)*f.2 - (p.2-a.2)*f.1)/det
        let t := ((p.1-a.1)*d.2 - (p.2-a.2)*d.1)/det
        if 0 < s && s < 1 && 0 < t && t < 1 then on := on.push (s,(a.1 + s*d.1,a.2 + s*d.2))
    let mut last : Option Nat := none
    for (_,p) in on.qsort fun x y => x.1 < y.1 do
      let k := match nodes.findIdx? fun (x,y,_) => far p (x,y) ≤ near/2 with
        | some k => k
        | none => nodes.size
      nodes := if k == nodes.size then nodes.push (p.1,p.2,[name]) else nodes.modify k fun (x,y,l) => (x,y,if l.contains name then l else l ++ [name])
      if let some j := last then if j != k && !pairs.contains (j,k) && !pairs.contains (k,j) then pairs := pairs.push (j,k)
      last := some k
  return (nodes,pairs)

private def marker (size : Vec) (solid : Bool) : Array Part := #[{shape := .box size,grip := if solid then 1 else 0}]
private def words (l : List String) : String := ",".intercalate l

/-- The places of the land as things: the name, the kind, the stat `level`, the goods of the first visit, and the facts `needs`, `grants` and `region`. A tall place is a solid tower, and each other
one is a small mark that lets others pass. A place without a cell is not in the list. -/
def places (w : Continent.World) : Array Thing := (w.places.zip w.spots).filterMap fun (p,s) => if w.ground.size ≤ s then none else
  let (x,y) := w.ground.middle s
  let q := surface w.ground (Float.ofInt x) (Float.ofInt y)
  let tall := p.tall.real
  let body := marker (if 0 < p.tall then ⟨6,6,tall⟩ else ⟨1,1,1⟩) (0 < p.tall)
  let facts := [("needs",words p.needs),("grants",words p.grants),("region",(w.regionOf s).name)]
  some {name := p.name,kind := p.kind,solid := 0 < p.tall,parts := body,frame := {at_ := q + ⟨0,0,max 1 tall/2⟩},stats := [("level",p.level.real)],goods := p.gains,facts}

/-- The places, and then the points of the roads. The list stands in the world from the number `first` on. Each point has its road names in the fact `road`, and the value of its ties is 100 by the
pace of the road in percent. A place has a tie to the nearest point of a road within `near` meters. -/
def network (w : Continent.World) (first : Id) (near : Float := 400) : Array Thing := Id.run do
  let g := w.ground
  let spots := places w
  let (nodes,pairs) := crossings w.design.land.roads g.cell.real (spots.toList.map fun t => (t.at_.x,t.at_.y)) near
  let base := first + spots.size
  let pace (names : List String) : Float := 100/max 1 (names.foldl (fun m n => max m (((w.design.land.roads.find? (·.name == n)).bind fun r =>
    w.design.land.covers.find? (·.name == r.cover)).map (·.walk.real) |>.getD 0)) 0)
  let mut out := spots.map fun t =>
    let best := nodes.zipIdx.foldl (init := (none : Option (Float × Nat))) fun b ((x,y,_),k) => let d := (Vec.flat (t.at_ - ⟨x,y,0⟩)).length; if d ≤ near && b.all (d < ·.1) then some (d,k) else b
    match best with | some (_,k) => {t with ties := [(base + k,"road",1)]} | none => t
  for ((x,y,names),k) in nodes.zipIdx do
    let ties := (pairs.toList.filter (·.1 == k)).map fun (_,j) => (base + j,"road",pace (names.filter ((nodes[j]?.map (·.2.2)).getD []).contains))
    out := out.push {name := s!"road {k}",kind := "road",solid := false,parts := marker ⟨1,1,1⟩ false,frame := {at_ := surface g x y + ⟨0,0,0.5⟩},facts := [("road",words names)],ties}
  return out

/-- A world with the land, its water, its places and its roads. Add the people to `things`, and other areas to `areas`. -/
def world (w : Continent.World) (size : Nat := 32) : World :=
  let land := tiles w.ground (size := size)
  {things := land ++ network w land.size,areas := waters w.ground}

end Gamelib.World.Rules.People.Land
