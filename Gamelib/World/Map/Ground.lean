import Gamelib.Space.Viewpoint
import Gamelib.World.Rules.FightWay

/-! The ground of a world as a net of places in meters: where somebody can go, how long the ways are, which places see each other, when two sides meet first, and how large a clue is on the screen.
The net comes from the real solids with the real body, so it changes with each wall, door and stair.

Limits: the net shows the world at one moment. It sees no lift and no ferry, and people do not stand in the way. Places have a distance of `cell` meters, so a way is up to an eighth longer than the
best one, and a gap that is narrower than a cell can be missed. A leap over a gap counts the height and the width of a jump, and one free line. Only a run with the real rules is certain, see
`Map.Run`. The grid lies in the first two axes, so there is no net around a small planet. -/

namespace Gamelib.World.Map
open Blockout (Vec)
open Rules.Fight (Legs)

/-- `places` lie under the feet. `links` gives the numbers of the next places with the cost in meters. With `cut` the net stopped at its limit. -/
structure Ground where
  cell : Float
  legs : Legs
  places : Array Vec
  links : Array (Array (Nat × Float))
  cut : Bool := false
  deriving Inhabited

private abbrev Key := Int × Int × Int
private def key (cell : Float) (p : Vec) : Key := ((p.x/cell).round.toInt64.toInt,(p.y/cell).round.toInt64.toInt,((p.z + 0.0137)*4).floor.toInt64.toInt)

/-- A step to the next place, or two half ones, because a stair can rise twice on the way. -/
private def walk (w : World) (legs : Legs) (p : Vec) (x y : Float) : Option (Vec × Float) := legs.step? w p x y <|> do
  let (m,c) ← legs.step? w p ((p.x + x)/2) ((p.y + y)/2)
  let (q,d) ← legs.step? w m x y
  some (q,c + d)

/-- All places that the body reaches from `from_`, which are places under the feet. It walks, steps, drops and jumps up as `legs` say. With `leap` it also jumps over gaps of up to so many meters. -/
def ground (w : World) (legs : Legs) (from_ : List Vec) (cell : Float := 1) (leap : Float := 0) (most : Nat := 20000) : Ground := Id.run do
  let snap (x : Float) : Float := (x/cell).round*cell
  let mut map : Std.HashMap Key Nat := {}
  -- The numbers of the places above each other.
  let mut piles : Std.HashMap (Int × Int) (List Nat) := {}
  let mut places : Array Vec := #[]
  let mut links : Array (Array (Nat × Float)) := #[]
  for p in from_ do
    -- The start can lie between the places of the net, and a wall can stand at the next one.
    for (x,y) in ([(0,0),(1,0),(-1,0),(0,1),(0,-1)] : List (Float × Float)) do
      let q : Vec := ⟨snap p.x + x*cell,snap p.y + y*cell,p.z⟩
      let found := if (q - p).flat.length < 0.01 then (legs.ground? w q.x q.y q.z).map (·.1) else (legs.step? w p q.x q.y).map (·.1)
      if let some q := found then
        let k := key cell q
        if map[k]?.isNone then
          map := map.insert k places.size
          piles := piles.insert (k.1,k.2.1) (places.size :: piles.getD (k.1,k.2.1) [])
          places := places.push q
          links := links.push #[]
        break
  let mut i := 0
  let mut edges : Array Nat := #[]
  let mut done := 0
  -- Walk as far as possible, then leap from the edges, then walk on.
  for _ in [0:200] do
    while i < places.size && places.size < most do
      let p := places.getD i {}
      let mut out := #[]
      for (x,y) in ([(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)] : List (Float × Float)) do
        let some (q,c) := walk w legs p (p.x + x*cell) (p.y + y*cell) | continue
        let k := key cell q
        match map[k]? with
        | some j => out := out.push (j,c)
        | none =>
          map := map.insert k places.size
          piles := piles.insert (k.1,k.2.1) (places.size :: piles.getD (k.1,k.2.1) [])
          out := out.push (places.size,c)
          places := places.push q
          links := links.push #[]
      if out.size < 8 || out.any fun (j,_) => (places.getD j {}).z < p.z - legs.step then edges := edges.push i
      links := links.set! i out
      i := i+1
    if leap ≤ 0 || done == edges.size then break
    let n := Blockout.parts (leap/cell) 20
    for e in [done:edges.size] do
      let m := edges.getD e 0
      let p := places.getD m {}
      let mut out := links.getD m #[]
      for a in [0:2*n+1] do
        for b in [0:2*n+1] do
          let d : Vec := ⟨(a.real - n.real)*cell,(b.real - n.real)*cell,0⟩
          let far := d.length
          if far < 1.6*cell || leap < far then continue
          -- The ground on the other side, or a place that a walk has already found.
          let some (q,_) := legs.ground? w (p.x + d.x) (p.y + d.y) p.z | continue
          if legs.jump + 0.05 < q.z - p.z then continue
          let k := key cell q
          if (map[k]?).any fun j => out.any (·.1 == j) then continue
          -- A jump only makes sense if the straight walk is not possible.
          if legs.straight w p q cell then continue
          let up : Vec := ⟨0,0,legs.low + legs.jump/2⟩
          let way := q - p
          if (w.ray (p + up) way.unit way.length fun k => (w.things[k]?).any fun t => 0 < t.legs || !t.solid).isSome then continue
          match map[k]? with
          | some j => out := out.push (j,far + 1)
          | none =>
            map := map.insert k places.size
            piles := piles.insert (k.1,k.2.1) (places.size :: piles.getD (k.1,k.2.1) [])
            out := out.push (places.size,far + 1)
            places := places.push q
            links := links.push #[]
      links := links.set! m out
    done := edges.size
  return {cell,legs,places,links,cut := i < places.size}

namespace Ground
variable (g : Ground)

/-- The place of the net next to a point, at most `far` meters away. -/
def at_ (p : Vec) (far : Float := 1.5*g.cell) : Option Nat := (g.places.zipIdx.foldl (init := (none : Option (Float × Nat))) fun b (q,i) =>
  let d := (q - p).length
  if d ≤ far && b.all (d < ·.1) then some (d,i) else b).map (·.2)

/-- All places in some part of the world, for example in an area. -/
def inside (holds : Vec → Bool) : List Vec := g.places.toList.filter holds

/-- Meters from the nearest of the `goals` to each place, or from each place to the nearest goal with `back`. A drop makes the two different. Places without a way have 1e18. -/
def far (goals : List Vec) (back : Bool := false) : Array Float := Id.run do
  let n := g.places.size
  let links := if !back then g.links else Id.run do
    let mut out : Array (Array (Nat × Float)) := Array.replicate n #[]
    for h : i in [0:g.links.size] do
      for (j,c) in g.links[i] do out := out.modify j (·.push (i,c))
    return out
  let mut best : Array Float := Array.replicate n 1e18
  -- Places wait in rows of a quarter of a cell by their distance.
  let mut rows : Array (Array (Nat × Float)) := #[#[]]
  for p in goals do
    if let some i := g.at_ p then
      best := best.set! i 0
      rows := rows.modify 0 (·.push (i,0))
  let mut r := 0
  while r < rows.size do
    let row := rows.getD r #[]
    if row.isEmpty then r := r+1; continue
    rows := rows.set! r #[]
    for (i,d) in row do
      if best.getD i 0 < d then continue
      for (j,c) in links.getD i #[] do
        let e := d + c
        if e < best.getD j 0 then
          best := best.set! j e
          let k := max r (min 1000000 (4*e/g.cell).toUInt64.toNat)
          if rows.size ≤ k then rows := rows ++ Array.replicate (k + 1 - rows.size) #[]
          rows := rows.modify k (·.push (j,e))
  return best

/-- The shortest way with its length in meters. -/
def way (from_ to : Vec) : Option (List Vec × Float) := do
  let field := g.far [to] true
  let i ← g.at_ from_
  let all := field.getD i 1e18
  if 1e18 ≤ all then none else
  let mut out := [g.places.getD i {}]
  let mut k := i
  for _ in [0:g.places.size] do
    if field.getD k 0 ≤ 0 then break
    let (j,_) := (g.links.getD k #[]).foldl (init := (k,1e18)) fun (b : Nat × Float) (j,c) => if c + field.getD j 1e18 < b.2 then (j,c + field.getD j 1e18) else b
    k := j
    out := g.places.getD k {} :: out
  some (out.reverse,all)

/-- Meters of the shortest way from each mark to each other one. A pair without a way is missing. -/
def lengths (marks : List (String × Vec)) : List (String × String × Float) := marks.flatMap fun (a,p) =>
  let field := g.far [p]
  marks.filterMap fun (b,q) => if a == b then none else do
    let d ← field[← g.at_ q]?
    if d < 1e18 then some (a,b,d) else none

/-- The part that a mark cannot reach. -/
def missing (from_ : Vec) (marks : List (String × Vec)) : List String :=
  let field := g.far [from_]
  marks.filterMap fun (b,q) => if (g.at_ q).any (field.getD · 1e18 < 1e18) then none else some b

/-- Every second, third or later place, so that at most `n` are left. -/
private def thin (l : List Vec) (n : Nat) : List Vec := let k := (l.length + n - 1)/max 1 n; (l.zipIdx.filter (·.2 % max 1 k == 0)).map (·.1)

/-- Which parts of a map see each other: somebody who stands in one part sees somebody in the other one. Each part gives its places, for example those of `inside`. `eye` is the height of the eyes, and
at most `most` places of each part count. -/
def views (_g : Ground) (w : World) (parts : List (String × List Vec)) (eye : Float := 1.6) (most : Nat := 40) : List (String × String) :=
  let up : Vec := ⟨0,0,eye⟩
  let parts := parts.map fun (n,l) => (n,thin l most)
  parts.zipIdx.flatMap fun ((a,l),i) => (parts.drop (i+1)).filterMap fun (b,r) =>
    if l.any fun p => r.any fun q => Viewpoint.clear w (p + up) (q + up) then some (a,b) else none

/-- The first moment at which two sides can see each other if both run at once from their starts: the seconds and the places of both. `speed` is in meters per second. The search looks at each second
place in both directions, so the real contact can be a little earlier. -/
def contact? (w : World) (a b : List Vec) (speed : Float) (eye : Float := 1.6) : Option (Float × Vec × Vec) := Id.run do
  let up : Vec := ⟨0,0,eye⟩
  let even (p : Vec) : Bool := let k := key g.cell p; k.1 % 2 == 0 && k.2.1 % 2 == 0
  let reach (l : List Vec) : Array (Float × Vec) := ((g.far l).zip g.places |>.filter fun (d,p) => d < 1e18 && (even p || d ≤ 0)).qsort fun x y => x.1 < y.1
  let (a,b) := (reach a,reach b)
  let mut i := 0
  let mut j := 0
  -- Take the places of both sides in the order of their times. A new place meets all earlier ones of the other side.
  while i < a.size || j < b.size do
    if j ≥ b.size || i < a.size && (a.getD i default).1 ≤ (b.getD j default).1 then
      let (d,p) := a.getD i default
      for k in [0:j] do
        let (_,q) := b.getD k default
        if Viewpoint.clear w (p + up) (q + up) then return some (d/speed,p,q)
      i := i+1
    else
      let (d,q) := b.getD j default
      for k in [0:i] do
        let (_,p) := a.getD k default
        if Viewpoint.clear w (p + up) (q + up) then return some (d/speed,p,q)
      j := j+1
  return none

/-- How large somebody can see a thing of some height who looks at it from a place of the net: the lines of the picture that it fills at best, and the place. The eyes come at most `reach` meters near.
`tall` is the angle of the picture, and `lines` its height. Nothing means that no place shows the thing. -/
def clue? (w : World) (thing : Vec) (height : Float) (reach : Float := 2) (eye : Float := 1.55) (tall : Float := 60) (lines : Float := 1080) : Option (Float × Vec) :=
  g.places.foldl (init := none) fun b p =>
    let at_ := p + ⟨0,0,eye⟩
    let d := (thing - at_).length
    if reach < d then b else
    let size := ({at_,aim := thing,tall} : Viewpoint).fills thing height*lines
    if b.all (·.1 < size) && Viewpoint.clear w at_ (thing + (at_ - thing).unit.scale (min d 0.02)) then some (size,p) else b

end Ground
end Gamelib.World.Map
