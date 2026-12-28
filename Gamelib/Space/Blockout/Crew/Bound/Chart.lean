import Gamelib.Core.Decimal
import Gamelib.Space.Blockout.Crew.Bound.Ground

/-! Turn a level into the finite map of `Crew.bound`. It allows at least each move that the engine allows. `Site` holds the cells and `Ground` the flights. -/

namespace Gamelib.Blockout.Crew

namespace Bound

/-! ## Places of interest -/

/-- The cells in which a player does something: takes an item, presses a plate or stands in the finish. `sights` holds for each power the owner, the solid and the cells from which the
owner reaches it. -/
private structure Goals where
  items : List (Nat × List Nat)
  pads : List (Nat × List Nat)
  ends : List Nat
  sights : List (Nat × Power × Nat × List Nat)

/-- The cells from which the owner `j` reaches the solid `i` at some moment of its movement. -/
private def Cells.sight (x : Cells) (j : Nat) (p : Power) (i : Nat) : List Nat :=
  let s := x.solid i
  let far := match s.drive with | .path stops .. => stops.toList | _ => []
  let spots := (({} : Vec) :: far).map (s.start.at_ + ·)
  let a : Vec := spots.foldl (fun (m v : Vec) => ⟨min m.x v.x,min m.y v.y,min m.z v.z⟩) s.start.at_
  let b : Vec := spots.foldl (fun (m v : Vec) => ⟨max m.x v.x,max m.y v.y,max m.z v.z⟩) s.start.at_
  let v := half s
  x.lowest <| (List.range x.grid.count).filter fun k => x.free k &&
    let q := x.grid.middle k + Vec.mk 0 0 ((x.bodies.getD j default).height/2)
    let d := fun (x low high : Float) => max 0 (max (low-x) (x-high))
    let off := Vec.mk (d q.x (a.x-v.x) (b.x+v.x)) (d q.y (a.y-v.y) (b.y+v.y)) (d q.z (a.z-v.z) (b.z+v.z))
    (moves s && !(s.drive matches .path ..)) || off.length ≤ p.reach + x.grid.half + 0.03

private def Goals.of (x : Cells) : Goals where
  items := ((List.range x.level.solids.size).filter fun i => (x.solid i).kind matches .item ..).map fun i => (i,x.lowest (x.touch x.grid x.state i))
  pads := x.plates.map fun i => (i,x.lowest <| (x.near x.grid i (x.wide+x.cell)).filter fun k => x.free k && ((x.grid.middle k).z - x.top i).abs ≤ x.cell && x.over i k)
  ends :=
    let z := x.crew.finish
    let e := x.cell/2
    x.lowest <| (List.range x.grid.count).filter fun k => x.free k && let p := x.grid.middle k
      (p.x-z.at_.x).abs ≤ z.size.x/2 + e && (p.y-z.at_.y).abs ≤ z.size.y/2 + (if x.side then 0 else e) && (p.z-z.at_.z).abs ≤ z.size.z/2 + e
  sights := (owners x.crew .show_ ++ owners x.crew .hide ++ owners x.crew .pin).map fun (j,p,i) => (j,p,i,x.sight j p i)

/-- For each ground and each number of friends below, whether one more friend gives a new ground or a new cell of interest. -/
private def Flights.gains (x : Flights) (goals : Goals) : Array (List Bool) :=
  let interest := once ((goals.items ++ goals.pads).flatMap (·.2) ++ goals.sights.flatMap (·.2.2.2) ++ goals.ends ++ (x.doorSides ++ x.pressSides).flatMap fun s => s.2.flatMap (·.2))
  let feet := List.range x.feet.size
  let reached (f k : Nat) : Array Bool :=
    let p : Post := {part := .room 0, foot := f, lift := k}
    (feet.map fun b => x.lands p b 0 || (k = 0 && b = f)).toArray ++ (feet.map fun b => x.lands p b x.wider || (k = 0 && b = f)).toArray ++ (interest.map (x.reaches p)).toArray
  (feet.map fun f =>
    let l := (List.range (x.friends+1)).map (reached f)
    l.zipIdx.map fun (now,k) => some now != l[k-1]?).toArray

/-! ## Posts and links -/

/-- The posts in the order in which the search finds them. -/
private structure Atlas where
  posts : Array Post := #[]
  known : Std.HashMap Post Nat := ∅

private def Atlas.add (a : Atlas) (p : Post) : Atlas :=
  if a.known.contains p then a else
  let n := a.posts.size
  {posts := a.posts.push p,known := a.known.insert p n}

private def Atlas.number (a : Atlas) (p : Post) : Nat := a.known.getD p 0

/-- A link between two posts. -/
private inductive Link where
  | land
  /-- A landing on the head of a friend. -/
  | mount
  /-- A change of the part. -/
  | enter
  /-- A jump from the heads of friends. -/
  | lift

/-- The posts of the players at the start. A player can also start on the heads of friends. -/
private def Flights.starts (x : Flights) : Except Unknown (Atlas × List (Nat × Nat)) := do
  let mates := x.crew.mates
  let mut atlas : Atlas := {}
  let mut start : List (Nat × Nat) := []
  for (m,j) in mates.zipIdx do
    let some k := x.grid.key? (m.start + ⟨0,0,min 0.02 (x.cell/4)⟩) | throw (.start m.name)
    let part : Part := if 0 < x.label.getD k 0 then .room (x.label.getD k 0) else
      match (x.below.find? fun (_,l) => l.contains k) with | some (i,_) => .press i 0 true | none => .room 0
    if part == .room 0 then throw (.start m.name)
    let column := mates.filter fun o => o.start.z < m.start.z && (o.start - m.start).flat.length < 2*x.wide
    let stacked := column.any fun o => (o.start.z + o.body.height - m.start.z).abs ≤ 0.1
    let depth := column.foldl (fun h o => min h o.start.z) m.start.z
    let some f := (x.feetOf part).find? (fun f => let o := x.foot f
      o.gift.isNone && ((if stacked then depth else m.start.z) - o.top).abs ≤ 0.1 && o.off m.start m.start ≤ 0) | throw (.start m.name)
    let p : Post := {part, foot := f}
    atlas := atlas.add p
    start := start ++ [(j,atlas.number p)]
  return (atlas,start)

/-- The posts that a player can get to from `p` with one move. `gains` comes from `Flights.gains`. -/
private def Flights.leave (x : Flights) (gains : Array (List Bool)) (p : Post) : List (Post × Link) := Id.run do
  let next := x.next p.part
  let fresh (b : Nat) : Bool := b != p.foot || 0 < p.lift
  let mut out : List (Post × Link) := []
  for (q,l) in next do
    if l.any (x.reaches p) then out := ({p with part := q},.enter) :: out
  for b in x.feetOf p.part do
    if fresh b && x.lands p b 0 then out := ({part := p.part,foot := b},.land) :: out
  -- A flight through a door or past a press can end in the next room.
  if !(p.part matches .room _) then
    for (q,_) in next do
      if q matches .room _ then for b in x.feetOf q do if x.lands p b 0 then out := ({part := q,foot := b},.land) :: out
  if 0 < x.friends then
    for b in List.range x.feet.size do
      let own := (x.foot b).part == body p.part
      if fresh b && (own || next.any (body ·.1 == (x.foot b).part)) && !(own && x.lands p b 0) && x.lands p b (max 0.001 x.wider) then
        out := ({part := p.part,foot := b},.mount) :: out
  if p.lift = 0 then
    for k in List.range' 1 x.friends do if ((gains.getD p.foot [])[k]?).getD false then out := ({p with lift := k},.lift) :: out
  return out

/-- Find all posts from those of the start, with the links between them. The conditions of the links follow when all posts are known. -/
private def Flights.explore (x : Flights) (gains : Array (List Bool)) (atlas : Atlas) (most : Nat) : Except Unknown (Array Post × Array (Nat × Nat × Link)) := do
  let mut atlas := atlas
  let mut links : Array (Nat × Nat × Link) := #[]
  let mut n := 0
  while n < atlas.posts.size && n < most do
    for (q,kind) in x.leave gains (atlas.posts.getD n default) do
      atlas := atlas.add q
      links := links.push (n,atlas.number q,kind)
    n := n+1
  if most ≤ atlas.posts.size then throw .places
  return (atlas.posts,links)

/-! ## Conditions of the links -/

/-- Players who must be at some posts at the moment of a move. -/
private abbrev Help := List (AreaMap.Crew.Guard Nat)

/-- The ground of a level with all posts. -/
private structure Places extends Flights where
  posts : Array Post
  goals : Goals

/-- `k` friends in some places, in all shares. -/
private def shares : Nat → List Nat → List Help
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, a :: l => (List.range (k+2)).flatMap fun m => (shares (k+1-m) l).map fun r => if m = 0 then r else {place := a, count := m} :: r
termination_by k l => (l.length,k)

namespace Places
variable (x : Places)

private def those (f : Post → Bool) : List Nat := (List.range x.posts.size).filter fun i => f (x.posts.getD i default)

/-- The posts of players who stand on the ground `f`. Somebody who carries others stands, so the post of this player names the present ground and no friends. -/
private def atFoot (f : Nat) : List Nat := x.those fun p => p.foot = f && p.lift = 0
/-- The posts of `atFoot` in the part of the ground. The lowest player of a tower stands there. -/
private def lowestAt (f : Nat) : List Nat := x.those fun p => p.foot = f && p.lift = 0 && body p.part == (x.foot f).part
private def atPart (part : Part) : List Nat := x.those (·.part == part)
/-- The posts from which a player can touch one of these cells. -/
private def touching (l : List Nat) : List Nat := x.those fun p => l.any fun k => x.has p.part k && x.reaches p k

/-- The ways to let an owner use a power on the solid `i`. Without `walks` the owner stands still, so somebody else must move. Friends can push the owner if the crew is not `firm`.
An owner who touches a hidden solid keeps it away, so nobody needs help with it. -/
private def powered (e : Effect) (i : Nat) : List Help := (x.goals.sights.filter fun (_,p,k,_) => k = i && p.effect == e).flatMap fun (j,p,_,l) =>
  if 0 < p.lasts || p.walks || e == .hide || (!x.crew.firm && 0 < x.friends) then [[]] else (x.touching l).map fun place => [{place, who := [j]}]

/-- The posts from which a player presses each plate. This player stands on the ground that holds the plate. -/
private def pressers : List (Nat × List Nat) := x.goals.pads.map fun (i,l) => (i,(x.touching l).filter fun a =>
  let p := x.posts.getD a default
  let o := x.foot p.foot
  let s := x.solid i
  let v := half s
  p.lift = 0 && body p.part == o.part && (o.top - x.top i).abs < 0.01 && o.off (s.at_ - v) (s.at_ + v) ≤ 0)

/-- The flat distance between two solids. -/
private def distance (a b : Nat) : Float :=
  let corners (s : Solid) : Vec × Vec := (s.at_ - half s,s.at_ + half s)
  let ((a,u),(b,v)) := (corners (x.solid a),corners (x.solid b))
  apart a u b v

/-- The ways to hold the door `i` open with players on its plates. `pressers` comes from `Places.pressers`. A crate in the doorway keeps the door open for good after the first time.
A player can also step from a plate into the doorway next to it. The door reacts in the next step, so this player needs no friend on that plate. One player can press two plates that are close together. -/
private def pressing (pressers : List (Nat × List Nat)) (i : Nat) : List Help :=
  let stuck := (List.range x.level.solids.size).any fun k => loose (x.solid k) && x.distance k i < 0.3
  let need := if stuck then [] else ((x.solid i).pressed.filterMap x.level.index?).filter fun k => !x.held.contains k && !(x.distance k i < 2*x.wide + 3*x.run*x.level.tick + 0.1)
  let need := need.foldl (fun l k => if l.any (x.distance k · < 2*x.wide + 0.1) then l else k :: l) []
  need.foldl (init := [[]]) fun out k => out.flatMap fun r => (((pressers.find? (·.1 = k)).map (·.2)).getD []).map fun place =>
    -- Two guards at one place must be two players.
    if r.any (·.place = place) then r.map fun (q : AreaMap.Crew.Guard Nat) => if q.place = place then {q with count := q.count+1} else q else {place} :: r

/-- The ways of the map: each link with each condition that allows it, and the ways that take an item. -/
private def ways (links : Array (Nat × Nat × Link)) : Except Unknown (Array (AreaMap.Crew.Way Nat Nat)) := do
  let each (f : Nat → List Help) : Array (List Help) := (Array.range x.level.solids.size).map fun i => (f i).eraseDups
  let pressers := x.pressers
  let (shows,hides,pins) := (each (x.powered .show_),each (x.powered .hide),each (x.powered .pin))
  let pressed := each fun i => if (x.solid i).pressed.isEmpty then [] else x.pressing pressers i
  -- A door or press goes away for good when somebody has taken all its items.
  let taken (i : Nat) : List (List Nat) := let needs := (x.solid i).needs; if needs.isEmpty then [] else [needs.filterMap x.level.index?]
  let mut ways : Array (AreaMap.Crew.Way Nat Nat) := #[]
  for (a,b,kind) in links do
    if 100000 < ways.size then throw .places
    let (p,q) := (x.posts.getD a default,x.posts.getD b default)
    let way : AreaMap.Crew.Way Nat Nat := {src := a, dst := b}
    let helped (l : List Help) : List (AreaMap.Crew.Way Nat Nat) := l.map fun helps => {way with helps}
    let more : List (AreaMap.Crew.Way Nat Nat) := match kind with
      | .land => match (x.foot q.foot).gift with
        | none => [way]
        | some i => helped (shows.getD i [])
      | .mount => helped ((x.lowestAt q.foot).map fun place => [{place}])
      | .lift =>
        let base := x.lowestAt p.foot
        helped ((shares q.lift (x.atFoot p.foot)).filter fun l => l.any fun h => base.contains h.place)
      | .enter => match q.part with
        | .door i => helped ((x.atPart q.part).map fun place => [{place}]) ++ (taken i).map (fun needs => {way with needs}) ++ helped (pressed.getD i []) ++ helped (hides.getD i [])
        | .press i _ true => helped (pins.getD i []) ++ (taken i).map fun needs => {way with needs}
        | _ => [way]
    ways := ways ++ more
  for (i,l) in x.goals.items do
    for place in x.touching l do ways := ways.push {src := place, dst := place, sets := [i], without := [i]}
  return ways

end Places
end Bound

open Bound

/-- Build the map of all moves that the limits of the engine allow. `cell` is the edge of a cell in meters. The players in the map have the order of `mates`.

A place of the map is a `Post`. A player gets to another ground only by a flight that the limits of speed and gravity allow from the last ground. Up to all other players can
stand below as steps, but each of them must be at this ground at the moment of the jump. A door with plates lets a player in only while others stand on all its plates, or
while somebody else stands in the doorway. A power works only while its owner is near enough and does nothing else, or at any time if it lasts or lets the owner walk.
A press stops everybody who needs longer below it than its longest pause.

The chart ignores walls during a flight, friends in the way and every loss of time. So it can allow a move that the engine does not allow. -/
def chart (c : Crew) (cell : Float := 0.25) (most : Nat := 400) : Except Unknown Chart := do
  let cells ← Cells.of (← Site.of c cell)
  let flights := Flights.of (← Land.of cells)
  let goals := Goals.of cells
  let (atlas,start) ← flights.starts
  let (posts,links) ← flights.explore (flights.gains goals) atlas most
  let x : Places := {flights with posts,goals}
  let ways ← x.ways links
  let map : AreaMap.Crew Nat Nat := {places := List.range posts.size, ways := compact ways.toList, still := (c.mates.zipIdx.filter (·.1.statue)).map (·.2)}
  return {posts,feet := flights.feet,map,start,home := x.touching goals.ends,takes := c.takes.filterMap c.level.index?}

end Gamelib.Blockout.Crew
