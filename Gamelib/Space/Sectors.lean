import Gamelib.Core.Decimal
import Gamelib.Interaction.Menu.Shape
import Gamelib.Space.AreaMap

/-! A level of rooms with any outline and with a floor and a ceiling at any height, as in the first games with a view through the eyes of the hero.
A room is a union of convex pieces, seen from above. Two rooms that share a part of an edge are open to each other there. All other edges are walls.
Doors, lifts and steps are rooms too. The checks use exact fractions, so no rounding opens or closes a gap.

No room lies above another one. The outline of a room does not change during the play. -/

namespace Gamelib
open Menu (P Convex Shape)

namespace Sectors

/-- A door shuts its whole room and opens up to the ceiling. A lift moves its floor between `low` and the floor of the room, and the hero can call it from both ends.
Only eyes, sounds and shots pass a window. No body can enter it. -/
inductive Kind where
  | plain
  | door
  | lift (low : Rat)
  | window
  deriving Repr, DecidableEq, Inhabited

/-- A room from convex pieces with their corners against the clock. The hero enters it only with all facts in `needs`. Each `hurts` is the damage of its
floor at one moment. Sound that enters a `hush` room does not leave it. -/
structure Room (F : Type) where
  name : String
  shape : Shape
  floor : Rat := 0
  ceiling : Rat := 128
  light : Nat := 160
  kind : Kind := .plain
  needs : List F := []
  hurts : Nat := 0
  secret : Bool := false
  hush : Bool := false
  deriving Repr, Inhabited

/-- The body that walks: it climbs a step of at most `step` and needs the width of its circle. -/
structure Body where
  height : Rat
  radius : Rat
  step : Rat
  eye : Rat
  deriving Repr, Inhabited

/-- A part of an edge. `beside` is the number of the room on the other side, and `none` is a wall. -/
structure Border where
  a : P
  b : P
  room : Nat
  beside : Option Nat
  deriving Repr, DecidableEq, Inhabited

def Border.middle (b : Border) : P := .mix (1/2) b.a b.b

/-- The floors that a room can have. -/
def Room.floors {F : Type} (r : Room F) : List Rat := match r.kind with | .lift low => [r.floor,low] | _ => [r.floor]

inductive Issue where
  | repeated (room : String)
  | badShape (room : String)
  /-- The body does not fit between the floor and the ceiling. -/
  | low (room : String)
  | overlap (a b : String)
  /-- The two rooms are level with each other, but the opening is too narrow for the body. -/
  | narrow (a b : String)
  /-- No body can enter the room from another one. A window does not count. -/
  | sealed (room : String)
  deriving Repr, DecidableEq, BEq
end Sectors

/-- A level. -/
structure Sectors (F : Type) where
  rooms : List (Sectors.Room F)
  deriving Repr, Inhabited

namespace Sectors
variable {F : Type}

private def dot (a b : P) : Rat := a.x*b.x + a.y*b.y

/-- The part of the edge `a b` that the opposite edge `c d` touches, as shares of its length. -/
private def shared (a b c d : P) : Option (Rat × Rat) :=
  if Menu.side a b c != 0 || Menu.side a b d != 0 then none else
  let v := b-a
  let (t,s) := (dot (d-a) v/v.sq,dot (c-a) v/v.sq)
  -- Neighbors run along the shared line in opposite directions.
  let (low,high) := (max 0 t,min 1 s)
  if low < high then some (low,high) else none

/-- The pieces of two shapes share an area. -/
private def crosses (s t : Shape) : Bool :=
  let cut (c d : Convex) := c.edges.any fun e => d.all fun p => Menu.side e.1 e.2 p ≤ 0
  s.any fun c => t.any fun d => !(cut c d || cut d c)

/-- All edges, cut at the corners of the neighbors. Edges between two pieces of one room are left out. -/
def borders (s : Sectors F) : Array Border := Id.run do
  let edges := (s.rooms.zipIdx.flatMap fun (r,i) => r.shape.flatMap fun c => c.edges.map fun e => (i,e.1,e.2)).toArray
  let mut out := #[]
  for (i,a,b) in edges do
    let parts := (edges.filterMap fun (j,c,d) => (shared a b c d).map fun (x,y) => (x,y,j)).qsort fun p q => p.1 < q.1
    let mut now : Rat := 0
    for (x,y,j) in parts do
      if now < x then out := out.push ⟨.mix now a b,.mix x a b,i,none⟩
      if now < y then
        if i ≠ j then out := out.push ⟨.mix (max now x) a b,.mix y a b,i,some j⟩
        now := y
    if now < 1 then out := out.push ⟨.mix now a b,b,i,none⟩
  return out

def index? (s : Sectors F) (name : String) : Option Nat := s.rooms.findIdx? (·.name == name)
def room? (s : Sectors F) (name : String) : Option (Room F) := s.rooms.find? (·.name == name)
/-- The first room that holds a point. -/
def roomAt? (s : Sectors F) (p : P) : Option (Room F) := s.rooms.find? (·.shape.holds p)

/-- The body can step from one room into the other one through an opening that is wide enough. A fall is always possible. -/
def steps (body : Body) (a b : Room F) : Bool :=
  a.kind != .window && b.kind != .window && a.floors.any fun x => b.floors.any fun y => y - x ≤ body.step && body.height ≤ min a.ceiling b.ceiling - max x y

/-- The openings through which the body passes, in the direction from `room` to `beside`. -/
def ways (s : Sectors F) (body : Body) : Array Border :=
  let rooms := s.rooms.toArray
  s.borders.filter fun e => match e.beside with
    | none => false
    | some j => 4*body.radius*body.radius ≤ (e.b-e.a).sq && ((rooms[e.room]?).bind fun a => (rooms[j]?).map (steps body a)).getD false

/-- Problems of the shapes. The search for a way with keys is in `areaMap`. -/
def issues (s : Sectors F) (body : Body) : List Issue := Id.run do
  let names := s.rooms.map (·.name)
  let rooms := s.rooms.toArray
  let ways := s.ways body
  let mut out := (names.eraseDups.filter fun n => 1 < names.count n).toArray.map Issue.repeated
  for r in rooms do
    if !r.shape.valid then out := out.push (.badShape r.name)
    if r.ceiling - r.floor < body.height then out := out.push (.low r.name)
  for (a,i) in rooms.toList.zipIdx do
    for b in rooms.toList.drop (i+1) do
      if crosses a.shape b.shape then out := out.push (.overlap a.name b.name)
  for e in s.borders do
    if let some j := e.beside then
      let (a,b) := (rooms[e.room]!,rooms[j]!)
      if e.room < j && steps body a b && steps body b a && !ways.any (fun w => w.room = e.room && w.beside == some j) then
        let i := Issue.narrow a.name b.name
        unless out.contains i do out := out.push i
  if 1 < rooms.size then
    for (r,i) in rooms.toList.zipIdx do
      unless r.kind == .window || ways.any (·.beside == some i) do out := out.push (.sealed r.name)
  return out.toList

/-- The rooms as places and the openings as doors. Windows are left out. The keys, switches and other events are `finds`. Search this map for a complete
route with `walkthrough` and for dead ends with `softlock`. A fall gives a link in one direction only. -/
def areaMap [DecidableEq F] (s : Sectors F) (body : Body) (finds : List (AreaMap.Find String F) := []) : AreaMap String F where
  places := (s.rooms.filter (·.kind != .window)).map (·.name)
  doors :=
    let rooms := s.rooms.toArray
    ((s.ways body).toList.filterMap fun e => do
      let a ← rooms[e.room]?
      let b ← rooms[← e.beside]?
      return ⟨a.name,b.name,b.needs,[],[]⟩).eraseDups
  finds

/-- The square of the distance of a point from a part of an edge. -/
private def Border.far (e : Border) (p : P) : Rat :=
  let v := e.b-e.a
  let t := max 0 (min 1 (dot (p-e.a) v/v.sq))
  (p - .mix t e.a e.b).sq

/-- The things that stand in no room or nearer to a wall than their radius. A step that the body cannot climb counts as a wall. -/
def misplaced {A : Type} (s : Sectors F) (body : Body) (things : List A) (at_ : A → P) (radius : A → Rat) : List A :=
  let ways := s.ways body
  let walls := s.borders.filter fun e => !ways.any fun w => w.room = e.room && w.beside == e.beside && w.a = e.a
  things.filter fun x => (s.roomAt? (at_ x)).isNone || walls.any fun e => e.far (at_ x) < radius x*radius x

/-- The shares of the way from `a` to `b` at which it meets an edge. -/
private def cuts (edges : Array Border) (a b : P) : Array Rat :=
  let v := b-a
  let l := edges.filterMap fun e =>
    let w := e.b-e.a
    let k := v.cross w
    if k = 0 then none else
    let t := (e.a-a).cross w/k
    let u := (e.a-a).cross v/k
    if 0 < t && t < 1 && 0 ≤ u && u ≤ 1 then some t else none
  l.qsort (· < ·)

/-- An eye at `from_` sees some part of a body of `height` that stands at `to`. The floors and ceilings on the way count.
The doors in `shut` are closed. A lift counts at its upper floor. For many questions about one level, calculate `borders` once and pass them. -/
def sees (s : Sectors F) (body : Body) (from_ to : P) (height : Rat) (shut : List String := []) (borders : Array Border := s.borders) : Bool := Id.run do
  let some a := s.roomAt? from_ | return false
  let some b := s.roomAt? to | return false
  let eye := a.floor + body.eye
  let mut low := b.floor - eye
  let mut high := b.floor + height - eye
  let mut now := a
  let mut last : Rat := 0
  for t in (cuts borders from_ to).push 1 do
    if last < t then
      let some r := s.roomAt? (.mix ((last+t)/2) from_ to) | return false
      if r.kind == .door && shut.contains r.name then return false
      if r.name != now.name && 0 < last then
        low := max low ((max now.floor r.floor - eye)/last)
        high := min high ((min now.ceiling r.ceiling - eye)/last)
      now := r
      last := t
  return low < high

/-- The rooms that hear a shot in a room. Closed doors stop the sound. -/
def hears (s : Sectors F) (from_ : String) (shut : List String := []) : List String := Id.run do
  let rooms := s.rooms.toArray
  let some start := s.index? from_ | return []
  let borders := s.borders
  let mut seen := #[start]
  let mut k := 0
  while h : k < seen.size do
    let i := seen[k]
    let r := rooms[i]!
    if k = 0 || !r.hush then
      for e in borders do
        if e.room = i then
          if let some j := e.beside then
            let q := rooms[j]!
            unless seen.contains j || (q.kind == .door && shut.contains q.name) || min r.ceiling q.ceiling ≤ max r.floor q.floor do seen := seen.push j
    k := k+1
  return seen.toList.map (rooms[·]!.name)

private def real (r : Rat) : Float := r.num.real/r.den.real
private def span (a b : P) : Float := (real (b-a).sq).sqrt

/-- The length of a way between two points from the middle of one opening to the middle of the next one, for a hero with some facts.
A straight line crosses each room, so a room with a corner or a pillar needs a little more. -/
def walk [DecidableEq F] (s : Sectors F) (body : Body) (from_ to : P) (held : List F := []) : Option Float := Id.run do
  let rooms := s.rooms.toArray
  let some a := s.rooms.findIdx? (·.shape.holds from_) | return none
  let some b := s.rooms.findIdx? (·.shape.holds to) | return none
  let ways := (s.ways body).filter fun e => (e.beside.bind (rooms[·]?)).any fun r => r.needs.all held.contains
  let mut far : Array Float := ways.map fun e => if e.room = a then span from_ e.middle else 1e18
  for _ in [0:ways.size] do
    let mut again := false
    for (e,i) in ways.toList.zipIdx do
      if far[i]! < 1e17 then
        for (f,j) in ways.toList.zipIdx do
          if e.beside == some f.room && f.beside != some e.room then
            let d := far[i]! + span e.middle f.middle
            if d + 1e-6 < far[j]! then
              far := far.set! j d
              again := true
    if !again then break
  let direct := if a = b then span from_ to else 1e18
  let best := (ways.toList.zipIdx.filter fun (e,_) => e.beside == some b).foldl (fun m (e,i) => min m (far[i]! + span e.middle to)) direct
  return if best < 1e17 then some best else none

end Sectors
end Gamelib
