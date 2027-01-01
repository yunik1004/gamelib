import Gamelib.Space.AreaMap
import Gamelib.Space.Blockout.Solid
import Gamelib.World.Map.Ground

/-! Build houses, dungeons and towns from rooms and openings with real sizes. The same data gives the walls, doors and keys as things of a world, the rooms as areas, and the links of an
`AreaMap`. So the solids and the order of the locks cannot differ.

A room has any convex outline, seen from above. A room with another form consists of two rooms with an opening as wide as their common wall. Rooms can lie above each other and at different heights. An
opening stands at one height, so the side with the lower floor has a step there. A step that is higher than `climb` leads down only. Bridges, balconies, rails, tables, ladders and lifts are more
things of the world. Write them with `Blockout.Solid` next to the things of the house.

Limits: walls are upright and floors are flat. The floor of an outline that is not a box of the axes consists of strips, so its border is up to half a strip wide of the outline. -/

namespace Gamelib.World.Map
open Blockout (Vec Frame)

/-- A room. `outline` lists the corners against the clock as seen from above. Only their first two coordinates count. `floor` is the height of the floor and `tall` the height up to the top of the
walls. With `roof` a plate closes the top, 30 centimeters thick. A room above another one brings its own floor of 30 centimeters. `water` is the depth of water over the floor. -/
structure Room where
  name : String
  outline : List Vec
  floor : Float := 0
  tall : Float := 3
  roof : Bool := false
  water : Float := 0
  deriving Repr, Inhabited

/-- A room with four walls along the axes. `at_` is the corner with the lowest coordinates, at the height of the floor. -/
def Room.box (name : String) (at_ size : Vec) : Room :=
  {name,floor := at_.z,tall := size.z,outline := [at_,at_ + ⟨size.x,0,0⟩,at_ + ⟨size.x,size.y,0⟩,at_ + ⟨0,size.y,0⟩]}

/-- An opening in the wall between two rooms. `at_` is the middle of its lower edge.

Without `needs` it is open, or it has a door that anybody can press with `leaf`. With `needs` it has a leaf with a lock for each good or fact of the list, and the rule `switches` opens them with
the order `unlock`. A `secret` door looks like the wall. A leaf slides into the wall in `seconds`, by the rule `doors`. -/
structure Door where
  at_ : Vec
  width : Float := 1
  height : Float := 2.1
  name : String := ""
  needs : List String := []
  leaf : Bool := false
  secret : Bool := false
  seconds : Float := 0.5
  deriving Repr, Inhabited

/-- People see through a window and do not walk through it. `at_` is the middle of its lower edge. A window in an outer wall belongs to one room. -/
structure Window where
  at_ : Vec
  width : Float := 1.2
  height : Float := 1.1
  deriving Repr, Inhabited

/-- Something that lies in a room and opens doors, as a loose thing with the good `good`. The rule `pickups` gives it to somebody who comes near. -/
structure Key where
  good : String
  at_ : Vec
  deriving Repr, Inhabited

/-- Rooms that share walls. Each room builds its half of a wall, so `wall` is the thickness of a wall between two rooms. Nobody walks up a step that is higher than `climb`. -/
structure House where
  rooms : List Room
  doors : List Door := []
  windows : List Window := []
  keys : List Key := []
  wall : Float := 0.3
  climb : Float := 0.35
  strip : Float := 0.5
  deriving Repr, Inhabited

namespace Room
variable (r : Room)

private def cross (a b p : Vec) : Float := (b.x - a.x)*(p.y - a.y) - (b.y - a.y)*(p.x - a.x)
/-- The walls from corner to corner, at the height of the floor. -/
def edges : List (Vec × Vec) := let l := r.outline.map fun p => {p with z := r.floor}; l.zip (l.drop 1 ++ l.take 1)
def top : Float := r.floor + r.tall

/-- The point lies in the room, from the floor to the top. -/
def holds (p : Vec) (edge : Float := 0) : Bool := r.floor - 1e-6 ≤ p.z && p.z ≤ r.top && r.edges.all fun (a,b) => edge*(b - a).length ≤ cross a b p
/-- The middle of the floor. -/
def middle : Vec := {(r.outline.foldl (· + ·) (⟨0,0,0⟩ : Vec)).scale (1/max 1 r.outline.length.real) with z := r.floor}

/-- The corners turn to the left everywhere, and no number is broken. -/
private def sound : Bool := 3 ≤ r.outline.length && 0.5 ≤ r.tall && (r.floor + r.tall + r.water).isFinite && 0 ≤ r.water && r.water ≤ r.tall &&
  r.edges.all fun (a,b) => 0.2 ≤ (b - a).length && r.edges.all fun (p,_) => -1e-6 ≤ cross a b p

/-- Two rooms share more than their walls. -/
private def overlaps (o : Room) : Bool :=
  let apart (r o : Room) : Bool := r.edges.any fun (a,b) => o.edges.all fun (p,_) => cross a b p ≤ 1e-3*(b - a).length
  r.floor + 1e-3 < o.top && o.floor + 1e-3 < r.top && !apart r o && !apart o r

/-- The wall that holds a whole opening, and the distance of the middle of the opening from its first corner. -/
private def wall? (at_ : Vec) (width height : Float) : Option (Nat × Float) :=
  if at_.z < r.floor - 1e-3 || r.top + 1e-3 < at_.z + height then none else r.edges.zipIdx.findSome? fun ((a,b),i) =>
    let d := b - a
    let long := d.length
    let s := (at_ - a).flat.dot (d.scale (1/long))
    if (cross a b at_/long).abs < 1e-3 && width/2 - 1e-3 ≤ s && s ≤ long - width/2 + 1e-3 then some (i,s) else none
end Room

namespace House
variable (h : House)

/-- The rooms of an opening. -/
def beside (d : Door) : List Room := h.rooms.filter fun r => (r.wall? d.at_ d.width d.height).isSome
private def behind (w : Window) : List Room := h.rooms.filter fun r => r.floor + 0.1 < w.at_.z && (r.wall? w.at_ w.width w.height).isSome

inductive Issue where
  | repeated (name : String)
  /-- The outline is not convex, runs with the clock or has a wall under 20 centimeters, or the height or the water has a wrong number. -/
  | badRoom (name : String)
  | overlap (a b : String)
  /-- The door does not lie in the common wall of exactly two rooms. -/
  | badDoor (index : Nat)
  /-- The window does not lie in a wall, or it touches the floor. -/
  | badWindow (index : Nat)
  /-- Two openings share a part of a wall. Doors count first and then windows. -/
  | sameHole (a b : Nat)
  /-- The key lies in no room. -/
  | badKey (good : String)
  /-- No key has this good. The lock can still open by a fact. -/
  | noKey (good : String)
  deriving Repr, BEq

def issues : List Issue :=
  let names := h.rooms.map (·.name)
  let bad := h.rooms.filter (!·.sound)
  let holes := h.doors.map (fun d => (d.at_,d.width,d.height)) ++ h.windows.map fun w => (w.at_,w.width,w.height)
  let pos (a b : Float) : Bool := 0 < a && 0 < b && (a + b).isFinite
  ((names.eraseDups.filter fun n => 1 < names.count n).map .repeated) ++ bad.map (.badRoom ·.name) ++
  (if bad.isEmpty then h.rooms.zipIdx.flatMap fun (r,i) => (h.rooms.drop (i+1)).filterMap fun o => if r.overlaps o then some (.overlap r.name o.name) else none else []) ++
  (h.doors.zipIdx.filterMap fun (d,i) => if pos d.width d.height && 0 < d.seconds && (h.beside d).length == 2 then none else some (.badDoor i)) ++
  (h.windows.zipIdx.filterMap fun (w,i) => if pos w.width w.height && !(h.behind w).isEmpty then none else some (.badWindow i)) ++
  (holes.zipIdx.flatMap fun ((p,w,t),i) => (holes.zipIdx.drop (i+1)).filterMap fun ((q,v,s),j) =>
    -- Two openings of one wall lie on one line, so their distance along the ground decides.
    if (p - q).flat.length < (w + v)/2 - 1e-3 && p.z < q.z + s && q.z < p.z + t && h.rooms.any (fun r => match r.wall? p w t,r.wall? q v s with | some a,some b => a.1 == b.1 | _,_ => false)
      then some (.sameHole i j) else none) ++
  (h.keys.filterMap fun k => if h.rooms.any (·.holds k.at_) then none else some (.badKey k.good)) ++
  ((h.doors.flatMap (·.needs)).eraseDups.filterMap fun n => if h.keys.any (·.good == n) then none else some (.noKey n))

private def box (low high : Vec) (f : Frame := {}) : Part := {shape := .box (high - low),frame := {f with at_ := f.toWorld ((low + high).scale 0.5)}}

/-- A plate under or over a room. -/
private def plate (r : Room) (low high strip : Float) : Array Part := Id.run do
  let xs := r.outline.map (·.x)
  let ys := r.outline.map (·.y)
  let least (l : List Float) := l.foldl min 1e18
  let most (l : List Float) := l.foldl max (-1e18)
  let flat (v : Vec) : Bool := v.x.abs < 1e-6 || v.y.abs < 1e-6
  if r.edges.length == 4 && r.edges.all fun (a,b) => flat (b - a) then return #[box ⟨least xs,least ys,low⟩ ⟨most xs,most ys,high⟩]
  -- Strips along the longest wall.
  let long := r.edges.foldl (fun (b : Vec) (p,q) => if b.length < (q - p).length then q - p else b) ⟨0,0,0⟩
  let e := long.unit
  let n := Vec.up.cross e
  let at_ := r.outline.headD {}
  let f : Frame := ⟨{at_ with z := 0},e,n,Vec.up⟩
  let l := r.outline.map fun p => f.toLocal {p with z := 0}
  let bottom := least (l.map (·.y))
  let wide := most (l.map (·.y)) - bottom
  let count := max 1 (Blockout.parts (wide/max 0.05 strip) 1000)
  let step := wide/count.real
  let mut out := #[]
  for k in [0:count] do
    let (y0,y1) := (bottom + k.real*step,bottom + (k.real + 1)*step)
    -- The ends of a line across the middle of the strip, and the corners in it.
    let y := (y0 + y1)/2
    let ends := (l.zip (l.drop 1 ++ l.take 1)).filterMap fun (p,q) => if (p.y ≤ y) == (q.y ≤ y) then none else some (p.x + (q.x - p.x)*(y - p.y)/(q.y - p.y))
    if ends.length < 2 then continue
    out := out.push (box ⟨least ends,y0,low⟩ ⟨most ends,y1,high⟩ f)
  return out

/-- The floor and the walls of a room with holes for the openings. -/
private def shell (r : Room) : Array Part := Id.run do
  let mut out := plate r (r.floor - 0.3) r.floor h.strip
  if r.roof then out := out ++ plate r (r.top - 0.3) r.top h.strip
  let holes := (h.doors.map fun d => (d.at_,d.width,d.height)) ++ h.windows.map fun w => (w.at_,w.width,w.height)
  for ((a,b),i) in r.edges.zipIdx do
    let d := b - a
    let e := d.unit
    let f : Frame := ⟨{a with z := 0},e,Vec.up.cross e,Vec.up⟩
    let wall (s t low high : Float) : Part := box ⟨s,0,low⟩ ⟨t,h.wall/2,high⟩ f
    let here := holes.filterMap fun (p,w,t) => match r.wall? p w t with | some (k,s) => if k == i then some (s - w/2,s + w/2,p.z,p.z + t) else none | none => none
    -- Openings above each other stand in one column each, so cut the wall at all sides of openings.
    let cuts := (((0 : Float) :: d.length :: here.flatMap fun (s,t,_,_) => [s,t]).toArray.qsort (· < ·)).toList
    for (s,t) in cuts.zip (cuts.drop 1) do
      if t - s < 1e-6 then continue
      let mid := (s + t)/2
      let column := ((here.filter fun (a,b,_,_) => a < mid && mid < b).map fun (_,_,z0,z1) => (z0,z1)).toArray.qsort fun a b => a.1 < b.1
      let mut z := r.floor
      for (z0,z1) in column do
        if z + 1e-6 < z0 then out := out.push (wall s t z z0)
        z := max z z1
      if z + 1e-6 < r.top then out := out.push (wall s t z r.top)
  return out

/-- The name of a door: its own one, or `door` with its number. -/
def called (d : Door) (i : Nat) : String := if d.name == "" then s!"door {i}" else d.name

/-- The leaves of a door that are shut while somebody holds `held`. Each lock has its own leaf, one behind the other. -/
private def leaves (d : Door) (i : Nat) (held : List String) : List Thing :=
  let locks := if d.needs.isEmpty then (if d.leaf || d.secret then [""] else []) else d.needs.filter fun n => !held.contains n
  match (h.beside d).head?.bind fun r => (r.wall? d.at_ d.width d.height).bind fun (k,_) => r.edges[k]? with
  | none => []
  | some (a,b) =>
    let e := (b - a).unit
    let n := Vec.up.cross e
    let deep := h.wall*(if d.secret then 1 else 0.5)
    let thick := deep/max 1 locks.length.real
    locks.zipIdx.map fun (lock,k) =>
      {name := called d i ++ (if k == 0 then "" else s!" {k+1}"),kind := if d.secret then "secret" else "door"
       parts := #[{shape := .box ⟨d.width,thick,d.height⟩}]
       frame := ⟨d.at_ + ⟨0,0,d.height/2⟩ + n.scale ((k.real + 0.5)*thick - deep/2),e,n,Vec.up⟩
       stats := [("door",d.seconds),("slidex",d.width)],facts := if lock == "" then [] else [("lock",lock)]}

/-- The house as things: one thing for each room with its floor and walls, the doors and the keys. Somebody who holds the goods and facts of `held` has opened their doors and taken their keys. -/
def things (held : List String := []) : Array Thing :=
  (h.rooms.map fun r => let parts := h.shell r; let at_ := r.middle + ⟨0,0,r.tall/2⟩
    ({name := r.name,kind := "room",frame := {at_},parts := parts.map fun p => {p with frame.at_ := p.frame.at_ - at_}} : Thing)).toArray ++
  (h.doors.zipIdx.flatMap fun (d,i) => h.leaves d i held).toArray ++
  ((h.keys.filter fun k => !held.contains k.good).map fun k =>
    ({name := s!"key {k.good}",kind := "key",solid := false,parts := #[{shape := .ball 0.15}],frame := {at_ := k.at_ + ⟨0,0,0.5⟩},goods := [(k.good,1)],stats := [("loot",1)]} : Thing)).toArray

/-- The rooms as areas of the kind `room`, so that rules and checks know the place, and the water as areas of the kind `water`. The area of an outline that is not a box is the box around it. -/
def areas : Array Area := (h.rooms.flatMap fun r =>
  let low := r.outline.foldl (fun (m : Vec) p => ⟨min m.x p.x,min m.y p.y,0⟩) ⟨1e18,1e18,0⟩
  let high := r.outline.foldl (fun (m : Vec) p => ⟨max m.x p.x,max m.y p.y,0⟩) ⟨-1e18,-1e18,0⟩
  let area (name kind : String) (tall density : Float) : Area :=
    {name,kind,at_ := {(low + high).scale 0.5 with z := r.floor + tall/2},size := ⟨high.x - low.x,high.y - low.y,tall⟩,density,drag := if 0 < density then 1 else 0}
  area r.name "room" r.tall 0 :: if 0 < r.water then [area s!"{r.name} water" "water" r.water 1000] else []).toArray

/-- A world with nothing but the house. -/
def world (held : List String := []) : World := {things := h.things held,areas := h.areas}

/-- The links of the rooms. A step that is higher than `climb` leads down only. -/
def links : List (AreaMap.Door String String) := h.doors.flatMap fun d => match h.beside d with
  | [a,b] =>
    let way (r o : Room) : List (AreaMap.Door String String) := if d.at_.z - max r.floor (r.floor + (if 0 < r.water then r.water else 0)) ≤ h.climb + 1e-6 then [⟨r.name,o.name,d.needs,[],[]⟩] else []
    way a b ++ way b a
  | _ => []

/-- The rooms, doors and keys as an area map. Search it with `walkthrough` for a complete route and with `softlock` for dead ends. `finds` adds facts that come from something else, such as a
switch. -/
def areaMap (finds : List (AreaMap.Find String String) := []) : AreaMap String String where
  places := h.rooms.map (·.name)
  doors := h.links
  finds := (h.keys.flatMap fun k => (h.rooms.filter (·.holds k.at_)).map fun r => ⟨r.name,k.good,[],[]⟩) ++ finds

/-- The rooms that somebody reaches from a room over the links while holding `held`. -/
def linked (from_ : String) (held : List String := []) (secrets : Bool := true) : List String :=
  let h := if secrets then h else {h with doors := h.doors.filter (!·.secret)}
  let links := h.links.filter fun l => l.needs.all held.contains
  let all := h.rooms.foldl (init := [from_]) fun l _ => l ++ ((links.filter fun d => l.contains d.src && !l.contains d.dst).map (·.dst)).eraseDups
  (h.rooms.map (·.name)).filter all.contains
/-- The rooms that nobody reaches from a room without a secret door. -/
def secrets (from_ : String) : List String :=
  let all := h.doors.flatMap (·.needs)
  (h.linked from_ all).filter fun r => !(h.linked from_ all false).contains r

/-- The rooms whose ground a body reaches on the real solids, while it holds `held`. Doors without a lock are open for it. `more` adds things, such as tables. -/
def reached (legs : Rules.Fight.Legs) (from_ : String) (held : List String := []) (more : List Thing := []) (cell : Float := 0.5) : List String :=
  let open_ : House := {h with doors := h.doors.map fun (d : Door) => if d.needs.isEmpty then {d with leaf := false,secret := false} else d}
  let w := ready {open_.world held with things := open_.things held ++ more.toArray}
  match h.rooms.find? (·.name == from_) with
  | none => []
  | some r =>
    let g := ground w legs [r.middle] cell
    (h.rooms.filter fun r => g.places.any fun p => r.holds p (h.wall/2 + 0.1)).map (·.name)

/-- The rooms where the links and the solids do not agree, for somebody who holds `held`. A table in a door or a door that is too low for the body comes up here. -/
def differs (legs : Rules.Fight.Legs) (from_ : String) (held : List String := []) (more : List Thing := []) (cell : Float := 0.5) : List String :=
  let (a,b) := (h.linked from_ held,h.reached legs from_ held more cell)
  (h.rooms.map (·.name)).filter fun n => a.contains n != b.contains n

end House
end Gamelib.World.Map
