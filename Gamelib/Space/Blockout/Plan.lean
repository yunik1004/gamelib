import Gamelib.Core.Decimal
import Gamelib.Core.Grouping.Lookup
import Gamelib.Space.AreaMap
import Gamelib.Space.Blockout.Fight

/-! Build a house from rooms and doors with real sizes. The same data gives the walls, the closed
doors and the links of an area map, so the plan and the order of the locks cannot differ. -/

namespace Gamelib
open Blockout

/-- A room in the form of a box. `at_` is the corner with the lowest coordinates, at the height of the floor. -/
structure Plan.Room (P : Type) where
  place : P
  at_ : Vec
  size : Vec
  deriving Repr, Inhabited

/-- An opening in the wall between two rooms. `at_` is its middle at the height of the floor. The door
opens when the player holds all facts in `needs` and no fact in `without`. A door with `into` leads
only to that room and shuts behind the player. -/
structure Plan.Door (P F : Type) where
  at_ : Vec
  needs : List F := []
  without : List F := []
  into : Option P := none
  width : Float := 1.6
  height : Float := 2.2
  deriving Repr, Inhabited

/-- A window. A person sees through it and does not walk through it. `at_` is the middle of its lower edge, so its height above
the floor is the sill. The lists of windows are separate from the plan, because a window makes no link in the area map.
Keep the opening lower than a standing player. A window in an outer wall belongs to one room. -/
structure Plan.Window where
  at_ : Vec
  width : Float := 1.2
  height : Float := 1.1
  deriving Repr, Inhabited

/-- Rooms that share walls. The axes of the walls are the axes of the world. Each room builds its half
of a shared wall. -/
structure Plan (P F : Type) where
  rooms : List (Plan.Room P)
  doors : List (Plan.Door P F)
  wall : Float := 0.3
  deriving Repr, Inhabited

namespace Plan
variable {P F : Type}

def Room.middle (r : Room P) : Vec := r.at_ + ⟨r.size.x/2,r.size.y/2,0⟩

private def same (a b : Float) : Bool := (a-b).abs < 0.001

/-- The wall of a room that holds a whole door: west, east, south or north. -/
private def Room.side (r : Room P) (d : Door P F) : Option Nat :=
  let a := r.at_
  let b := r.at_ + r.size
  let fits (x low high : Float) := low + d.width/2 < x && x < high - d.width/2
  if !same d.at_.z a.z || r.size.z < d.height then none
  else if fits d.at_.y a.y b.y && same d.at_.x a.x then some 0
  else if fits d.at_.y a.y b.y && same d.at_.x b.x then some 1
  else if fits d.at_.x a.x b.x && same d.at_.y a.y then some 2
  else if fits d.at_.x a.x b.x && same d.at_.y b.y then some 3
  else none

/-- The window as a door with the same edges and the floor of the room, for the search of its wall. -/
private def Window.door (w : Window) (r : Room P) : Door P F :=
  {at_ := {w.at_ with z := r.at_.z}, width := w.width, height := w.at_.z - r.at_.z + w.height}

private def Room.pane (r : Room P) (w : Window) : Option Nat := if r.at_.z + 0.1 < w.at_.z then r.side (w.door r : Door P Unit) else none

variable (p : Plan P F)

/-- The rooms that a door touches. -/
def near (d : Door P F) : List P := p.rooms.filterMap fun r => (r.side d).map fun _ => r.place

inductive Issue (P : Type) where
  | repeated (place : P)
  | badRoom (place : P)
  | overlap (a b : P)
  /-- The door does not lie in the shared wall of exactly two rooms, or `into` names another room. -/
  | badDoor (index : Nat)
  /-- Two doors share a part of one wall. The shut one would block the open one. Use one door or two places. -/
  | sameHole (a b : Nat)
  deriving Repr, DecidableEq

variable [DecidableEq P]

def issues : List (Issue P) :=
  let places := p.rooms.map (·.place)
  let cross (a b : Room P) : Bool :=
    let a' := a.at_ + a.size
    let b' := b.at_ + b.size
    let hit (x x' y y' : Float) := max x y + 0.001 < min x' y'
    hit a.at_.x a'.x b.at_.x b'.x && hit a.at_.y a'.y b.at_.y b'.y && hit a.at_.z a'.z b.at_.z b'.z
  (repeatedValues places).map .repeated ++
  (p.rooms.filterMap fun r =>
    if [r.size.x,r.size.y,r.size.z].all (2*p.wall < ·) && 0 < p.wall then none else some (.badRoom r.place)) ++
  (p.rooms.zipIdx.flatMap fun (a,i) => (p.rooms.drop (i+1)).filterMap fun b =>
    if cross a b then some (.overlap a.place b.place) else none) ++
  (p.doors.zipIdx.filterMap fun (d,i) =>
    let near := p.near d
    if near.length = 2 && d.into.all near.contains && 0 < d.width && 0 < d.height then none else some (.badDoor i)) ++
  p.doors.zipIdx.flatMap fun (a,i) => (p.doors.zipIdx.drop (i+1)).filterMap fun (b,j) =>
    if p.rooms.any fun r => (r.side a).any fun side => r.side b == some side &&
      let d := b.at_ - a.at_
      (if side < 2 then d.y else d.x).abs < (a.width+b.width)/2 - 0.001 then some (.sameHole i j) else none

/-- The numbers of the windows with a fault: no wall holds the whole window, it touches the floor, a size is not
positive, or it shares a part of a wall with a door or an earlier window. -/
def badWindows (windows : List Window) : List Nat :=
  windows.zipIdx.filterMap fun (w,i) =>
    let rooms := p.rooms.filterMap fun r => (r.pane w).map fun side => (r,side)
    let meets (side : Nat) (at_ : Vec) (width : Float) := (if side < 2 then at_.y-w.at_.y else at_.x-w.at_.x).abs < (width+w.width)/2 - 0.001
    let shared := rooms.any fun (r,side) => (p.doors.any fun d => r.side d == some side && meets side d.at_ d.width) ||
      (windows.take i).any fun v => r.pane v == some side && meets side v.at_ v.width
    if rooms.isEmpty || shared || !(0 < w.width && 0 < w.height) then some i else none

/-- The links of an area map. A door that touches one room gives no link. -/
def links : List (AreaMap.Door P F) := p.doors.flatMap fun d =>
  (p.near d).flatMap fun src => (p.near d).filterMap fun dst =>
    if src = dst || d.into.any (· ≠ dst) then none else some ⟨src,dst,d.needs,d.without,[]⟩

/-- Keep some rooms. Doors to the other rooms stay shut. -/
def only (places : List P) : Plan P F := {p with rooms := p.rooms.filter fun r => places.contains r.place}

/-- The floors and walls of a room, with holes for the doors and windows. -/
private def shell (r : Room P) (n : Nat) (windows : List Window) : List Solid := Id.run do
  let box (name : String) (a b : Vec) : Solid :=
    {name := s!"room {n} {name}", shape := .box (b-a), at_ := (a+b).scale 0.5}
  let a := r.at_
  let b := r.at_ + r.size
  let t := p.wall/2
  let mut out := #[box "floor" (a - ⟨0,0,0.3⟩) ⟨b.x,b.y,a.z⟩]
  for side in [0,1,2,3] do
    let along := side < 2
    let (low,high) := if along then (a.y,b.y) else (a.x,b.x)
    let part (name : String) (s e z0 z1 : Float) : Solid :=
      let name := s!"wall {side} {name}"
      match side with
      | 0 => box name ⟨a.x,s,z0⟩ ⟨a.x+t,e,z1⟩
      | 1 => box name ⟨b.x-t,s,z0⟩ ⟨b.x,e,z1⟩
      | 2 => box name ⟨s,a.y,z0⟩ ⟨e,a.y+t,z1⟩
      | _ => box name ⟨s,b.y-t,z0⟩ ⟨e,b.y,z1⟩
    -- The start, the width, the lower and the upper edge of each hole.
    let hole (at_ : Vec) (width low high : Float) := ((if along then at_.y else at_.x) - width/2,width,low,high)
    let holes := (p.doors.filter fun d => r.side d == some side).map (fun d => hole d.at_ d.width a.z (a.z+d.height)) ++
      (windows.filter fun w => r.pane w == some side).map fun w => hole w.at_ w.width w.at_.z (w.at_.z+w.height)
    let mut s := low
    let mut k := 0
    for (x,width,under,over) in (holes.toArray.qsort fun a b => a.1 < b.1) do
      if s < x then out := out.push (part s!"{k}" s x a.z b.z)
      if a.z < under then out := out.push (part s!"under {k}" x (x+width) a.z under)
      if over < b.z then out := out.push (part s!"over {k}" x (x+width) over b.z)
      s := x + width
      k := k+1
    if s < high then out := out.push (part s!"{k}" s high a.z b.z)
  return out.toList

variable [DecidableEq F]

/-- The solids of the house with windows, while the player holds some facts. A shut door is a solid. Check the
windows with `badWindows`. -/
def solidsWith (windows : List Window) (held : List F := []) : List Solid :=
  p.rooms.zipIdx.flatMap (fun (r,n) => p.shell r n windows) ++ p.doors.zipIdx.filterMap fun (d,n) =>
    let sides := p.rooms.filterMap (·.side d)
    if sides.isEmpty || (sides.length = 2 && AreaMap.Allowed d.needs d.without held) then none else
    let deep := if sides.any (· < 2) then Vec.mk p.wall d.width d.height else ⟨d.width,p.wall,d.height⟩
    some {name := s!"door {n}", shape := .box deep, at_ := d.at_ + ⟨0,0,d.height/2⟩}

/-- The solids of the house while the player holds some facts. A shut door is a solid. A door with
`into` stays open here, so close it with another fact if a hunter must not follow. -/
def solids (held : List F := []) : List Solid := p.solidsWith [] held

/-- Rooms whose middle a walker reaches on the solids of a level. The step is one meter, so an opening
needs about two meters. Furniture in the middle of a room hides the room. -/
def reached (level : Blockout) (from_ : P) (radius : Float := 100) : List P :=
  match p.rooms.find? (·.place == from_) with
  | none => []
  | some r =>
    let map := nav level r.middle radius
    (p.rooms.filter fun r => map.floor.contains (map.key r.middle)).map (·.place)

end Plan
end Gamelib
