import Gamelib.Core.Decimal
import Gamelib.Space.Blockout.Plan
import Gamelib.Space.Viewpoint

/-! Walk through the rooms of a plan and look: how long the way between two rooms is, which rooms a person sees from a room, and whether a player on foot sees
each clue large enough on the screen.

The places on foot come from `Blockout.nav`. They form a grid with steps of one meter, so a thing can be a little easier to see than the result says. The walker opens no door. Build the level with the facts that open the doors. -/

namespace Gamelib
open Blockout

namespace Plan
variable {P F : Type} [DecidableEq P] (p : Plan P F)

/-- Meters on foot between the middles of all rooms, in both directions. A pair without a way is missing. The way uses only the four main directions, so it can be up to
1.42 times as long as a straight way. Do not build a contradiction on one minute of this time. A solid in the middle of a room hides the room. -/
def paces (level : Blockout) (radius : Float := 100) : List (P × P × Nat) := p.rooms.flatMap fun a =>
  let map := nav level a.middle radius
  let far := map.field (map.key a.middle)
  p.rooms.filterMap fun b => (far[map.key b.middle]?).map fun n => (a.place,b.place,n)

/-- Ticks for a way of `paces`, rounded up. `speed` is in meters for each second and `tick` in seconds, so 60 gives minutes. Use it as `travel` of a `CaseFile`. -/
def ticks (paces : List (P × P × Nat)) (speed : Rat := 6/5) (tick : Rat := 60) (a b : P) : Option Nat :=
  if speed ≤ 0 || tick ≤ 0 then none else (paces.find? fun x => x.1 = a && x.2.1 = b).map fun x => ((x.2.2 : Rat)/(speed*tick)).ceil.toNat

/-- A room without the half meter next to its walls holds this point on the ground. -/
def Room.holds (r : Room P) (q : Vec) (edge : Float := 0.5) : Bool :=
  r.at_.x+edge ≤ q.x && q.x ≤ r.at_.x+r.size.x-edge && r.at_.y+edge ≤ q.y && q.y ≤ r.at_.y+r.size.y-edge && (q.z-r.at_.z).abs ≤ 1

/-- Pairs of different rooms: somebody on foot in the first room sees the head of somebody on foot in the second room. Nobody stands nearer than half a meter to a wall.
`eye` is the height of both heads. The walk starts in the middle of the first room of the plan, so rooms without a way from there are missing.
`level` holds what blocks the view. If people shut the doors behind them, give the level with open doors as `walk`. -/
def views (level : Blockout) (eye : Float := 1.5) (radius : Float := 100) (walk : Blockout := level) : List (P × P) := Id.run do
  let some start := p.rooms.head? | return []
  let map := nav walk start.middle radius
  let places := map.floor.toList.map fun x => map.place x.1
  let scene := Scene.blocks level
  let stands := p.rooms.map fun r => (r.place,(places.filter (r.holds ·)).map (·+⟨0,0,eye⟩))
  let pairs := stands.zipIdx.flatMap fun ((a,x),i) => (stands.drop (i+1)).filterMap fun (b,y) =>
    if x.any fun s => y.any fun t => Scene.clear scene s t then some (a,b) else none
  return pairs.flatMap fun (a,b) => [(a,b),(b,a)]
end Plan

namespace Blockout

/-! ## Things to find -/

/-- A thing that the player must notice. `height` is its size in meters across the line of view. -/
structure Clue (K : Type) where
  key : K
  at_ : Vec
  height : Float
  deriving Repr, Inhabited

/-- How the player looks at things. `eye` is the height of the eyes, `reach` the greatest distance from the eyes at which the player can use a thing, `tall` the vertical angle of the picture in degrees and `lines` its height. -/
structure Looker where
  eye : Float := 1.55
  reach : Float := 2.6
  tall : Float := 60
  lines : Float := 1080
  deriving Repr, Inhabited

/-- The best place on foot for a thing, and the lines of the picture that the thing fills there. -/
structure Look where
  from_ : Vec
  lines : Float
  deriving Repr, Inhabited

/-- Look at a thing from each place of `map` within reach and keep the place with the largest picture. The line of view ends six centimeters before the point of the thing, so a thing can lie on a table. -/
def Looker.best? (l : Looker) (map : Nav) (scene : Array Scene) (at_ : Vec) (height : Float) : Option Look :=
  map.floor.toList.foldl (init := none) fun best (k,_) =>
    let eye := map.place k+⟨0,0,l.eye⟩
    let d := at_-eye
    if d.length < 0.1 || l.reach < d.length then best else
    let v : Viewpoint := {at_ := eye, aim := at_, tall := l.tall}
    let size := v.fills at_ height*l.lines
    if best.any (size ≤ ·.lines) || !v.sees scene (at_-d.unit.scale 0.06) then best else some ⟨map.place k,size⟩

inductive ClueIssue (K : Type) where
  /-- No place on foot within reach has a free view of the thing. -/
  | unseen (key : K)
  /-- The thing fills only this many lines at the best place. -/
  | small (key : K) (lines : Float)
  deriving Repr, BEq

/-- Things that a player who walks from `start` cannot see, or sees in fewer than `least` lines. `level` holds the furniture and the open doors. A place in the picture says nothing about contrast, light or attention. -/
def clueIssues {K : Type} (level : Blockout) (start : Vec) (clues : List (Clue K)) (least : Float := 40) (l : Looker := {}) (radius : Float := 100) : List (ClueIssue K) :=
  let map := nav level start radius
  let scene := Scene.blocks level
  clues.filterMap fun c => match l.best? map scene c.at_ c.height with
    | none => some (.unseen c.key)
    | some b => if b.lines < least then some (.small c.key b.lines) else none

end Blockout
end Gamelib
