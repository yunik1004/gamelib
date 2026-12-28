import Gamelib.Core.Decimal
import Gamelib.Simulation.Racing.Course
import Gamelib.Space.Blockout.Trek
import Gamelib.Space.Viewpoint
import Gamelib.Verification.Balance.Lab

/-! A race course as solids: which corners the player sees in time, and whether a hole in the rail leads out of the course.

Limits: the solids hold the main road and the houses that you give. The other ways are not part of them. -/

namespace Gamelib.Racing
open Blockout (Vec)

/-- Rails stand 2.5 meters beside the road and have a height of 1.4 meters. Pieces with the tag "gap" have no ground. -/
def build : Road.Lane.Build := {tile := 5, thick := 0.5, edge := 2.5, rail := 1.4, skip := ["gap"]}

namespace Course
variable (c : Course)

/-- The course with houses and other solids as a level. The runner is a round body with the size and the speed of a vehicle. It can turn on the spot, so it is more agile than each vehicle. -/
def level (houses : List Blockout.Solid := []) (b : Road.Lane.Build := build) (speed : Float := 22) : Blockout :=
  {solids := (c.main.solids "road" b ++ houses).toArray, runner := {radius := 0.6, height := 1.4, mass := 150, speed, accel := 15, jump := 0}}

/-- A search for a way out of the road. It starts at the distance `s` and tries to reach the box `goal`. Put a floor with the goal into `houses`, or a body that leaves the road falls into nothing. A search without a result is no proof that nobody gets out. -/
def escape (s : Float) (goal size : Vec) (houses : List Blockout.Solid := []) (b : Road.Lane.Build := build) : Blockout.Trail :=
  {level := {c.level houses b with tick := 0.05}, start := c.main.point s 0 0, finish := ⟨goal,size⟩}

/-- The middle of a yard of ten meters beside the road, `ahead` meters after the distance `s`. The answer is `none` if another part of the road is too near. -/
def yard? (b : Road.Lane.Build) (s ahead side : Float) : Option Vec :=
  let off := (c.main.at_ (s+ahead)).width/2+b.edge+5
  let p := c.main.point (s+ahead) (side*off) 0
  if (c.main.nearest p).gap < off-0.5 || c.main.clear p 5 < 0 then none else some p

/-- The places of the searches of `leaks`: a start on the road and a side. -/
def probes (every : Float) : List (Float × Float) := (c.main.marks every).flatMap fun s => [(s,1.0),(s,-1.0)]

/-- Search on both sides of the road for a hole in the rail. A search starts each `every` meters. It tries to reach a small yard that lies `ahead` meters before it and touches the rail. The answer lists the starts and the sides, with 1 for the left side. A yard that touches another part of the road is left out, and `unread` lists these places.
Measure the power of this check: open one tile after another with `Build.gaps`, and count how many of them the search finds. -/
def leaks (houses : List Blockout.Solid := []) (b : Road.Lane.Build := build) (every ahead : Float := 12) (hunt : Blockout.Hunt := {width := 12, hold := 6, decisions := 14}) : List (Float × Float) :=
  let places := c.probes every
  let search (places : Array (Float × Float)) (i : Nat) : Option (Float × Float) := do
    let (s,side) ← places[i]?
    let yard ← c.yard? b s ahead side
    let floor : Blockout.Solid := .box "yard" (yard-⟨0,0,0.8⟩) ⟨1,1,1⟩
    let floor := {floor with shape := .box ⟨10,10,0.6⟩, turns := [(⟨0,0,1⟩,(c.main.at_ (s+ahead)).heading)]}
    let trail := c.escape s (yard+⟨0,0,0.5⟩) ⟨5,5,3⟩ (floor :: houses) b
    -- Solids far away cannot touch the body, and without them the search is faster.
    let near := trail.level.solids.filter fun x => (x.at_-trail.start).length-x.shape.reach < 3*ahead+20
    let out := {trail with level := {trail.level with solids := near}}.run? hunt
    if out.script?.isSome then some (s,side) else none
  (Lab.sweep places.length (search places.toArray)).filterMap id

/-- Starts of `leaks` without a free yard. The search does not look at them. -/
def unread (b : Road.Lane.Build := build) (every ahead : Float := 12) : List (Float × Float) :=
  (c.probes every).filter fun (s,side) => (c.yard? b s ahead side).isNone

/-- The distances at which a bend begins. Two bends in a row with the same direction count once. -/
def corners : List Float :=
  let l := c.main.road.pieces.zip (c.main.legs.toList.map (·.1))
  (l.zipIdx.filter fun ((q,_),i) => q.turn != 0 && 0 < q.length &&
    match (if i == 0 then l.getLast? else l[i-1]?) with | some (p,_) => p.turn*q.turn ≤ 0 | none => true).map (·.1.2)

/-- For each corner: its distance and the seconds from the first lasting sight of it to its start at a constant speed, up to `most`. The camera follows the middle of the road. It sees a corner if a point `into` meters behind the start of the bend and 0.3 meters above the road is in the picture and no solid
hides it. The check looks at ten moments in a second. -/
def warnings (scene : Array Blockout.Scene) (cam : Viewpoint.Chase) (speed : Float) (most : Float := 3) (into : Float := 6) : List (Float × Float) :=
  c.corners.map fun s =>
    let n := (most*10).round.toUInt64.toNat
    let views := (List.range (n+1)).map fun k =>
      let t := k.real/10-most
      let p := c.main.at_ (s+t*speed)
      (t,cam.at_ p.at_ p.heading)
    (s,Viewpoint.warning scene views (c.main.point (s+into) 0 0.3))

end Course
end Gamelib.Racing
