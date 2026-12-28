import Gamelib.Core.Decimal
import Gamelib.Simulation.Siege.Players

/-! A map of `Siege` with real sizes in meters: roads, ways through the air and round places for towers. Check that everything fits, build it from solids, and turn it into whole centimeters for the simulation. -/

namespace Gamelib.Siege
open Blockout (Vec)

/-- `size` is the ground, with one corner at the origin. `skies` are ways that need no ground. A pack counts the roads first and then the skies.
`foot` is the radius of a place for a tower. `apart` is the free ground between two places and `edge` the free ground between a place and the border of the map. `beside` is the free ground between a place and a road. -/
structure Site where
  size : Vec
  roads : List Road
  skies : List Road := []
  pads : List Vec
  foot : Float := 0.9
  apart : Float := 0.5
  beside : Float := 0.4
  edge : Float := 0.6
  deriving Repr, BEq, Inhabited

namespace Site
variable (s : Site)
def ways : List Road := s.roads ++ s.skies

inductive Issue where
  | road (i : Nat) (issue : Road.Issue)
  /-- The place stands on the road or too near to it. The number is the free ground in meters. -/
  | beside (pad road : Nat) (free : Float)
  | crowded (a b : Nat) (free : Float)
  | border (pad : Nat)
  /-- The solids of the map have a fault. -/
  | solid (issue : Blockout.Issue)
  deriving Repr, BEq

/-- The ground, the roads and the places as solids. The ground reaches `margin` meters over the border on all sides, so roads can enter. -/
def level (margin : Float := 2) (build : Road.Lane.Build := {}) : Blockout :=
  let (deep,wide) : Vec × Vec := (⟨0,0,1⟩,⟨2*margin,2*margin,1⟩)
  let ground := Blockout.Solid.box "ground" (s.size.flat.scale 0.5-deep.scale 0.5) (s.size.flat+wide)
  let roads := s.roads.zipIdx.flatMap fun (r,i) => r.lane.solids s!"road {i}" build
  let pads := s.pads.zipIdx.map fun (p,i) => ({name := s!"pad {i}", shape := .cylinder s.foot 0.4, at_ := {p with z := p.z+0.2}} : Blockout.Solid)
  {solids := (ground :: roads ++ pads).toArray}

/-- All faults of the map. Sharp corners of a road are allowed. The check of the solids is a part of it. -/
def issues : List Issue :=
  let lanes := s.roads.map Road.lane
  (s.ways.zipIdx.flatMap fun (r,i) => (r.issues (sharp := true)).map (.road i)) ++
  (s.pads.zipIdx.flatMap fun (p,i) =>
    (lanes.zipIdx.filterMap fun (l,j) => let free := l.clear p s.foot; if free < s.beside then some (.beside i j free) else none) ++
    ((s.pads.zipIdx.drop (i+1)).filterMap fun (q,j) => let free := (q-p).flat.length-2*s.foot; if free < s.apart then some (.crowded i j free) else none) ++
    let b := s.foot+s.edge
    if b ≤ p.x && b ≤ p.y && p.x ≤ s.size.x-b && p.y ≤ s.size.y-b then [] else [.border i]) ++
  s.level.issues.map .solid

/-- The map in whole centimeters. The waves, the money and the rest come from `f`. -/
def field (f : Field) (grain : Nat := 50) : Field :=
  let cm (x : Float) : Int := (x*100).round.toInt64.toInt
  {f with ways := s.ways.map fun r => .ofRoad r.lane grain, pads := (s.pads.map fun p => (cm p.x,cm p.y)).toArray}

/-- Meters of each way that lie within `range` meters of each place: one row for each place. -/
def cover (range : Float) (ways : List Road := s.ways) : List (List Float) :=
  let lanes := ways.map Road.lane
  s.pads.map fun p => lanes.map fun l => Road.Lane.total (l.covered p range)

/-- The part of all roads that each place sees. The numbers lie between zero and one. -/
def shares (range : Float) : List Float :=
  let all := (s.roads.map fun r => r.lane.length).sum
  (s.cover range s.roads).map (·.sum/all)

/-- Seconds that an enemy without a slow needs for each way. `ticks` is the number of ticks in a second. -/
def walks (foe : Foe) (ticks : Nat) : List Float := s.ways.map fun r => r.lane.length*100/(foe.speed*ticks).real
end Site

/-- Health that a stage takes in `ticks` ticks from a crowd of equal enemies in a row with `gap` centimeters between them, after the armor. Range, walking and auras do not count, so use it only to compare towers. An enemy of a layer that the stage does not hit gives zero. -/
def Stage.power (s : Stage) (foe : Foe) (crowd : Nat := 1) (gap : Nat := 80) (ticks : Nat := 50) (hurt : Foe → Effect → Nat := (lanes default).hurt) : Rat :=
  if s.every = 0 || !s.layers.contains foe.layer then 0 else
  let hit (part : Nat) := hurt foe {s.effect with damage := s.effect.damage*part/100}
  let shot := match s.spread with
    | .one => min 1 crowd*hit 100
    | .ball r => min crowd (1+2*(r/max 1 gap))*hit 100
    | .all => crowd*hit 100
    | .chain n jump keep => ((List.range (if gap ≤ jump then min crowd (n+1) else min crowd 1)).foldl (fun (sum,part) _ => (sum+hit part,part*keep/100)) (0,100)).1
  (shot*ticks : Nat)/(s.every : Nat)

/-- The health of all enemies of each wave. It knows no armor and no speed. -/
def threat (g : Siege) (f : Field) : List Rat := f.waves.zipIdx.map fun (w,k) => (((g.spawns f k w).map (·.2.1.health)).sum : Nat)

end Gamelib.Siege
