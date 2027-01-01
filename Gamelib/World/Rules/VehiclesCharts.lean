import Gamelib.World.Rules.VehiclesTools
import Std.Data.HashMap

/-! Charts: the depth of the water, the height of the land below a line, and the fastest way around coasts, hills and storms. These tools only read the world.

`chartWay` searches on a grid with 16 directions. The caller says how fast a vehicle goes at a place in a direction, so wind, currents, shallow water, mountains and dangerous areas all fit into one
function. `sailing` is such a function for ships.

Limits: a thing that is smaller than the grid can lie between two points. The way belongs to the moment of the search. -/

namespace Gamelib.World.Rules.Vehicles
open Blockout (Vec)

/-- The height of the water at a place on the map, for the uppermost area that is denser than `least`. -/
def waterTop (w : World) (p : Vec) (least : Float := 100) : Option Float := w.areas.foldl (init := none) fun m a =>
  if a.density < least || (p.x - a.at_.x).abs > a.size.x/2 || (p.y - a.at_.y).abs > a.size.y/2 then m else
    let z := a.at_.z + a.size.z/2
    if m.all (· < z) then some z else m

/-- The depth of the water at a place on the map in meters, down to something that does not move. There is none without water, and deep water counts as `most`. -/
def waterDepth (w : World) (p : Vec) (most : Float := 1000) : Option Float := do
  let z ← waterTop w p
  -- From above the water, so that land over the surface counts as no water.
  match w.ray {p with z := z + 500} ⟨0,0,-1⟩ (most + 500) fun k => 0 < (w.things.getD k default).mass || 0 < (w.things.getD (root w.things k) default).mass with
  | some s => if z ≤ s.at_.z then none else some (z - s.at_.z)
  | none => some most

/-- The height of the land below a straight line, as pairs of the meters along it and the height. `high` is over all land. -/
def profile (w : World) (a b : Vec) (count : Nat := 40) (high : Float := 20000) : List (Float × Float) := (List.range (count+1)).filterMap fun k =>
  let q := a + (b - a).scale (k.real/(max 1 count).real)
  (w.ray {q with z := high} ⟨0,0,-1⟩ (2*high) fun k => 0 < (w.things.getD k default).mass).map fun s => ((q - a).flat.length,s.at_.z)

private structure Node where
  cost : Float
  from_ : Int × Int
  turn : Int × Int
  done : Bool := false
  deriving Inhabited

private def steps : List (Int × Int) := [(1,0),(2,1),(1,1),(1,2),(0,1),(-1,2),(-1,1),(-2,1),(-1,0),(-2,-1),(-1,-1),(-1,-2),(0,-1),(1,-2),(1,-1),(2,-1)]

/-- The corners of the fastest way from `a` to `b` with the goal at the end, and its seconds. `speed` gives the meters per second at a place in a direction of the length one, and zero closes it.
`fast` is the greatest speed of all. `turn` is the seconds of a corner. The search looks at up to `most` places, and without a way the answer is none. -/
def chartWay (speed : Vec → Vec → Float) (a b : Vec) (cell fast : Float) (turn : Float := 0) (most : Nat := 20000) : Option (List Vec × Float) := Id.run do
  let place (k : Int × Int) : Vec := a + ⟨k.1.real*cell,k.2.real*cell,0⟩
  let guess (k : Int × Int) : Float := (b - place k).flat.length/fast
  let wide := cell/fast
  let mut map : Std.HashMap (Int × Int) Node := .ofList [((0,0),{cost := 0,from_ := (0,0),turn := (0,0)})]
  let least := guess (0,0)
  let mut queue : Array (Array (Int × Int)) := #[#[(0,0)]]
  let mut i := 0
  let mut count := 0
  let mut found := none
  while i < queue.size && count < most && found.isNone do
    let row := queue.getD i #[]
    if row.isEmpty then i := i+1; continue
    let k := row.back!
    queue := queue.set! i row.pop
    let some node := map[k]? | continue
    if node.done then continue
    map := map.insert k {node with done := true}
    count := count+1
    let p := place k
    if (b - p).flat.length ≤ 1.2*cell then found := some (k,node.cost); continue
    for (x,y) in steps do
      let to_ := (k.1+x,k.2+y)
      if (map[to_]?).any (·.done) then continue
      let d : Vec := ⟨x.real,y.real,0⟩
      let n := d.length
      let d := d.scale (1/n)
      -- The middle of a long step needs a free place too.
      let u := min (speed p d) (min (speed (place to_) d) (if n ≤ 1 then 1e9 else speed (p + d.scale (n*cell/2)) d))
      if u < 1e-3 then continue
      let cost := node.cost + n*cell/u + (if node.turn == (0,0) || node.turn == (x,y) then 0 else turn)
      if (map[to_]?).all fun o => cost < o.cost - 1e-9 then
        map := map.insert to_ {cost,from_ := k,turn := (x,y)}
        let f := max i (min 100000 ((cost + guess to_ - least)/wide).toUInt64.toNat)
        if queue.size ≤ f then queue := queue ++ Array.replicate (f + 1 - queue.size) #[]
        queue := queue.modify f (·.push to_)
  let some (last,cost) := found | return none
  let mut out := [b]
  let mut k := last
  let mut way := (0,0)
  for _ in [0:most+1] do
    let some node := map[k]? | break
    if k == (0,0) then break
    -- Only corners count.
    if node.turn != way && k != last then out := place k :: out
    way := node.turn
    k := node.from_
  return some (out,cost)

/-- The speed of a ship for `chartWay`. It needs `deep` meters of water and has the speed `top`, or the part of the wind in a table of the angle between its way and the place where the wind comes
from, in degrees. The current helps it or holds it back. -/
def sailing (w : World) (deep top : Float) (polar : List (Float × Float) := []) : Vec → Vec → Float :=
  let air := media w
  fun p d => if (waterDepth w p).all (· < deep) then 0 else
    let z := (waterTop w p).getD 0
    let flow := (air {p with z := z - 0.5}).flow
    let u := if polar.isEmpty then top else
      let wind := (air {p with z := z + 10}).flow
      let n := wind.flat.length
      if n < 0.1 then 0 else n*table polar (Angle.degrees (bound (-1) 1 (-(d.dot wind.flat.unit))).acos)
    -- Against a side current the ship steers a little to the side.
    let along := flow.dot d
    let aside := (flow.flat - d.scale along).length
    if u ≤ aside then 0 else max 0 ((u*u - aside*aside).sqrt + along)

end Gamelib.World.Rules.Vehicles
