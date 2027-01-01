import Gamelib.World.Rules.VehiclesTools

/-! Water inside a hull: holes, rooms with walls, hatches, pumps, ballast tanks and the pressure of deep water. The rule `fluid` lifts the hull. The rules here only add the weight of the water, so a
ship lists to its holes, turns over or sinks by itself.

* `leaks` lets water in through holes and hatches. The meter `water:ROOM` holds cubic meters and the meter `hole:ROOM` square meters. Damage of any kind can fill the hole. The pumps move `pumps`
  cubic meters in a second from the room `what` of the order `pump`, or from the fullest room. The order `mend` closes `mends` square meters in a second.
* `tanks` fills and empties ballast tanks by the lever `ballast` from 0 to 1. To blow a tank deep down costs more of the meter `bottles`.
* `pressure` squeezes a hull below the surface: the stat `squeeze` is the part of the volume lost in 100 meters. Below the stat `crush` in meters the hull breaks, below `safe` it begins to leak.

Limits: water in a room has a flat surface and runs at once. The weight of a room that is half full moves to the low side by the width of the room, which stands for the free surface. -/

namespace Gamelib.World.Rules.Vehicles
open Blockout (Vec)

/-- A room in a hull. `at_` is its middle in the axes of the body and `size` its size in meters. Water fills the part `open_` of it. Its walls are tight up to the part `walls` of its height. `next`
names the rooms to which higher water runs. `hatch` is an opening: its place and its area in square meters. -/
structure Room where
  name : String
  at_ : Vec
  size : Vec
  open_ : Float := 0.7
  walls : Float := 0.9
  next : List String := []
  hatch : Option (Vec × Float) := none
  deriving Repr, BEq, Inhabited

def Room.space (r : Room) : Float := r.open_*r.size.x*r.size.y*r.size.z

/-- The water at a place and the height of its surface. -/
private def sea (w : World) (p : Vec) : Option (Area × Float) :=
  w.areas.foldl (init := none) fun m a =>
    if 100 < a.density && (p.x - a.at_.x).abs ≤ a.size.x/2 && (p.y - a.at_.y).abs ≤ a.size.y/2 && a.at_.z - a.size.z/2 ≤ p.z then
      let z := a.surface w.gravity w.time p
      if m.all (·.2 < z) then some (a,z) else m
    else m

/-- The meters of water above a place, or nothing in the dry. -/
def depthAt (w : World) (p : Vec) : Option Float := (sea w p).bind fun (_,z) => if p.z < z then some (z - p.z) else none

/-- Water in the rooms of all things whose stat is the first part of a pair. Each room adds the meters `water:ROOM` and `hole:ROOM` to the thing. -/
def leaks (sets : List (String × List Room)) : Rule Unit := .of "leaks" fun w => Id.run do
  let mut out := #[]
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.mass ≤ 0 then continue
    let some (_,rooms) := sets.find? fun (s,_) => 0 < t.base s | continue
    let dt := w.tick*w.pace i
    let level (r : Room) : Float := t.level ("water:" ++ r.name)
    let pumped := match (w.order? i "pump") with
      | some o => if o.what == "" then none else some o.what
      | none => none
    let fullest := (rooms.foldl (init := (none : Option Room)) fun m r => if 0 < level r && m.all (level · < level r) then some r else m).map (·.name)
    let drain := pumped.or fullest
    let patch := (w.order? i "mend").map fun o => if o.what != "" then o.what else
      ((rooms.foldl (init := (none : Option Room)) fun m r => if m.all (fun q => t.level ("hole:" ++ q.name) < t.level ("hole:" ++ r.name)) then some r else m).map (·.name)).getD ""
    for r in rooms do
      let (wn,hn) := ("water:" ++ r.name,"hole:" ++ r.name)
      if (t.meter? wn).isNone then
        out := out ++ #[.meter i wn (some ⟨0,r.space,0⟩),.meter i hn (some ⟨0,1000,0⟩)]
        continue
      let inside := level r
      let pull := w.pull t.at_
      let weight := pull.length
      let part := inside/r.space
      let f := t.frame
      let mid := f.toWorld r.at_
      let low := mid - ⟨0,0,r.size.z/2⟩
      let mut more : Float := 0
      if let some (_,z) := sea w low then
        -- The hole lies a quarter above the floor of the room.
        let head := z - max (low.z + 0.25*r.size.z) (low.z + part*r.size.z)
        let hole := t.level hn
        if 0 < hole && 0 < head then more := more + 0.6*hole*(2*weight*head).sqrt*dt
      if let some (p,area) := r.hatch then
        let p := f.toWorld p
        if let some d := depthAt w p then more := more + 0.6*area*(2*weight*d).sqrt*dt
      if drain == some r.name then more := more - w.stat i "pumps"*dt
      -- Water above the wall runs on.
      for q in rooms do
        let flow (a b : Room) : Float :=
          let over := level a - a.space*a.walls
          if 0 < over && a.next.contains b.name && level b/b.space < level a/a.space then min over (0.25*b.space)*min 1 (2*dt)/a.next.length.real else 0
        more := more - flow r q + flow q r
      if more != 0 then out := out.push (.fill i wn more)
      if patch == some r.name && 0 < t.level hn then out := out.push (.fill i hn (-(w.stat i "mends")*dt))
      if 0 < inside then
        -- The water lies at the low side and in the lower part of the room.
        let wide (e : Vec) (s : Float) : Float := let k := -e.z; bound (-s/3) (s/3) (s*s/(12*max 0.1 (r.size.z*part))*k)*(if 0.98 < part then 0 else 1)
        let p := f.toWorld (r.at_ + ⟨wide f.ex r.size.x,wide f.ey r.size.y,r.size.z*(part-1)/2⟩)
        let density := ((sea w low).map (·.1.density)).getD 1000
        out := out.push (.push i (pull.scale (inside*density)) (some p))
  return out

/-- Ballast tanks: each has a place in the body and cubic meters. The lever `ballast` tells how full they are. `bottles` is the part of the meter `bottles` for one blow at the surface, and each ten
meters of depth cost the same again. The stat `rate:ballast` of `levers` gives the speed. -/
def tanks (sets : List (String × List (Vec × Float))) (bottles : Float := 0.25) : Rule (List (Id × Float)) := .keep "tanks" (fun _ => []) fun w old => Id.run do
  let mut out := #[]
  let mut next := []
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.mass ≤ 0 then continue
    let some (_,l) := sets.find? fun (s,_) => 0 < t.base s | continue
    let full := bound 0 1 (lever w i t "ballast")
    next := (i,full) :: next
    let before := ((old.find? (·.1 == i)).map (·.2)).getD full
    let water := (sea w t.at_).map (·.1.density)
    if full < before && (t.meter? "bottles").isSome then
      let cost := (before - full)*bottles*(1 + ((depthAt w t.at_).getD 0)/10)
      -- Without air the water stays in.
      out := out.push (if cost ≤ t.level "bottles" then .fill i "bottles" (-cost) else .fill i "ballast" (before - full))
    if 0 < full then for (p,v) in l do out := out.push (.push i ((w.pull t.at_).scale (v*full*(water.getD 1000))) (some (t.frame.toWorld p)))
  return (out,next)

/-- Deep water squeezes and breaks a hull. -/
def pressure : Rule Unit := .each "pressure" (fun t => 0 < t.base "crush" || 0 < t.base "squeeze") fun w i t => Id.run do
  let some d := depthAt w t.at_ | return #[]
  let mut out := #[.mark {who := i,stat := "hull",times := max 0 (1 - w.stat i "squeeze"*d/100)}]
  let (safe,crush) := (w.stat i "safe" (w.stat i "crush"),w.stat i "crush")
  if 0 < crush then
    if safe < d then
      if let some (n,_) := t.meters.find? fun (n,_) => n.startsWith "hole:" then out := out.push (.fill i n (0.0005*(d - safe)/max 1 (crush - safe)*w.tick))
    if crush < d then out := out.push (.hit {target := i,amount := (d - crush)*w.tick*5,kind := "crush",at_ := t.at_})
  return out

end Gamelib.World.Rules.Vehicles
