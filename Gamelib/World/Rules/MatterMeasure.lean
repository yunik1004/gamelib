import Gamelib.World.Rules.MatterJoints

/-! Measures of ropes, cloth and machines: how far they stretch, how many pieces are left, what hangs on a hook, and whether a run gains energy. This file has no rule.
Use it to tune a level, or as the
goal of a mission. Planets with their own pull do not count in the energy. -/

namespace Gamelib.World.Matter
open Blockout (Vec Frame)

/-- The energy of all free bodies in joules: height, speed and spin. Springs, charges and the heat of friction do not count. -/
def energyOf (w : World) : Float := w.things.foldl (fun e t => if t.gone || t.mass ≤ 0 then e else
  let f := t.frame
  let turns := if t.upright then 0 else t.inertia.x*(t.spin.dot f.ex)*(t.spin.dot f.ex) + t.inertia.y*(t.spin.dot f.ey)*(t.spin.dot f.ey) + t.inertia.z*(t.spin.dot f.ez)*(t.spin.dot f.ez)
  e + t.mass*(0.5*(t.velocity.dot t.velocity + turns) - (w.pull t.at_).dot t.at_*t.base "weight" 1)) 0

/-- The greatest rise of the energy above its start within some seconds. Without motors, wind and moved things it must stay near zero. A large value shows joints that are too stiff for the ticks. -/
def gainOf {σ : Type} (rules : Rule σ) (w : World) (seconds : Float) : Float := Id.run do
  let first := energyOf w
  let mut w := w
  let mut s := rules.start w
  let mut best := 0
  for _ in [0:w.ticks seconds] do
    (w,s) := step rules w s
    -- A world that bursts has no number for its energy.
    best := if energyOf w ≤ 1e300 then max best (energyOf w - first) else 1e300
  return best

/-- How far a thing lies after some seconds from its place in a run with half as long ticks. Something that just hits or misses an edge can differ much. -/
def unsureOf {σ : Type} (rules : Rule σ) (w : World) (i : Id) (seconds : Float) : Float :=
  let place (w : World) : Vec := (((run rules w (w.ticks seconds)).thing? i).map (·.at_)).getD {}
  (place w - place {w with tick := w.tick/2}).length

/-- How far each rope or rod of a kind is longer than its tie: 0 is not stretched, and 0.1 is a tenth longer. Slack ones are left out. -/
def stretchOf (axis : String) (w : World) : Array (Id × Id × Float) := w.things.zipIdx.flatMap fun (t,i) => if t.gone then #[] else
  (t.ties.filterMap fun (j,a,v) => if a != axis || v ≤ 0 then none else (w.thing? j).bind fun u =>
    let x := (u.at_ - t.at_).length/v - 1
    if 0 < x then some (i,j,x) else none).toArray

/-- The groups of things that ties of these kinds hold together. Things without such a tie are left out. So a rope in one piece gives one group, and a cut one gives two. -/
def piecesOf (axes : List String) (w : World) : List (List Id) := Id.run do
  let ways := w.things.toList.zipIdx.flatMap fun (t,i) => if t.gone then [] else t.ties.filterMap fun (j,a,v) => if 0 < v && axes.contains a && (w.thing? j).isSome then some (i,j) else none
  let mut near : Array (List Id) := .replicate w.things.size []
  for (i,j) in ways do near := (near.modify i (j :: ·)).modify j (i :: ·)
  let mut seen := Array.replicate w.things.size false
  let mut out := []
  for i in [0:w.things.size] do
    if seen.getD i true || (near.getD i []).isEmpty then continue
    seen := seen.set! i true
    let mut group := #[i]
    let mut at_ := 0
    while at_ < group.size do
      for j in near.getD (group.getD at_ 0) [] do
        if !seen.getD j true then
          seen := seen.set! j true
          group := group.push j
      at_ := at_+1
    out := group.toList :: out
  return out.reverse

/-- The mean force in newtons with which ropes and rods pull a thing along their way, as one vector. `links` is the memory of the rule `joints`. At rest the part along gravity is the weight that hangs
there. -/
def carriedBy (links : Array Link) (w : World) (i : Id) : Vec := links.foldl (fun sum l =>
  if !(l.joint.kind == .rope || l.joint.kind == .rod) then sum else
  match w.thing? l.a,w.thing? l.b with
  | some a,some b =>
    let d := (b.frame.toWorld l.pb - a.frame.toWorld l.pa).unit.scale l.pull
    if l.a == i then sum + d else if l.b == i then sum - d else sum
  | _,_ => sum) {}

/-- The weight of some things in newtons. -/
def weightOf (w : World) (l : List Id) : Float := l.foldl (fun s i => match w.thing? i with
  | some t => if t.mass ≤ 0 then s else s + t.mass*(w.pull t.at_).length*t.base "weight" 1
  | none => s) 0

end Gamelib.World.Matter
