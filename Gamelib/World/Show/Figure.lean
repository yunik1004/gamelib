import Gamelib.World.Show.Watch

/-! Which animation each body shows, read from the body itself: its support, its speed, its orders and what happened to it. No rule calls an animation. A table of `Clip`s goes from the most important
state to the least one. The first clip whose state holds plays, for example `hurt` before `swing` before `walk` before `stand`.

The clip gives a name and a time, and `Pose.weights` tells how much each clip counts. Two clips of different speeds mix, for example a walk and a run. A change that comes during a fade starts from
the picture of this moment, so nothing jumps. `Show.Doll` draws a puppet with it, and any engine can use the weights.

Limits: one state at a time for each body. Use a second table for the upper body. -/

namespace Gamelib.World.Show
open Blockout (Vec)

/-- One row of the table. `long` is the length in seconds. A clip that does not loop plays to its end after its state is over, unless a row before it comes. `stride` is the speed in meters per second
at which the feet of the clip stand on the ground. The clip then plays faster or slower, between `slow` and `fast`, so that the feet do not slide. `contact` is the time in the clip at which a blow
lands. `faster` names a clip for a higher speed and this speed. Between the two strides both clips mix, and they must have the same length and begin with the same foot. -/
structure Clip where
  name : String
  on : State
  long : Float := 1
  loops : Bool := true
  stride : Float := 0
  slow : Float := 0.5
  fast : Float := 1.6
  fade : Float := 0.1
  contact : Option Float := none
  faster : Option (String × Float) := none
  deriving Repr, BEq, Inhabited

/-- What a body shows now. `old` are the clips that fade out, with their times and their parts at the change, and `mix` is the part of the new one. `also` is a second clip at the same time, with its
part of the new one. `way` is the direction of the movement to the left of the nose in degrees, for steps to the side and back. `lean` is the change of the speed along the nose and to the left, in
meters per second squared. -/
structure Pose where
  row : Nat
  clip : String
  time : Float := 0
  rate : Float := 1
  old : List (String × Float × Float) := []
  mix : Float := 1
  also : Option (String × Float) := none
  way : Float := 0
  lean : Float × Float := (0,0)
  velocity : Vec := {}
  /-- The speed at which the feet stand on the ground if the clip plays with the rate one. Zero for clips without steps. -/
  stride : Float := 0
  deriving Repr, BEq, Inhabited

/-- The clips of a pose with their times and their parts, which make one together. -/
def Pose.weights (p : Pose) : List (String × Float × Float) :=
  let new := match p.also with
    | some (n,k) => [(p.clip,p.time,p.mix*(1 - k)),(n,p.time,p.mix*k)]
    | none => [(p.clip,p.time,p.mix)]
  (new ++ p.old.map fun (n,t,k) => (n,t,k*(1 - p.mix))).filter (1e-6 < ·.2.2)

private def pose (w : World) (table : Array Clip) (i : Id) (t : Thing) (old : Option Pose) : Option Pose :=
  let busy (k : Nat) : Bool := old.any fun p => p.row == k && (table[k]?).any fun c => !c.loops && p.time < c.long
  match (Array.range table.size).find? fun k => busy k || (table[k]?).any (·.on.holds w i t) with
  | none => none
  | some k =>
    let c := table.getD k default
    let v := motion t
    let dt := w.tick*w.pace i
    let speed := v.length
    let part : Float := match c.faster with | some (_,most) => max 0 (min 1 ((speed - c.stride)/max 1e-6 (most - c.stride))) | none => 0
    let stride := match c.faster with | some (_,most) => c.stride + (most - c.stride)*part | none => c.stride
    let rate := if stride ≤ 0 then 1 else max c.slow (min c.fast (speed/stride))
    let (x,y) := (v.dot t.frame.ex,v.dot t.frame.ey)
    let push : Vec := match old with | some p => (v - p.velocity).scale (1/w.tick) | none => {}
    let also := if 0 < part then c.faster.map fun (n,_) => (n,part) else none
    let base : Pose := {row := k,clip := c.name,rate,way := if speed < 0.1 then 0 else Angle.degrees (y.atan2 x),lean := (push.dot t.frame.ex,push.dot t.frame.ey),velocity := v,stride,also}
    some <| match old with
    | none => base
    | some p =>
      -- The same state in a new event begins again.
      let again := !c.loops && (match c.on with | .did .. | .got .. => c.on.holds w i t | _ => false)
      if p.row == k && !again then
        let time := p.time + dt*rate
        let time := if c.loops then time - (time/c.long).floor*c.long else min c.long time
        let mix := if c.fade ≤ 0 then 1 else min 1 (p.mix + dt/c.fade)
        {base with time,old := if mix < 1 then p.old.map fun (n,t,k) => (n,t + dt,k) else [],mix}
      else {base with old := if c.fade ≤ 0 then [] else p.weights,mix := if c.fade ≤ 0 then 1 else 0}

/-- The poses of all things for which `who` holds. A body for which no row fits has no pose. -/
def figures (table : List Clip) (who : State := .stat "walk") : View (Array (Option Pose)) (Array (Option Pose)) :=
  let table := table.toArray
  ⟨fun _ => #[],fun w l =>
    let l := w.things.mapIdx fun i t => if t.gone || t.parts.isEmpty || !who.holds w i t then none else pose w table i t (l.getD i none)
    (l,l)⟩

/-! ## Checks. `shown` is `(figures table).over reel`. -/

/-- The bodies that show nothing at some time: the first time of each one. -/
def bare (reel : Array World) (shown : Array (Array (Option Pose))) (who : State := .stat "walk") : List (Id × Float) := Id.run do
  let mut out := #[]
  for w in reel, l in shown do
    for (t,i) in w.things.zipIdx do
      if !t.gone && !t.parts.isEmpty && who.holds w i t && (l.getD i none).isNone && !out.any (·.1 == i) then out := out.push (i,w.time)
  return out.toList

/-- Feet that slide: the clip, the time and the speed of the feet over the ground, where it is more than `most` meters per second. Only clips with a stride count, and only while they do not fade. One
entry for each clip. -/
def slides (table : List Clip) (reel : Array World) (shown : Array (Array (Option Pose))) (most : Float := 0.5) : List (String × Float × Float) := Id.run do
  let table := table.toArray
  let mut out := #[]
  for w in reel, l in shown do
    for p in l do
      let some p := p | continue
      let some c := table[p.row]? | continue
      let slip := (p.velocity.length - p.stride*p.rate).abs
      if 0 < c.stride && 1 ≤ p.mix && most < slip && !out.any (·.1 == c.name) then out := out.push (c.name,w.time,slip)
  return out.toList

/-- Blows whose picture does not fit: the clip, the time of the hit, and how much later than the contact in the picture the hit comes, in seconds. The body shows a clip with a contact when it hits
somebody. -/
def misses (table : List Clip) (reel : Array World) (shown : Array (Array (Option Pose))) (most : Float := 0.05) : List (String × Float × Float) := Id.run do
  let table := table.toArray
  let mut out := #[]
  for w in reel, l in shown do
    for e in w.events do
      if e.kind != "hit" then continue
      let some p := e.who.bind fun i => l.getD i none | continue
      let some c := (table[p.row]?).bind (·.contact) | continue
      if most < (p.time - c).abs then out := out.push (p.clip,w.time,p.time - c)
  return out.toList

/-- Clips that change again sooner than after `least` seconds: the body, the clip and the time. Such a picture trembles, for example between two speeds. Clips that play only once do not count. -/
def trembles (table : List Clip) (reel : Array World) (shown : Array (Array (Option Pose))) (least : Float := 0.1) : List (Id × String × Float) := Id.run do
  let table := table.toArray
  let mut since : Array (Option (Nat × Float)) := #[]
  let mut out := #[]
  for w in reel, l in shown do
    let mut next := #[]
    for (p,i) in l.zipIdx do
      let old := since.getD i none
      let some p := p | next := next.push none; continue
      match old with
      | some (k,t) =>
        if k == p.row then next := next.push old else
          if w.time - t < least - 1e-6 && 0 < t && ((table[k]?).any (·.loops)) then out := out.push (i,(table.getD k default).name,w.time)
          next := next.push (some (p.row,w.time))
      | none => next := next.push (some (p.row,w.time))
    since := next
  return out.toList

end Gamelib.World.Show
