import Gamelib.World.Rules.FightTool

/-! What sides fight for: zones to hold, loads to bring along a way, prizes to take home, and a ring that gets smaller. Any number of sides can take part. A zone, a load and a prize are
things of the world, so they can stand on a ship, move, sink or fall into a pit. Points are the good `point` of the thing that stands for a side, and each gain gives the event `score`.

Limits: points do not end a game. Another rule reads the goods, the events and the mark `contested` of a zone, which tells that the time may run over. -/

namespace Gamelib.World.Rules.Fight
open Blockout (Vec)

/-- The sides of all bodies near a place that can act, with their numbers of bodies. `far` counts from the place to the middle of a body. -/
private def crowd (w : World) (p : Vec) (far : Float) (skip : Id) : List (String × Nat) := Id.run do
  let mut out : List (String × Nat) := []
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.legs ≤ 0 || t.side == "" || i == skip || far < (t.at_ - p).length || w.stat i "act" 1 ≤ 0 then continue
    out := (t.side,((out.lookup t.side).getD 0) + 1) :: out.filter (·.1 != t.side)
  return out

/-- Two sides are friends by their pact. -/
private def friends (w : World) (a b : String) : Bool := a == b || match w.head? a,w.head? b with
  | some i,some j => (w.thing? i).any (0 < ·.tie j "peace")
  | _,_ => false

/-- One body of a side needs `seconds` to take a zone, and more bodies are faster, up to `most`. An old owner must be driven out first, in the same time. Without anybody the progress falls
back. Each zone gives `worth` points after each `every` seconds to its owner, but not while an enemy stands in it. -/
structure Capture where
  seconds : Float := 10
  most : Nat := 3
  worth : Nat := 1
  every : Float := 1
  deriving Repr, BEq, Inhabited

/-- Things with the stat `capture` are zones of this radius. The side of the thing is the owner. The meter `capture` is the progress of the side in its fact `taking`. -/
def capture (c : Capture := {}) : Rule Unit := .each "capture" (fun t => 0 < t.base "capture") fun w i t => Id.run do
  let some m := t.meter? "capture" | return #[.meter i "capture" (some ⟨0,c.seconds,0⟩)]
  let here := crowd w t.at_ (w.stat i "capture") i
  let owners := here.filter fun (s,_) => t.side != "" && friends w s t.side
  let others := here.filter fun (s,_) => !(t.side != "" && friends w s t.side)
  let mut out := #[]
  -- Others can wait for the end of a quarrel, for example with the end of a match.
  if 0 < m.value || 1 < here.length then out := out.push (.mark {who := i,stat := "contested",plus := 1})
  let tick := w.tick*w.pace i
  if t.side != "" && others.isEmpty && (w.time/c.every + 1e-6).floor < ((w.time + tick)/c.every + 1e-6).floor then out := out ++ Fight.award w t.side c.worth
  match others with
  | [] => if 0 < m.value then out := out.push (.fill i "capture" (-tick*(if owners.isEmpty then 1 else 2)))
  | (s,n) :: rest =>
    if !owners.isEmpty || rest.any fun (o,_) => !friends w s o then return out
    let n := rest.foldl (fun n x => n + x.2) n
    let step := tick*(min n c.most).real
    if (t.fact? "taking") != some s && 0 < m.value && !(rest.any fun (o,_) => t.fact? "taking" == some o) then return out.push (.fill i "capture" (-step))
    out := out ++ #[.learn i "taking" s,.fill i "capture" step]
    if c.seconds ≤ m.value + step then
      out := out ++ if t.side == "" then #[.side i s,.fill i "capture" (-c.seconds),.event {kind := "captured",who := some i,at_ := t.at_,what := s}]
        else #[.side i "",.fill i "capture" (-c.seconds),.event {kind := "lost",who := some i,at_ := t.at_,what := t.side}]
  return out

/-- A load with the stat `escort` goes along `way` while a body of its side is within so many meters and no enemy is. It gets orders to walk or to drive, so its own stats tell how fast it
is. More friends make it faster, up to `most`, which goes at the full speed. Without friends and with enemies it goes back with the part `back`, but not behind a stop in `gates`. The fact
`stop` is the next stop. At the end its side gets `worth` points, and also at each gate. -/
structure Escort where
  way : Array Vec
  most : Nat := 1
  back : Float := 0
  gates : List Nat := []
  worth : Nat := 1
  near : Float := 1
  deriving Repr, BEq, Inhabited

/-- A thing with the stat `escort` walks along the way while its own side is near and no other side is. -/
def escort (e : Escort) : Rule Unit := .each "escort" (fun t => 0 < t.base "escort") fun w i t => Id.run do
  let k := ((t.fact? "stop").bind (·.toNat?)).getD 0
  let here := crowd w t.at_ (w.stat i "escort") i
  let own := here.foldl (fun n (s,m) => if friends w s t.side then n+m else n) 0
  let foes := here.any fun (s,_) => !friends w s t.side
  let way (p : Vec) : Vec := level (w.up t.at_) (p - t.at_)
  let go (p : Vec) (part : Float) : Array Change := let d := way p; #[.order {who := i,verb := "go",aim := (d.unitOr {}).scale part}]
  let there (p : Vec) : Bool := (way p).length ≤ e.near
  if 0 < own && !foes then
    let some p := e.way[k]? | return #[]
    if there p then
      let award := if k+1 == e.way.size || e.gates.contains k then Fight.award w t.side e.worth else #[]
      return award ++ #[.learn i "stop" (toString (k+1)),.event {kind := if k+1 == e.way.size then "arrived" else "passed",who := some i,at_ := t.at_,amount := k.real}]
    return go p (min 1 (own.real/(max 1 e.most).real))
  if own == 0 && foes && 0 < e.back && 0 < k && !e.gates.contains (k-1) then
    let some p := e.way[k-1]? | return #[]
    if there p then return if k == 1 || e.gates.contains (k-2) then #[] else #[.learn i "stop" (toString (k-1))]
    return go p e.back
  return #[]

/-- A thing with the stat `prize` gives so many points to the side whose nest it reaches. A nest is a thing with a side and the stat `nest`, its radius in meters. The prize of a side counts
only for other sides. Without `once` it goes back to the place where it was at the start, and its own side can send it home by a touch, as with a flag. With `guarded`, a side gains nothing
while its own prize is away. -/
def deliver (once : Bool := false) (guarded : Bool := false) : Rule Unit := .of "deliver" fun w => Id.run do
  let all := w.all
  let nests := all.filter fun (i,t) => t.side != "" && 0 < w.stat i "nest"
  let prizes := all.filter fun (_,t) => 0 < t.base "prize"
  let mut out := #[]
  for (i,t) in prizes do
    let home : Array Change := #[.free i,.place i t.start]
    let away := 1 < (t.at_ - t.start.at_).length
    let at_ := nests.find? fun (j,n) => !(t.side != "" && friends w n.side t.side) && (n.at_ - t.at_).length ≤ w.stat j "nest"
    if let some (_,n) := at_ then
      if guarded && prizes.any fun (_,u) => u.side == n.side && 1 < (u.at_ - u.start.at_).length then continue
      out := out ++ Fight.award w n.side (w.stat i "prize").toUInt64.toNat ++ (if once then #[.remove i] else home) ++ #[.event {kind := "delivered",who := some i,at_ := t.at_,what := n.side}]
    else if away && !once && t.on.isNone && t.side != "" && w.touches.any fun c =>
        (c.a == i && (w.thing? c.b).any fun u => u.side == t.side && 0 < u.legs) || (c.b == i && (w.thing? c.a).any fun u => u.side == t.side && 0 < u.legs) then
      out := out ++ home ++ #[.event {kind := "returned",who := some i,at_ := t.at_,what := t.side}]
  return out

/-- A thing with the stat `core` is a goal of its side, and the stat is its radius in meters. An enemy with the stat `leak` that reaches it takes so many points from the meter `lives` of the goal and
leaves the world, unless it has the stat `stays`. Event: `leaked`. Somebody who is on the way to a goal at most 10 seconds away is a threat of the kind `leak`. -/
def breach : Rule Unit := .of "breach" fun w => Id.run do
  let cores := w.all.filter fun (_,t) => 0 < t.base "core"
  if cores.isEmpty then return #[]
  let mut out := #[]
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.base "leak" ≤ 0 then continue
    for (j,c) in cores do
      let d := t.at_ - c.at_
      if w.hostile i j && (level (w.up c.at_) d).length ≤ w.stat j "core" && d.length ≤ w.stat j "core" + c.reach + t.reach then
        let n := w.stat i "leak"
        out := out ++ #[.fill j "lives" (-n),.event {kind := "leaked",who := some i,whom := some j,at_ := t.at_,amount := n}]
        if t.base "stays" ≤ 0 then out := out.push (.remove i)
        break
      let speed := t.velocity.length
      if w.hostile i j && 0.1 < speed && (-d).dot t.velocity > 0 && d.length < 10*speed then
        out := out.push (.threat {at_ := t.at_,velocity := t.velocity,radius := t.reach,due := d.length/speed,source := some i,kind := "leak",amount := w.stat i "leak"})
  return out

/-- One step of a ring: it waits, then it shrinks to `radius` in `move` seconds. Everybody outside gets `harm` in a second. -/
structure Ring where
  wait : Float
  move : Float
  radius : Float
  harm : Float
  deriving Repr, BEq, Inhabited

/-- The radius and the harm in a second at a time. -/
def Ring.at_ (first : Float) (rings : List Ring) (time : Float) : Float × Float := go first 0 time rings where
  go (r harm : Float) (t : Float) : List Ring → Float × Float
    | [] => (r,harm)
    | x :: rest => if t < x.wait then (r,harm) else if t < x.wait + x.move then (r + (x.radius - r)*(t - x.wait)/x.move,x.harm) else go x.radius x.harm (t - x.wait - x.move) rest

/-- A ring around `center` with the radius `first`. It hurts each thing with legs outside of it, once in each `every` seconds, by a hit of this kind. The event `ring` tells its radius. -/
def closing (center : Vec) (first : Float) (rings : List Ring) (every : Float := 1) (kind : String := "ring") : Rule Unit := .of kind fun w => Id.run do
  if (w.time/every + 1e-6).floor ≥ ((w.time + w.tick)/every + 1e-6).floor then return #[]
  let (r,harm) := Ring.at_ first rings w.time
  let mut out := #[.event {kind := "ring",at_ := center,amount := r,what := kind}]
  if harm ≤ 0 then return out
  for (i,t) in w.all do
    if 0 < t.legs && r < (level (w.up t.at_) (t.at_ - center)).length then out := out.push (.hit {target := i,amount := harm*every,kind,at_ := t.at_})
  return out

end Gamelib.World.Rules.Fight
