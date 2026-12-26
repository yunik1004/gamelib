import Gamelib.Core.Spawn
import Gamelib.Presentation.Puppet.Skeleton

/-! Clips of a figure with bones. Check loops, feet on the ground, targets out of reach, mixes of two clips, and hits against the rules of the game.

The rules of the game stay the source of the truth. These checks compare the picture with them. Times are seconds and lengths are pixels. -/

namespace Gamelib.Puppet

/-- A time in ticks during which a point of a bone rests on the ground. The point is given in the drawing at rest. -/
structure Stance where
  bone : String
  point : Pt
  from_ : Nat
  to_ : Nat
  deriving Repr, BEq, Inhabited

/-- A clip of a figure. `swaps` changes the part of a slot and `orders` changes the draw order, both from the given ticks on. The figure moves over the ground with `speed`, and
the clip itself keeps its root in place. -/
structure Motion where
  clip : Clip Joint
  swaps : List (String × List (Nat × Option String)) := []
  orders : List (Nat × List String) := []
  stances : List Stance := []
  speed : Float := 0
  deriving Repr, Inhabited

/-- How a mix moves an angle. `short` takes the shorter way round. `straight` blends the two numbers, so a limb can turn the long way round. -/
inductive Way where | short | straight deriving Repr, BEq, DecidableEq, Inhabited

namespace Motion

/-- The last entry at or before a tick. -/
private def last? {α : Type} (l : List (Nat × α)) (t : Float) : Option α := ((l.filter fun e => e.1.toFloat ≤ t+1e-6).getLast?).map (·.2)

/-- What the clip says after `t` ticks. -/
def frame (m : Motion) (t : Float) : Frame :=
  let u := m.clip.local_ t
  { joints := m.clip.tracks.map fun (n,k) => (n,k.at_ u)
    shows := m.swaps.filterMap fun (l,k) => (last? k u).map fun p => (l,p)
    order := last? m.orders u }

/-- Blend from one frame to another one. `share` is the part of the second frame. A joint without a curve counts as at rest. Parts and the draw order change at once with the start of the mix. -/
def mix (a b : Frame) (share : Float) (way : Way := .short) : Frame :=
  let names := (a.joints ++ b.joints).foldl (init := (#[] : Array Joint)) fun l (n,_) => if l.contains n then l else l.push n
  let get (f : Frame) n := ((f.joints.find? (·.1 == n)).map (·.2)).getD 0
  { b with joints := names.toList.map fun n =>
      let (x,y) := (get a n,get b n)
      (n,x + share*(if n.part == .turn && way == .short then shortTurn (y-x) else y-x)) }

/-- The length in seconds. -/
def seconds (m : Motion) : Float := m.clip.length.toFloat/m.clip.rate.toFloat
/-- The frame after a time in seconds. -/
def at_ (m : Motion) (t : Float) : Frame := m.frame (t*m.clip.rate.toFloat)

/-- Limits of the designer. `jump` holds for a seam of a loop, in degrees or pixels, and `kink` for the change of speed there, per second. A foot on the ground slides at most
`slip` and leaves its height by at most `lift`. A target lies at most `miss` beyond the reach. -/
structure Limits where
  jump : Float := 0.5
  kink : Float := 40
  slip : Float := 4
  lift : Float := 3
  miss : Float := 1
  deriving Repr, BEq, Inhabited

inductive Fault where
  | clip (fault : Clip.Fault Joint)
  /-- The clip moves a bone that the figure or the skin lacks. -/
  | bone (name : String)
  /-- The clip shows a part that the skin lacks. -/
  | part (slot name : String)
  /-- The angle leaves the limits of the bone. -/
  | bent (bone : String) (tick angle : Float)
  /-- The target is too far or too near by this number of pixels. -/
  | short (reach : String) (tick miss : Float)
  /-- The foot slides over the ground during its stance. -/
  | slides (bone : String) (tick way : Float)
  | lifts (bone : String) (tick way : Float)
  /-- The stance ends before it starts or lies outside of the clip. -/
  | stance (bone : String)
  deriving Repr, BEq

private def halves (n : Nat) : List Float := (List.range (2*n+1)).map fun i => i.toFloat/2
private def worst {α : Type} (l : List (α × Float)) (limit : Float) : Option (α × Float) :=
  (l.foldl (fun (m : Option (α × Float)) x => if m.all fun y => y.2.abs < x.2.abs then some x else m) none).filter fun x => !(x.2.abs ≤ limit)

/-- Check one clip in one skin at every half tick. -/
def faults (m : Motion) (s : Skeleton) (skin : String) (d : Limits := {}) : List Fault :=
  let c := m.clip
  let bad := c.faults (fun _ => d.jump) (fun _ => d.kink) (·.part == .turn)
  if bad.any fun | .jump .. | .kink .. => false | _ => true then bad.map .clip else
  let here (n : String) := (s.bone? n).any fun b => b.only.isEmpty || b.only.contains skin
  let lost := (((c.tracks.map (·.1.bone)) ++ m.stances.map (·.bone)).eraseDups.filter fun n => !here n).map .bone
  let gone := (m.swaps.flatMap fun (l,k) => k.filterMap fun (_,p) => p.bind fun p => if (s.part? skin l p).isNone then some (Fault.part l p) else none).eraseDups
  let ticks := halves c.length
  let solved := ticks.map fun t => (t,s.solve (m.frame t).joints)
  let bends := s.bones.filterMap fun b =>
    (solved.find? fun (_,_,v,_) => let a := shortTurn (v.getD ⟨b.name,.turn⟩ 0); !(b.low-1e-6 ≤ a && a ≤ b.high+1e-6)).map fun (t,_,v,_) => Fault.bent b.name t (shortTurn (v.getD ⟨b.name,.turn⟩ 0))
  let reaches := s.reaches.filterMap fun r =>
    (worst (solved.map fun (t,_,_,l) => (t,((l.find? (·.1 == r.name)).map (·.2)).getD 0)) d.miss).map fun (t,x) => Fault.short r.name t x
  let feet := m.stances.flatMap fun f =>
    if f.to_ ≤ f.from_ || c.length < f.to_ then [Fault.stance f.bone] else
    let place := solved.filterMap fun (t,moves,_,_) => if f.from_.toFloat ≤ t && t ≤ f.to_.toFloat then
        let p := (moves.getD f.bone {}).at_ f.point
        some (t,p.x+m.speed*t/c.rate.toFloat,p.y) else none
    match place with
    | [] => []
    | (_,x,y) :: _ =>
      ((worst (place.map fun (t,u,_) => (t,u-x)) d.slip).map fun (t,w) => Fault.slides f.bone t w).toList ++
      ((worst (place.map fun (t,_,v) => (t,v-y)) d.lift).map fun (t,w) => Fault.lifts f.bone t w).toList
  bad.map .clip ++ lost ++ gone ++ bends ++ reaches ++ feet

/-! ## Mixes -/

inductive MixFault where
  /-- The tip of the bone moves faster in the mix than allowed. The number counts pixels per second. -/
  | snap (bone : String) (after speed : Float)
  /-- The angle of the bone sweeps more than half a circle. -/
  | long (bone : String) (sweep : Float)
  | bent (bone : String) (after angle : Float)
  | short (reach : String) (after miss : Float)
  deriving Repr, BEq

/-- The frames of a mix with their times after the change. The first clip has run for `age` seconds and goes on during the mix. -/
def fade (a b : Motion) (age time : Float) (way : Way := .short) (rate : Nat := 60) : List (Float × Frame) :=
  (List.range ((time*rate.toFloat).ceil.toUInt64.toNat+1)).map fun i =>
    let t := i.toFloat/rate.toFloat
    (t,mix (a.at_ (age+t)) (b.at_ t) (if time ≤ 0 then 1 else min 1 (t/time)) way)

/-- The greatest speed of the tip of each bone in one clip, in pixels per second. -/
def peaks (s : Skeleton) (m : Motion) (rate : Nat := 60) : List (String × Float) :=
  let l := (List.range ((m.seconds*rate.toFloat).ceil.toUInt64.toNat+1)).map fun i => (s.solve (m.at_ (i.toFloat/rate.toFloat)).joints).1
  s.bones.map fun b => (b.name,(l.zip (l.drop 1)).foldl (fun x (u,v) => max x (((v.getD b.name {}).at_ b.tip-(u.getD b.name {}).at_ b.tip).norm*rate.toFloat)) 0)

/-- Check a mix from `a` to `b` that starts at the age of `a`. A tip may move with `quick` pixels per second, or with `more` times its greatest speed in the two clips. -/
def mixFaults (s : Skeleton) (a b : Motion) (age time : Float) (way : Way := .short) (quick : Float := 1500) (more : Float := 1.5) (miss : Float := 1) : List MixFault :=
  let (pa,pb) := (peaks s a,peaks s b)
  let frames := ((-1.0)/60,a.at_ (age-1/60)) :: fade a b age time way
  let solved := frames.map fun (t,f) => (t,s.solve f.joints)
  s.bones.flatMap (fun n =>
    let tip (m : Moves) := (m.getD n.name {}).at_ n.tip
    let limit := max quick (more*max (((pa.find? (·.1 == n.name)).map (·.2)).getD 0) (((pb.find? (·.1 == n.name)).map (·.2)).getD 0))
    let fast := (solved.zip (solved.drop 1)).foldl (fun (m : Float × Float) ((_,x,_),(t,y,_)) => let v := (tip y-tip x).norm*60; if m.2 < v then (t,v) else m) (0,0)
    let angles := (solved.drop 1).map fun (t,_,v,_) => (t,v.getD ⟨n.name,.turn⟩ 0)
    let sweep : Float := angles.foldl (fun x (_,y) => max x y) (-1e9) - angles.foldl (fun x (_,y) => min x y) 1e9
    (if limit < fast.2 then [.snap n.name fast.1 fast.2] else []) ++ (if 180 < sweep then [.long n.name sweep] else []) ++
    ((angles.find? fun (_,y) => let y := shortTurn y; !(n.low-1e-6 ≤ y && y ≤ n.high+1e-6)).map fun (t,y) => .bent n.name t (shortTurn y)).toList) ++
  s.reaches.filterMap fun r => (worst ((solved.drop 1).map fun (t,_,_,l) => (t,((l.find? (·.1 == r.name)).map (·.2)).getD 0)) miss).map fun (t,x) => .short r.name t x

/-- A change from one clip to another one that the game allows. It can start when the first clip has run for `soonest` seconds. A clip without a loop then waits in its last frame. -/
structure Route where
  from_ : Motion
  to_ : Motion
  fade : Float
  soonest : Float := 0
  deriving Repr, Inhabited

/-- Ages of the first clip at which a check starts the change, from the soonest one to the end of the clip. -/
def Route.ages (r : Route) (phases : Nat) : List Float :=
  if r.from_.seconds ≤ r.soonest then [r.soonest] else
  (List.range phases).map fun i => r.soonest + (r.from_.seconds-r.soonest)*i.toFloat/(max 1 (phases.toFloat-1))

/-- Check each route from several ages of the first clip. Report the first fault of each route and age. -/
def allMixes (s : Skeleton) (routes : List Route) (phases : Nat := 5) (way : Way := .short) (quick : Float := 1500) : List (String × String × Float × MixFault) :=
  (routes.map fun r => spawn fun _ => (r.ages phases).flatMap fun age =>
    ((mixFaults s r.from_ r.to_ age r.fade way quick).take 1).map fun f => (r.from_.clip.name,r.to_.clip.name,age,f)).flatMap (·.get)

/-- Frames for a picture audit: each clip at every `every`-th tick, and each change in its middle from three ages. -/
def stills (motions : List Motion) (routes : List Route) (every : Nat := 2) (way : Way := .short) : List (String × Frame) :=
  (motions.flatMap fun m => (List.range (m.clip.length/every+1)).map fun i => (s!"{m.clip.name} at tick {i*every}",m.frame (i*every).toFloat)) ++
  routes.flatMap fun r => (r.ages 3).map fun age =>
    (s!"{r.from_.clip.name} into {r.to_.clip.name} after {(age*100).round/100} seconds",mix (r.from_.at_ (age+r.fade/2)) (r.to_.at_ (r.fade/2)) 0.5 way)

end Motion

/-- Carry the whole figure to the right, for example by its way over the ground. All bones without a parent move. -/
def Skeleton.carry (s : Skeleton) (f : Frame) (way : Float) : Frame :=
  let tops : List Joint := (s.bones.filter (·.parent.isNone)).map fun b => ⟨b.name,.x⟩
  {f with joints := (tops.map fun j => (j,((f.joints.find? (·.1 == j)).map (·.2)).getD 0 + way)) ++ f.joints.filter fun e => !tops.contains e.1}

/-- Move the hanging parts through a row of frames with their times. The joint of a bone pulls the parts that name it. The answer adds the angles of the links. -/
def Skeleton.sway (s : Skeleton) (frames : List (Float × Frame)) (solver : Hang.Solver := .split (1/240)) : List (Float × Frame) := Id.run do
  let read (f : Frame) : String → Float :=
    let (moves,_,_) := s.solve f.joints
    let values := s.bones.flatMap fun b => let m := moves.getD b.name {}; [(b.name,(m.at_ b.joint).x),(b.name ++ " turn",m.angle)]
    let table : Std.HashMap String Float := .ofList values
    fun n => table.getD n 0
  let some (t0,f0) := frames.head? | return []
  let mut states := s.hangs.map fun h => (h,h.still (read f0))
  let mut last := t0
  let mut out := #[]
  for (t,f) in frames do
    let value := read f
    states := states.map fun (h,x) => (h,h.step solver x value (t-last))
    last := t
    let extra := states.flatMap fun (h,x) => (h.out x value).map fun (n,a) => ((⟨n,.turn⟩ : Joint),a)
    out := out.push (t,{f with joints := f.joints.filter (fun j => !extra.any (·.1 == j.1)) ++ extra})
  return out.toList

/-- Audit frames in one skin. Each group of frames with the same parts is compared with the figure at rest that shows these parts. -/
def Skeleton.audit (s : Skeleton) (skin : String) (frames : List (String × Frame)) (d : Demands) : List (String × Flaw) :=
  let key (f : Frame) := s.slots.map fun l => (l.name,showing f l)
  let groups := (frames.map fun (_,f) => key f).eraseDups
  groups.flatMap fun g =>
    Picture.audit (s.pose skin {shows := g}) ((frames.filter fun (_,f) => key f == g).map fun (n,f) => (n,s.pose skin f)) d

/-- The greatest change of the silhouette against the first skin, as a share of its area. -/
def Skeleton.outline (s : Skeleton) (base skin : String) (frames : List Frame) (step : Float) : Float :=
  frames.foldl (fun m f => max m (((s.pose base f).cover step).change ((s.pose skin f).cover step))) 0

/-! ## Hits -/

/-- One attack of the game rules and the clip that shows it. The rules hit from `start` to `stop` seconds after the start of the attack and reach `reach` pixels from
the joint of the first bone. `box` is the slot of the hit box, `event` the event of the hit and `by_` the slots of the weapon. -/
structure Attack where
  motion : Motion
  start : Float
  stop : Float
  reach : Float
  box : String
  event : String
  by_ : List String
  deriving Repr, Inhabited

inductive Attack.Fault where
  /-- The clip never shows the hit box. -/
  | noBox
  /-- The event is missing or happens more than once. -/
  | event (count : Nat)
  /-- The event or an end of the hit box differs from the rules by this time. A positive number is late. -/
  | clock (what : String) (seconds : Float)
  /-- The hit box ends this far beyond the reach in the rules. A negative number means that it is too short. -/
  | reach (pixels : Float)
  /-- The hit box covers this place, but the weapon never comes near it. -/
  | empty (place : Pt)
  /-- The weapon reaches this far beyond the hit box, so a visible hit does not count. -/
  | past (pixels : Float)
  deriving Repr, BEq

/-- Compare a clip with the rules. `late` is the allowed difference in seconds and `near` the one in pixels. The figure looks to the right. -/
def Attack.faults (a : Attack) (s : Skeleton) (skin : String) (late : Float := 0.034) (near : Float := 12) (step : Float := 6) : List Attack.Fault :=
  let c := a.motion.clip
  let rate := c.rate.toFloat
  let on := (List.range (c.length+1)).filter fun t => ((s.pose skin (a.motion.frame t.toFloat)).find? a.box).isSome
  match on.head?,on.getLast? with
  | some first,some last =>
    let clock (what : String) (x y : Float) := if (x-y).abs ≤ late then [] else [Fault.clock what (x-y)]
    let hits := c.events.filter (·.event == a.event)
    let pictures := (List.range (2*(last-first)+1)).map fun i => s.pose skin (a.motion.frame (first.toFloat+i.toFloat/2))
    let cells (names : List String) : List Pt := (pictures.flatMap fun p =>
      let c := Picture.cover (p.filterMap fun q => if names.contains q.name then some {q with drawn := true, clip := []} else none) step
      (List.range c.cells.size).filterMap fun k => if c.cells[k]! != 0 then some (c.spot k) else none)
    let (box,weapon) := (cells [a.box],cells a.by_)
    let right (names : List String) := pictures.foldl (fun x p => p.foldl (fun x q => if names.contains q.name then q.shape.points.foldl (fun x v => max x v.x) x else x) x) (-1e9)
    let root := ((s.bones.head?).map (·.joint.x)).getD 0
    let far := right [a.box] - root - a.reach
    let past := right a.by_ - right [a.box]
    (if hits.length == 1 then hits.flatMap fun e => clock "event" (e.atTime.toFloat/rate) a.start else [.event hits.length]) ++
    clock "box starts" (first.toFloat/rate) a.start ++ clock "box ends" ((last+1).toFloat/rate) a.stop ++
    (if far.abs ≤ near then [] else [.reach far]) ++
    ((box.find? fun p => weapon.all fun q => near < (p-q).norm).map .empty).toList ++ if past ≤ near then [] else [.past past]
  | _,_ => [.noBox]

end Gamelib.Puppet
