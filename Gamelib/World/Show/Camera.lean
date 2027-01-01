import Gamelib.Space.Viewpoint
import Gamelib.World.Show.Watch

/-! Cameras that look at the world: through the eyes, behind a body, from the side, from above, from fixed places, at all fighters together, and over the shoulder in a talk. Every camera keeps a free
line to what it shows: it goes nearer when a solid thing comes between. It reads only tables, so it follows a person, a ship and a ball in the same way.

The direction of a camera behind a body is the `aim` of the order `look`, or the nose of the body without that order. In a talk, the events in `voices` tell who speaks.

Checks over a recorded run: how long the picture loses a subject, cuts that exchange the sides of two people, a camera in a wall, and fast turns.

Limits: a subject is one point, the middle of the thing. `Viewpoint` has more questions for one picture. -/

namespace Gamelib.World.Show
open Blockout (Vec)

/-- How a camera stands to its subjects. Lengths are meters and angles are degrees.
* `eyes` stands `up` above the middle of the first subject.
* `behind` stands behind it, above it and to its right, and looks at a place before it.
* `away` looks along a fixed heading and height angle from a distance. An angle of -90 looks straight down, and 0 looks from the side.
* `spots` takes the first place that sees the subject, and keeps it as long as it does. This is a cut and no movement.
* `group` fits all subjects into the picture, at least from the distance `near`. Without a heading it looks across the line between the first two subjects and stays on its side.
* `talk` looks over the shoulder of the listener at the speaker, for any number of people. If several people speak at about the same time, it shows all of them. All shots stay on one side of the line
  between the first two subjects. -/
inductive Rig where
  | eyes (up : Float := 0.6)
  | behind (back : Float := 5) (up : Float := 2) (right : Float := 0) (ahead : Float := 4)
  | away (heading : Float := 90) (pitch : Float := -10) (back : Float := 12)
  | spots (places : List Vec)
  | group (heading : Option Float := none) (pitch : Float := -10) (near : Float := 4)
  | talk (back : Float := 1.5) (side : Float := 0.5) (up : Float := 0.55)
  deriving Repr, BEq, Inhabited

/-- `lag` is the time in seconds in which the camera makes up about two thirds of a change. `free` is the space in meters that it keeps from a wall. `tall` is the height of the picture in degrees.
`voices` are the kinds of events that tell who speaks. -/
structure Camera where
  rig : Rig
  tall : Float := 50
  aspect : Float := 16/9
  lag : Float := 0
  free : Float := 0.25
  voices : List String := ["say","said"]
  /-- People who speak within this time in seconds come together into one picture. -/
  both : Float := 1
  deriving Repr, BEq, Inhabited

/-- The picture of one tick: the view, and if it began with a cut. -/
structure Shot where
  view : Option Viewpoint := none
  /-- The camera before the walls moved it. -/
  wish : Option Viewpoint := none
  spot : Option Nat := none
  speaker : Option Id := none
  /-- To whom the speaker talks, and whether the picture shows several speakers. -/
  listener : Option Id := none
  wide : Bool := false
  /-- When each subject spoke last. -/
  voices : List (Id × Float) := []
  /-- This picture is a cut and no movement. -/
  cut : Bool := true
  deriving Repr, Inhabited

/-- A direction in which a player or a computer player looks: the order `look`, or the nose. -/
def looks (w : World) (i : Id) (t : Thing) : Vec := match w.order? i "look" with | some o => o.aim.unitOr t.frame.ex | none => t.frame.ex

/-- The thing is in the picture, and nothing solid hides its middle. -/
def shows (w : World) (v : Viewpoint) (i : Id) (edge : Float := 1) : Bool := match w.thing? i with
  | some t => v.holds t.at_ edge && clear w v.at_ t.at_ fun j => j == i || root w.things j == i || root w.things i == j
  | none => false

private def fit (c : Camera) (up f : Vec) (l : Array Vec) (near : Float) : Vec × Float :=
  let v : Viewpoint := {at_ := {},aim := f,tall := c.tall,aspect := c.aspect,up}
  let (r,u,f) := v.axes
  let range (e : Vec) : Float × Float := l.foldl (fun (a,b) p => (min a (p.dot e),max b (p.dot e))) (1e9,-1e9)
  let mid (e : Vec) : Float := let (a,b) := range e; (a + b)/2
  let at_ := r.scale (mid r) + u.scale (mid u) + f.scale (mid f)
  let t := (Angle.radians c.tall/2).tan*0.8
  (at_,l.foldl (fun m p => let d := p - at_; max m (max ((d.dot r).abs/(t*c.aspect)) ((d.dot u).abs/t) - d.dot f)) near)

/-- The camera before walls, with the place that it must see and the new memory. -/
private def wish (w : World) (c : Camera) (s : Shot) (l : Array (Id × Thing)) : Option (Viewpoint × Vec × Shot) := do
  let (i,t) ← l[0]?
  let p := t.at_
  let high := w.up p
  let lens (at_ aim : Vec) : Viewpoint := {at_,aim,tall := c.tall,aspect := c.aspect,up := w.up at_}
  match c.rig with
  | .eyes up => let e := p + high.scale up; some (lens e (e + looks w i t),p,s)
  | .behind back up right ahead =>
    let f := looks w i t
    let g := ((level high f).unitOr t.frame.ex).cross high
    some (lens (p - f.scale back + g.scale right + high.scale up) (p + f.scale ahead + g.scale right),p,s)
  | .away h a back => let a := Angle.radians a; some (lens (p - (lean high ((Vec.heading h).scale a.cos + ⟨0,0,a.sin⟩)).scale back) p,p,s)
  | .spots places =>
    let good (k : Nat) : Bool := (places[k]?).any fun q => shows w (lens q p) i
    let k := match s.spot with
      | some k => if good k then k else ((List.range places.length).find? good).getD k
      | none => ((List.range places.length).find? good).getD 0
    let q ← places[k]?
    some (lens q p,q,{s with spot := some k,cut := s.spot != some k})
  | .group h a near =>
    let f := match h,l[1]? with
      | some h,_ => Vec.heading h
      | none,some (_,u) =>
        let f := high.cross ((level high (u.at_ - p)).unitOr t.frame.ex)
        -- Stay on the same side of the line.
        match s.wish with | some v => if (v.aim - v.at_).dot f < 0 then -f else f | none => f
      | none,none => t.frame.ey
    let f := f.scale (Angle.radians a).cos + high.scale (Angle.radians a).sin
    let (q,far) := fit c high f (l.map fun (_,t) => t.at_) near
    some (lens (q - f.scale far) q,q,s)
  | .talk back side up =>
    guard (2 ≤ l.size)
    -- Who spoke last, and to whom.
    let heard := w.events.toList.filterMap fun e => if c.voices.contains e.kind then e.who.bind fun k => if l.any (·.1 == k) then some (k,e.whom) else none else none
    let voices := (heard.map fun (k,_) => (k,w.time)).eraseDups ++ s.voices.filter fun (k,_) => l.any (·.1 == k) && !heard.any (·.1 == k)
    let s := {s with voices}
    let speaker := ((heard.head?.map (·.1)).orElse fun _ => s.speaker.filter fun k => l.any (·.1 == k)).getD i
    let other := match heard.find? (·.1 == speaker) with
      | some (_,some k) => if k != speaker && l.any (·.1 == k) then some k else none
      | _ => none
    let before := if speaker == s.speaker.getD speaker then s.listener else s.speaker
    let listener := ((other.orElse fun _ => before.filter fun k => k != speaker && l.any (·.1 == k)).orElse fun _ => (l.find? (·.1 != speaker)).map (·.1)).getD i
    let at_ (k : Id) : Vec := ((l.find? (·.1 == k)).map (·.2.at_)).getD p
    let (a,b) := (at_ speaker,at_ listener)
    -- The camera looks across the line of the first two from one side, and never leaves this side of the group.
    let side_ := high.cross ((level high (at_ ((l[1]?).map (·.1) |>.getD i) - p)).unitOr t.frame.ex)
    let busy := (voices.filter fun (_,t) => w.time - t < c.both).map (·.1)
    if 2 ≤ busy.length then
      let all := (l.filter fun (k,_) => busy.contains k).flatMap fun (_,u) => #[u.at_,u.at_ + high.scale up]
      let (q,far) := fit c high (-side_) all 2
      some (lens (q + side_.scale far) q,q,{s with speaker := some speaker,listener := some listener,wide := true,cut := !s.wide})
    else
      let d := (level high (a - b)).unitOr t.frame.ex
      let across := high.cross d
      let lean_ := across.dot side_
      let across := if lean_ < -1e-6 || (lean_.abs ≤ 1e-6 && listener < speaker) then -across else across
      -- Step aside until the shoulder does not hide the speaker.
      let eye (k : Float) : Vec := b + across.scale (side*k) + high.scale up
      let k := ([1,1.3,1.6,2,2.5,3].find? fun k => clear w (eye k - d.scale back) a fun j => root w.things j == root w.things speaker).getD 1
      let cut := s.wide || s.speaker != some speaker || s.listener != some listener
      some (lens (eye k - d.scale back) (a + high.scale (up*0.8)),eye k,{s with speaker := some speaker,listener := some listener,wide := false,cut})

/-- A camera for the things that `subjects` gives, the most important one first. -/
def camera (c : Camera) (subjects : World → List Id) : View Shot Shot := ⟨fun _ => {},fun w s =>
  let l := (subjects w).toArray.filterMap fun i => (w.thing? i).map (i,·)
  match wish w c {s with cut := false} l with
  | none => ({s with cut := false},{s with cut := false})
  | some (v,must,n) =>
    -- No orders exist before the first tick.
    let cut := n.cut || s.view.isNone || w.steps ≤ 1
    let v := match s.wish with
      | some o => if cut || c.lag ≤ 0 then v else
        let k := 1 - (-w.tick/c.lag).exp
        {v with at_ := o.at_ + (v.at_ - o.at_).scale k,aim := o.aim + (v.aim - o.aim).scale k}
      | none => v
    let d := v.at_ - must
    let far := d.length
    let mine (j : Id) : Bool := l.any fun (i,_) => j == i || root w.things j == i || root w.things i == j
    let at_ := if far < 1e-6 || c.rig matches .spots _ then v.at_ else match w.ray must (d.scale (1/far)) (far + c.free) mine with
      | some h => must + d.scale (max 0 (h.way - c.free)/far)
      | none => v.at_
    let s := {n with view := some {v with at_},wish := some v,cut}
    (s,s)⟩

/-- The subjects for most games: the bodies of a player first, then their enemies within `foes` meters, the nearest first. -/
def playerAnd (player : Nat) (foes : Float := 0) (w : World) : List Id :=
  let n := toString player
  let own := (w.things.zipIdx.filterMap fun (t,i) => if !t.gone && t.fact? "player" == some n then some i else none).toList
  match own[0]? with
  | none => []
  | some i => if foes ≤ 0 then own else own ++ ((w.near (((w.thing? i).map (·.at_)).getD {}) foes fun j _ => w.hostile i j).toList.map (·.1))

/-! ## Checks -/

/-- A fault of the pictures of a run. -/
inductive Picture where
  /-- The picture has not shown this thing since a time, for so many seconds. -/
  | lost (who : Id) (since seconds : Float)
  /-- A cut exchanges the sides of two subjects that both pictures show. In a talk of many people only the two who talk to each other count. -/
  | swapped (time : Float)
  /-- The camera is inside of something solid. -/
  | wall (time : Float)
  /-- The camera turns faster than the limit, in degrees per second. -/
  | fast (time rate : Float)
  deriving Repr, BEq, Inhabited

/-- What is wrong with the pictures of a run. `who` gives the things that the picture must show. A loss of up to `most` seconds is allowed. `spin` is the greatest turn in degrees per second, without
cuts. Each kind of fault is told once for each time that it begins. -/
def pictures (reel : Array World) (shown : Array Shot) (who : World → List Id) (most : Float := 0.5) (spin : Float := 400) (edge : Float := 1) : List Picture := Id.run do
  let mut out := #[]
  let mut since : List (Id × Float) := []
  let mut old : Option Viewpoint := none
  let mut before : Shot := {}
  let mut bad := (false,false)
  for w in reel, s in shown do
    let some v := s.view | continue
    let l := who w
    let hidden := l.filter fun i => !shows w v i edge
    for (i,t) in since do
      if !hidden.contains i && most < w.time - t then out := out.push (.lost i t (w.time - t))
    since := hidden.map fun i => (i,(since.lookup i).getD w.time)
    let wall := !(w.near v.at_ 0 fun i t => t.solid && !l.contains i).isEmpty
    if wall && !bad.1 then out := out.push (.wall w.time)
    let rate := match old with
      | some o => if s.cut then 0 else Angle.degrees (max (-1) (min 1 ((o.aim - o.at_).unit.dot (v.aim - v.at_).unit))).acos/w.tick
      | none => 0
    if spin < rate && !bad.2 then out := out.push (.fast w.time rate)
    if let some o := old then
      if s.cut then
        -- In a talk only the two who talk count, if both pictures belong to them.
        let two (s : Shot) : List Id := [s.speaker,s.listener].filterMap id
        let l := if (two s).isEmpty then l else if (two before).all (two s).contains then two s else []
        let pairs := l.flatMap fun i => l.filterMap fun j => if l.idxOf i < l.idxOf j then (w.thing? i).bind fun a => (w.thing? j).bind fun b =>
          if o.holds a.at_ && o.holds b.at_ && v.holds a.at_ && v.holds b.at_ then some (a.at_,b.at_) else none else none
        if pairs.any fun (a,b) => o.crosses v a b then out := out.push (.swapped w.time)
    bad := (wall,spin < rate)
    old := some v
    before := s
  if let some w := reel.back? then
    for (i,t) in since do
      if most < w.time - t then out := out.push (.lost i t (w.time - t))
  return out.toList

end Gamelib.World.Show
