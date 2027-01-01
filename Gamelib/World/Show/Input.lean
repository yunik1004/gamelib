import Gamelib.Interaction.CommandInput
import Gamelib.Interaction.Grasp
import Gamelib.Space.Viewpoint
import Gamelib.World.Show.Watch

/-! What a player does with a device becomes orders for the body that the player controls. One record holds each input, and a `Scheme` is a table from controls to orders. The rule `input` only writes
orders.

**Who.** A thing with the fact `player` and the number of the player as its value gets the orders. It can be a person, a ship or a thing without a body that stands for a commander. If several things
have the same player, they all get the orders of the first one.

**Contexts.** A binding can count only in a context, for example `swims` or `rides`. A `Context` reads the world, so no other rule needs to know about it. Inside a context its bindings hide the
general ones of the same control. A binding with more held keys hides one with fewer, and a command with directions hides the plain button.

**Early presses.** With `early`, the order comes again for that long until an event of the body names the verb, so a press just before the landing still counts.

**Looking.** The rule keeps the direction in which the player looks. It writes the order `look` in each tick: `aim` is the direction and `what` is the name of the scheme in use. Cameras and prompts
read it.

**Hands.** While a `hold`, a `charge` or a delayed `held` runs, the order `holding` tells the verb in `what` and the part of the time in `amount`, for a ring on the screen. As long as the device does
not see a hand of a `track` binding, the order `unseen` names it.

**Choosing things.** The verb `pick` chooses things of the own side with the pointer. The rule writes one order `pick` in each tick for each chosen thing, and bindings with `group` go to all of them.

Limits: on a planet a tracked head (`face`) counts its angles from the level direction of the ground, so turn the tracked room with the body near a pole. One tick is the finest time. Use a short tick
if milliseconds count. A hand is a place relative to the body in meters, to the right, ahead and up. The rule knows nothing about fingers except the names that you give. -/

namespace Gamelib.World.Show
open Blockout (Vec)

/-- One thing that a device reports. `value` depends on the control: a stick gives its way to the right and ahead, each up to one. A trigger gives its way in `x`. A pointer gives its place in the
picture from -1 to 1. A mouse gives its movement. A tracked hand or head gives its place in meters to the right, ahead and up. A `down` with a value does not press a control that is down already. -/
structure Input where
  time : Float
  player : Nat := 0
  device : String := ""
  control : String
  down : Bool := true
  value : Vec := {}
  deriving Repr, BEq, Inhabited

/-- When a binding acts. Times are seconds.
* `held` acts in each tick while the control is down, from `after` on. The amount is the way of a trigger, or one.
* `hold` acts once after this time. `tap` acts at a release before this time. `times` acts at the last of `count` presses.
* `charge` acts at the release. Its amount is the part of `full`.
* `again` repeats like the key of a keyboard. `toggle` switches at each press and acts in each tick while it is on.
* `stick` acts in each tick outside of the dead zone. `cross` makes a stick from four keys: ahead, back, left and right. Opposite keys cancel each other.
* `command` acts at a press after strokes of the control `stick`. The names are `up`, `down`, `forward`, `back`, two of them such as `down forward`, and `rest`. Each has a least time.
* `drag` acts at the release if the pointer moved by `least`. The thing under the start gives `what`, and the thing under the end is the target. The aim goes from the start to the end.
* `reach` acts in each tick after a press until the body is `near` to the place under the pointer.
* `swing` acts once when a hand moves faster than `speed` meters per second in about the direction `way`. A zero `way` takes each direction. `zone` acts once when a hand or the head enters a ball.
* `fling` acts at the release of the control, which holds a thing in the tracked `hand`. The aim is the way of the hand in the last 0.05 seconds, and the amount is the part of the speed `full`. Use
  it with a verb such as `throw`.
* `track` acts in each tick as long as the place of a hand is known.
* `turn` turns the look with a stick by degrees per second, `mouse` by degrees for each unit, and `face` takes the direction itself, in the axes of the level ground. -/
inductive Trigger where
  | press | release
  | held (after : Float := 0)
  | hold (seconds : Float)
  | tap (most : Float := 0.25)
  | times (count : Nat := 2) (gap : Float := 0.3)
  | charge (full : Float)
  | again (first : Float := 0.4) (every : Float := 0.1)
  | toggle
  | stick (dead : Float := 0.15)
  | cross (ahead back left right : String)
  | command (stick : String) (path : List (String × Float)) (within : Float := 0.5)
  | drag (least : Float := 0.02)
  | reach (near : Float := 0.5)
  | swing (speed : Float) (way : Vec := {})
  | zone (at_ : Vec) (radius : Float)
  | fling (hand : String) (full : Float := 6)
  | track
  | turn (rate : Float) | mouse (gain : Float) | face
  deriving Repr, BEq, Inhabited

/-- Where the aim and the target of an order come from.
* `world` and `body` are fixed directions. `stick` is the stick seen from above, turned by the look. `picture` takes the stick up and down as the height, for a view from the side.
* `hand` is the way from the middle of the body to the tracked hand.
* `look` is the direction of the look. `pointer` is the way from the body to the place under the pointer, with the thing there as the target.
* `near` is the nearest thing within `far` meters and `half` degrees around the look. With `foes` it takes only enemies, and `want` is a state that the thing must have, such as `.stat "seats"`.
  Without a thing it takes the look. -/
inductive Aim where
  | world (way : Vec := {}) | body (way : Vec)
  | stick | picture | look | pointer | hand
  | near (far : Float) (half : Float := 180) (foes : Bool := false) (want : Option State := none)
  deriving Repr, BEq, Inhabited

/-- One row of a scheme. `with_` are controls that must be down and `without` controls that must be up. `finger` is for the check of the hands. -/
structure Binding where
  control : String
  verb : String
  on : Trigger := .press
  aim : Aim := .world
  what : String := ""
  amount : Float := 1
  with_ : List String := []
  without : List String := []
  context : String := ""
  early : Float := 0
  group : Bool := false
  finger : String := ""
  deriving Repr, BEq, Inhabited

/-- A state of the world that changes the meaning of the controls. In a `solo` context no other binding acts. -/
structure Context where
  name : String
  holds : World → Id → Thing → Bool
  solo : Bool := false

/-- All controls of one way to play. An input of one of the `devices` chooses the scheme. `fixed` is the heading and the height angle of a look that the player does not turn, in degrees. `eye` is the
camera for the pointer. It gets the body and the direction of the look. `firm` and `loose` are the values at which a stick or a trigger counts as pressed and as released. -/
structure Scheme where
  name : String
  devices : List String
  bindings : List Binding
  fixed : Option (Float × Float) := none
  eye : World → Id → Vec → Viewpoint := fun w i dir => let p := ((w.thing? i).map (·.at_)).getD {}; {at_ := p,aim := p + dir}
  firm : Float := 0.6
  loose : Float := 0.4

/-- What the rule remembers about one player. -/
structure Player where
  player : Nat
  scheme : Nat := 0
  /-- The controls that are down, and since when. -/
  down : List (String × Float) := []
  value : List (String × Vec) := []
  /-- The last press of each control and how many quick presses it ends. -/
  count : List (String × Float × Nat) := []
  heading : Float := 0
  pitch : Float := 0
  /-- The direction up at the body in the last tick. -/
  up : Vec := Vec.up
  /-- The newest direction of each stick of a command first. -/
  past : List (String × List String) := []
  /-- The bindings that are switched on, and the ones that have acted for this press. -/
  on : List Nat := []
  spent : List Nat := []
  /-- Early presses: the binding, the order and the end. -/
  early : List (Nat × Order × Float) := []
  /-- Places to go to, with the binding. -/
  goal : List (Nat × Vec) := []
  /-- The last places of the hands that throw, the newest first. -/
  trail : List (String × List Vec) := []
  start : Vec := {}
  /-- The side of the picture to which the body looks: 1 is right. It stays while the body looks into the picture or out of it. -/
  side : Float := 1
  chosen : List Id := []
  deriving Repr, Inhabited

/-- The list with a new value for one key. -/
def put [BEq K] (l : List (K × V)) (k : K) (v : V) : List (K × V) := (k,v) :: l.filter (·.1 != k)

/-- The bodies of a player. -/
def bodies (w : World) (player : Nat) : Array Id :=
  let n := toString player
  w.things.zipIdx.filterMap fun (t,i) => if !t.gone && t.fact? "player" == some n then some i else none

/-- The direction for a heading and a height angle in degrees, on the ground with the direction `up`. -/
def gaze (heading pitch : Float) (up : Vec := Vec.up) : Vec := let p := Angle.radians pitch; lean up ((Vec.heading heading).scale p.cos + ⟨0,0,p.sin⟩)

/-- The direction in the world of a point of the picture. -/
def Viewpoint.toward (v : Viewpoint) (p : Vec) : Vec :=
  let (r,u,f) := v.axes
  let t := (Angle.radians v.tall/2).tan
  (f + r.scale (p.x*t*v.aspect) + u.scale (p.y*t)).unit

/-- The place and the thing under a pointer. Without a thing it is the place at the height of `floor`, or a place far away. -/
def under (w : World) (v : Viewpoint) (p : Vec) (floor : Float) (skip : Id → Bool) : Vec × Option Id :=
  let d := Viewpoint.toward v p
  match w.ray v.at_ d 2000 skip true with
  | some s => (s.at_,some s.id)
  | none => let k := (floor - v.at_.z)/d.z; (v.at_ + d.scale (if k.isFinite && 0 < k then k else 2000),none)

private def near_ (w : World) (i : Id) (t : Thing) (look : Vec) (far half : Float) (foes : Bool) (want : Option State) : Option (Id × Vec) :=
  ((w.near t.at_ (far + t.reach) fun j u => j != i && (match want with | some s => s.holds w j u | none => root w.things i != j && 0 < w.stat j "take" 1) && (!foes || w.hostile i j) &&
      (180 ≤ half || (u.at_ - t.at_).within look half))[0]?).bind fun (j,_) => (w.thing? j).map fun u => (j,u.at_ - t.at_)

/-- The name of the direction of a stick for a body that looks to the side `sign` of the picture. -/
def stroke (v : Vec) (sign : Float) : String :=
  let x := v.x*sign
  let side := if 0.38 < x then "forward" else if x < -0.38 then "back" else ""
  let tall := if 0.38 < v.y then "up" else if v.y < -0.38 then "down" else ""
  if v.length < 0.4 || side == "" && tall == "" then "rest" else if side == "" then tall else if tall == "" then side else s!"{tall} {side}"

/-- The bindings that count now, with their numbers. -/
def active (s : Scheme) (contexts : List Context) (down : String → Bool) (w : World) (i : Id) (t : Thing) : List (Binding × Nat) :=
  let open_ := contexts.filter fun c => c.holds w i t
  let fits (b : Binding) := b.with_.all down && !b.without.any down
  let all := s.bindings.zipIdx
  let own : List (Binding × Nat) := match open_.find? (·.solo) with
    | some c => all.filter fun (b : Binding × Nat) => b.1.context == c.name
    | none =>
      let rank (b : Binding) : Option Nat := if b.context == "" then some open_.length else open_.findIdx? (·.name == b.context)
      let l : List (Binding × Nat × Nat) := all.filterMap fun (b,k) => (rank b).map (b,k,·)
      l.filterMap fun (b,k,r) => if l.any fun (c,_,q) => c.control == b.control && q < r then none else some (b,k)
  let own := own.filter fun (b,_) => fits b
  own.filter fun (b,_) => !own.any fun (c,_) => c.control == b.control && b.with_.length < c.with_.length

private structure Fire where
  amount : Float := 1
  value : Vec := {}

private def read (p : Player) (c : String) : Vec := ((p.value.find? (·.1 == c)).map (·.2)).getD {}

/-- The inputs of a player in one tick: the new memory, the controls that went down, and those that went up with the time that they were down. Sticks also press `name.up`, `name.down`, `name.left`
and `name.right`. -/
private def take (schemes : Array Scheme) (inputs : Array Input) (now : Float) (p : Player) : Player × List String × List (String × Float) := Id.run do
  let mut p := p
  let mut downs := []
  let mut ups := []
  for e in inputs do
    if let some k := schemes.findIdx? (·.devices.contains e.device) then
      if k != p.scheme then p := {p with scheme := k,on := [],spent := [],early := []}
    let some s := schemes[p.scheme]? | continue
    let analog := e.value != {}
    if analog || e.down then p := {p with value := put p.value e.control e.value} else p := {p with value := p.value.filter (·.1 != e.control)}
    let held (c : String) := p.down.any (·.1 == c)
    let most := if held e.control then s.loose else s.firm
    let sides := if s.bindings.any fun b => b.control.startsWith (e.control ++ ".") || b.with_.any (·.startsWith (e.control ++ ".")) then
      [("up",e.value.y),("down",-e.value.y),("right",e.value.x),("left",-e.value.x)].map fun (n,x) =>
        let c := e.control ++ "." ++ n; (c,e.down && (if held c then s.loose else s.firm) ≤ x) else []
    for (c,d) in (e.control,e.down && (!analog || most ≤ e.value.length || s.bindings.any fun b => b.control == e.control && (b.on matches .drag .. || b.aim == .pointer))) :: sides do
      if d && !(p.down.any (·.1 == c)) then
        let n := match p.count.find? (·.1 == c) with | some (_,t,n) => if now - t ≤ 0.5 then n+1 else 1 | none => 1
        downs := downs ++ [c]
        p := {p with down := (c,now) :: p.down,count := p.count}
        p := {p with count := put p.count c (now,n)}
      else if !d then
        if let some (_,t) := p.down.find? (·.1 == c) then
          ups := ups ++ [(c,now-t)]
          p := {p with down := p.down.filter (·.1 != c)}
  return (p,downs,ups)

private def fires (w : World) (old p : Player) (s : Scheme) (k : Nat) (b : Binding) (downs : List String) (ups : List (String × Float)) (spent : Bool) : Option Fire :=
  let v := read p b.control
  let hit := downs.contains b.control
  let up := (ups.find? (·.1 == b.control)).map (·.2)
  let age := (p.down.find? (·.1 == b.control)).map fun (_,t) => w.time - t
  let way := if 0 < v.x && s.loose ≤ v.x then v.x else 1
  let stick (v : Vec) (dead : Float) : Option Fire :=
    let n := (Vec.mk v.x v.y 0).length
    if n ≤ dead || 1 ≤ dead then none else some {value := (Vec.mk v.x v.y 0).scale (min 1 ((n-dead)/(1-dead))/n)}
  let plain (ok : Bool) : Option Fire := if ok then some {} else none
  match b.on with
  | .press => plain hit
  | .release => plain up.isSome
  | .held after => if age.any (after ≤ · + 1e-9) then some {amount := way} else none
  | .hold n => plain (!spent && age.any (n ≤ · + 1e-9))
  | .tap n => plain (up.any (· ≤ n + 1e-9))
  | .times n _ => plain (hit && (p.count.find? (·.1 == b.control)).any fun (_,_,c) => c % max 1 n == 0)
  | .charge full => up.map fun t => {amount := min 1 (t/max 1e-6 full)}
  | .again first every => plain (hit || age.any fun t => first ≤ t + 1e-9 && ((t - first)/every + 1e-6).floor != ((t - w.tick - first)/every + 1e-6).floor)
  | .toggle => plain (p.on.contains k)
  | .stick dead => stick v dead
  | .cross a c l r =>
    let one (x : String) : Float := if p.down.any (·.1 == x) then 1 else 0
    stick ⟨one r - one l,one a - one c,0⟩ 0
  | .command st path within =>
    let past := ((p.past.find? (·.1 == st)).map (·.2)).getD []
    let ticks (x : Float) := if x ≤ 0 then 1 else w.ticks x
    plain (hit && (CommandInput.Command.mk () (path.map fun (d,x) => ⟨[d],ticks x⟩) () (ticks within) (ticks 0.2)).reads past)
  | .drag least => if up.isSome && least ≤ (v - p.start).length then some {value := v} else none
  | .reach _ => plain (p.goal.any (·.1 == k))
  | .swing speed way =>
    let d := (v - read old b.control).scale (1/w.tick)
    plain (!spent && (old.value.any (·.1 == b.control)) && speed ≤ d.length && (way == {} || d.within way.unit 45))
  | .zone c r => plain (!spent && p.value.any (·.1 == b.control) && (v - c).length ≤ r)
  | .fling hand full => if up.isNone then none else
    let l := ((p.trail.find? (·.1 == hand)).map (·.2)).getD []
    let n := min (w.ticks 0.05) (l.length - 1)
    let d := ((l.getD 0 {}) - (l.getD n {})).scale (1/((max 1 n).real*w.tick))
    some {value := d,amount := min 1 (d.length/max 1e-6 full)}
  | .track => if p.value.any (·.1 == b.control) then some {value := v} else none
  | .turn _ | .mouse _ | .face => none

/-- Sort the recorded inputs into ticks. -/
def recorded (log : Array Input) : World → Array Input := fun w => log.filter fun e => (e.time/w.tick + 1e-6).floor.toUInt64.toNat == w.steps

private def turned (w : World) (inputs : Array Input) (b : Binding) (p : Player) : Player :=
  let v := read p b.control
  let clamp (x : Float) := max (-89) (min 89 x)
  match b.on with
  | .turn rate => if v.length < 0.15 then p else {p with heading := p.heading - v.x*rate*w.tick,pitch := clamp (p.pitch + v.y*rate*w.tick)}
  | .mouse gain => inputs.foldl (init := p) fun p e => if e.control == b.control then {p with heading := p.heading - e.value.x*gain,pitch := clamp (p.pitch + e.value.y*gain)} else p
  | .face => if v == {} then p else {p with heading := Angle.degrees (v.y.atan2 v.x),pitch := Angle.degrees (v.z.atan2 v.flat.length)}
  | _ => p

private def chosen_ (w : World) (i : Id) (t : Thing) (eye : Viewpoint) (p : Player) (v : Vec) : List Id :=
  let own (j : Id) (u : Thing) := j != i && u.side == t.side && 0 < u.mass
  if (v - p.start).length < 0.02 then match (under w eye v t.at_.z (· == i)).2 with
    | some j => if (w.thing? j).any (own j) then [j] else []
    | none => []
  else
    let (a,b) := (p.start,v)
    w.things.zipIdx.toList.filterMap fun (u,j) => if u.gone || !own j u then none else (Gamelib.Viewpoint.place? eye u.at_).bind fun (x,y) =>
      if min a.x b.x ≤ x && x ≤ max a.x b.x && min a.y b.y ≤ y && y ≤ max a.y b.y then some j else none

/-- The orders of one player for one body, and the new memory. -/
private def body (w : World) (s : Scheme) (contexts : List Context) (downs : List String) (ups : List (String × Float)) (old : Player) (p : Player) (i : Id)
    (t : Thing) : Array Change × Player := Id.run do
  let mut p := p
  let mut out := #[]
  let held (c : String) := p.down.any (·.1 == c) || ups.any (·.1 == c)
  let l := active s contexts held w i t
  let upward := w.up t.at_
  let look := gaze p.heading p.pitch upward
  let ahead := gaze p.heading 0 upward
  let right := gaze (p.heading - 90) 0 upward
  let across := t.frame.ex.dot right
  p := {p with side := if across.abs < 0.2 then p.side else if across < 0 then -1 else 1}
  let sign := p.side
  let sticks := (l.filterMap fun (b,_) => match b.on with | .command st .. => some st | _ => none).eraseDups
  p := {p with past := sticks.map fun st => (st,(stroke (read p st) sign :: ((old.past.find? (·.1 == st)).map (·.2)).getD []).take 80)}
  let hands := (l.filterMap fun (b,_) => match b.on with | .fling h _ => some h | _ => none).eraseDups.filter fun h => p.value.any (·.1 == h)
  p := {p with trail := hands.map fun h => (h,(read p h :: ((old.trail.find? (·.1 == h)).map (·.2)).getD []).take 16)}
  let eye := s.eye w i look
  let pointer := read p "pointer"
  -- Switches and places to go to.
  for (b,k) in l do
    if downs.contains b.control then
      if b.on == .toggle then p := {p with on := if p.on.contains k then p.on.erase k else k :: p.on}
      if b.on matches .reach _ then p := {p with goal := put p.goal k (under w eye pointer t.foot.z (· == i)).1}
      if b.on matches .drag _ || b.verb == "pick" then p := {p with start := if (read p b.control) == {} then pointer else read p b.control}
  p := {p with on := p.on.filter fun k => l.any (·.2 == k)}
  let team (b : Binding) : List Id := if b.group && !p.chosen.isEmpty then p.chosen else [i]
  -- A group needs more room at its goal.
  let there (b : Binding) (near : Float) (q : Vec) (j : Id) : Bool := (w.thing? j).all fun u => (level (w.up u.at_) (q - u.foot)).length ≤ near*(team b).length.real.sqrt
  for (b,k) in l do
    if let .reach near := b.on then
      if p.goal.any fun (g,q) => g == k && (team b).all (there b near q) then p := {p with goal := p.goal.filter (·.1 != k)}
  let fired := l.filterMap fun (b,k) => (fires w old p s k b downs ups (p.spent.contains k)).map (b,k,·)
  let long (b : Binding) := match b.on with | .command _ l _ => l.length | .times n _ => n | _ => 0
  let fired := fired.filter fun (b,_) => b.on matches .command .. || !fired.any fun (c,_) => c.control == b.control && (c.on matches .command ..)
  let fired := fired.filter fun (b,_) => !fired.any fun (c,_) => c.control == b.control && (c.on matches .command ..) && long b < long c
  -- An action that acts once waits for the release, or for the end of the movement of the hand.
  let calm (b : Binding) := match b.on with
    | .hold _ => !p.down.any (·.1 == b.control)
    | .swing speed _ => ((read p b.control - read old b.control).scale (1/w.tick)).length < speed/2
    | .zone c r => 1.2*r < (read p b.control - c).length
    | _ => true
  p := {p with spent := (p.spent.filter fun k => l.any fun (b,m) => m == k && !calm b) ++ fired.filterMap fun (b,k,_) => if b.on matches .hold _ | .swing .. | .zone .. then some k else none}
  let aimed (b : Binding) (f : Fire) : Vec × Option Id × String :=
    match b.on with
    | .drag _ =>
      let (a,j) := under w eye p.start t.at_.z (· == i)
      let (c,m) := under w eye f.value t.at_.z (· == i)
      (c - a,m,((j.bind w.thing?).map (·.name)).getD "")
    | _ => match b.aim with
      | .world v => (v,none,"")
      | .body v => (t.frame.dir v,none,"")
      | .stick => let v := if f.value == {} then read p b.control else f.value; (right.scale v.x + ahead.scale v.y,none,"")
      | .picture => (right.scale f.value.x + upward.scale f.value.y,none,"")
      | .look => (look,none,"")
      | .hand =>
        let nose := (level upward t.frame.ex).unitOr t.frame.ex
        let v := if b.on matches .fling .. then f.value else read p b.control
        (nose.scale v.y + (nose.cross upward).scale v.x + upward.scale v.z,none,"")
      | .pointer => let (q,j) := under w eye pointer t.at_.z (· == i); (q - t.at_,j,"")
      | .near far half foes want => match near_ w i t look far half foes want with
        | some (j,d) => (d,some j,"")
        | none => (look,none,"")
  let answered (o : Order) := w.events.any fun e => e.who == some o.who && (e.kind == o.verb || e.what == o.verb)
  p := {p with chosen := p.chosen.filter fun j => (w.thing? j).isSome,early := p.early.filter fun (_,o,t) => w.time < t && !answered o && !fired.any fun (b,_) => b.verb == o.verb}
  let mut early := []
  for (b,k,f) in fired do
    if b.verb == "pick" then
      p := {p with chosen := chosen_ w i t eye p (if (read p b.control) == {} then pointer else read p b.control)}
      continue
    let (aim,target,what) := aimed b f
    for j in team b do
      let goal := if b.on matches .reach _ then (p.goal.find? (·.1 == k)).map (·.2) else none
      if let (some q,.reach near) := (goal,b.on) then
        if there b near q j then continue
      let aim := if b.group && target.isSome || b.aim == .pointer then match w.thing? j with | some u => aim + t.at_ - u.at_ | none => aim else aim
      let aim := match goal,w.thing? j with | some q,some u => (level (w.up u.at_) (q - u.foot)).unitOr {} | _,_ => aim
      let o : Order := {who := j,verb := b.verb,aim,target,what := if b.what == "" then what else b.what,amount := b.amount*f.amount}
      out := out.push (.order o)
      if 0 < b.early then early := (k,o,w.time + b.early) :: early
  for (_,o,_) in p.early do out := out.push (.order o)
  -- What the screen and the other rules need to know about the hands: how far a hold is, and which hand nobody sees.
  for (b,k) in l do
    let full := match b.on with | .hold n => if p.spent.contains k then 0 else n | .charge n => n | .held n => n | _ => 0
    if 0 < full then
      if let some (_,since) := p.down.find? (·.1 == b.control) then
        out := out.push (.order {who := i,verb := "holding",what := b.verb,amount := min 1 ((w.time - since)/full)})
    if b.on == .track && !p.value.any (·.1 == b.control) then out := out.push (.order {who := i,verb := "unseen",what := b.what})
  for j in p.chosen do out := out.push (.order {who := i,verb := "pick",target := some j})
  return (out.push (.order {who := i,verb := "look",aim := look,what := s.name}),{p with early := early ++ p.early})

/-- The rule for all players. `log` gives the inputs of a tick, for example `recorded` inputs. Each player starts with the first scheme and changes it with the device. -/
def input (schemes : List Scheme) (log : World → Array Input) (contexts : List Context := []) (players : List Nat := [0]) : Rule (Array Player) :=
  let schemes := schemes.toArray
  .keep "input" (fun w => players.toArray.map fun n =>
      let first := ((bodies w n)[0]?).bind w.thing?
      let (h,q) := ((schemes[0]?).bind (·.fixed)).getD (first.elim 0 fun t => World.heading (w.up t.at_) t.frame.ex,0)
      {player := n,heading := h,pitch := q,up := first.elim Vec.up fun t => w.up t.at_}) fun w l => Id.run do
    let inputs := log w
    let mut out := #[]
    let mut next := #[]
    for old in l do
      let own := inputs.filter (·.player == old.player)
      let (p,downs,ups) := take schemes own w.time old
      let mut p := p
      let some s := schemes[p.scheme]? | continue
      if let some (h,q) := s.fixed then p := {p with heading := h,pitch := q}
      let all := bodies w p.player
      if let some i := all[0]? then
        if let some t := w.thing? i then
          let held (c : String) := p.down.any (·.1 == c)
          -- On a planet the look goes with the ground, so it keeps its direction for the body also across a pole.
          let up := w.up t.at_
          if up != p.up && s.fixed.isNone then p := {p with heading := World.heading up (gaze p.heading 0 p.up)}
          p := {p with up}
          for (b,_) in active s contexts held w i t do p := turned w own b p
          let (c,q) := body w s contexts downs ups old p i t
          out := c.foldl (init := out) fun out c => match c with
            | .order o => if o.who == i then all.foldl (fun out j => out.push (.order {o with who := j})) out else out.push c
            | _ => out
          p := q
      next := next.push p
    return (out,next)

/-! ## Devices -/

/-- What a device does to the inputs of a person. All of them come `lag` seconds later and only at multiples of `1/rate` seconds. The device loses a control of `tracked` in about `drops` of 1000
seconds, for `gone` seconds each time, and always while it is more than `behind` meters behind the head. The numbers are estimates, so measure your device. -/
structure Device where
  lag : Float := 0.03
  rate : Float := 90
  tracked : List String := []
  drops : Nat := 4
  gone : Float := 0.4
  behind : Float := 0.15
  head : String := "head"
  deriving Repr, BEq, Inhabited

/-- The inputs as the game gets them. Give them in the order of time. A lost control goes up once, and comes back with its next place. The same seed gives the same losses. -/
def Device.sees (d : Device) (log : Array Input) (seed : Nat := 0) : Array Input := Id.run do
  let last := (log.back?.map (·.time)).getD 0
  let mut dice := Lab.Dice.ofSeed seed
  let mut gaps : Array (String × Float) := #[]
  for c in d.tracked do
    for s in [0:last.ceil.toUInt64.toNat] do
      let (n,a) := dice.roll 1000
      let (m,b) := a.roll 1000
      dice := b
      if n < d.drops then gaps := gaps.push (c,s.real + m.real/1000)
  let mut out := #[]
  let mut head : List (Nat × Vec) := []
  let mut lost : List (Nat × String) := []
  for e in log do
    if e.control == d.head then head := put head e.player e.value
    let time := ((e.time + d.lag)*d.rate - 1e-6).ceil/d.rate
    let hides := d.tracked.contains e.control && (gaps.any (fun (c,t) => c == e.control && t ≤ e.time && e.time < t + d.gone) ||
      (head.lookup e.player).any fun h => e.value.y < h.y - d.behind)
    let key := (e.player,e.control)
    if hides then
      if !lost.contains key then
        lost := key :: lost
        out := out.push {e with time,down := false,value := {}}
    else
      lost := lost.erase key
      out := out.push {e with time}
  return out

/-! ## Checks -/

/-- All verbs that somebody used in a run, for example the computer players. `look` and the orders of pages do not count. -/
def asked (reel : Array World) : List String :=
  (reel.foldl (init := []) fun l w => w.orders.foldl (init := l) fun l o => if l.contains o.verb || ["look","pick","page","holding","unseen"].contains o.verb then l else o.verb :: l).reverse

/-- The verbs that a scheme cannot give. `pages` are the verbs that the screens of the game offer. Give the list of the verbs that your rules read, or `asked` for a run of computer players. -/
def missing (schemes : List Scheme) (verbs : List String) (pages : List String := []) : List (String × String) :=
  schemes.flatMap fun s => verbs.filterMap fun v => if pages.contains v || s.bindings.any (·.verb == v) then none else some (s.name,v)

/-- The control for a verb, for prompts on the screen. -/
def Scheme.key? (s : Scheme) (verb : String) : Option String := (s.bindings.find? (·.verb == verb)).map fun b => " + ".intercalate (b.with_ ++ [b.control])

/-- Two bindings that act at the same press in the same context. -/
def Scheme.twice (s : Scheme) : List (String × String) :=
  s.bindings.zipIdx.flatMap fun (a,i) => s.bindings.zipIdx.filterMap fun (b,j) =>
    if i < j && a.control == b.control && a.context == b.context && a.with_ == b.with_ && a.without == b.without && a.on == b.on && a.group == b.group then some (a.verb,b.verb) else none

/-- Exchange controls, as in a menu for the settings. -/
def Scheme.remap (s : Scheme) (new : List (String × String)) : Scheme :=
  let f (c : String) := (new.lookup c).getD c
  {s with bindings := s.bindings.map fun b => {b with control := f b.control,with_ := b.with_.map f,without := b.without.map f,on := match b.on with
    | .cross a c l r => .cross (f a) (f c) (f l) (f r)
    | .command st l x => .command (f st) l x
    | x => x}}

private def Binding.move (b : Binding) (f : String → String) : Binding :=
  {b with control := f b.control,on := match b.on with | .cross a c l r => .cross (f a) (f c) (f l) (f r) | x => x}

private def Binding.uses (b : Binding) : List String := b.control :: match b.on with | .cross a c l r => [a,c,l,r] | _ => []

/-- Pairs of bindings that one press can start together: they share a control with the same held keys, or one of them uses a held key of the other one. -/
private def Scheme.meets (s : Scheme) : List (Nat × Nat) :=
  s.bindings.zipIdx.flatMap fun (a,i) => s.bindings.zipIdx.filterMap fun (b,j) =>
    if i < j && a.context == b.context && ((a.with_ == b.with_ && a.without == b.without && a.uses.any b.uses.contains) || a.uses.any b.with_.contains || b.uses.any a.with_.contains) then
      some (i,j) else none

/-- The verbs that a player can give in a context, or outside of all contexts with an empty name. In a `solo` context no general binding acts. -/
def Scheme.verbs (s : Scheme) (context : String := "") (solo : Bool := false) : List String :=
  let own := s.bindings.filter (·.context == context)
  let rest := if context == "" || solo then [] else s.bindings.filter fun b => b.context == "" && !own.any (·.control == b.control)
  ((own ++ rest).map (·.verb)).eraseDups

/-- A player moves a verb from one control to another one. The verbs that were on the new control in the same context go to the old one, or else the two controls change places everywhere.
No verb gets lost in any context, and no press starts two things that it did not start before. `locked` names controls and verbs that must stay, for example the key for the menu. `solo` names the
contexts that hide everything else. Nothing if the verb is not on the old control, or if no such exchange exists. -/
def Scheme.rebind (s : Scheme) (verb old new : String) (locked : List String := []) (solo : List String := []) : Option Scheme := do
  guard (s.bindings.any fun b => b.verb == verb && b.uses.contains old)
  guard (!locked.contains old && !locked.contains new)
  let f (c : String) : String := if c == old then new else if c == new then old else c
  let homes := (s.bindings.filter fun b => b.verb == verb && b.uses.contains old).map (·.context)
  let one := {s with bindings := s.bindings.map fun b => if b.verb == verb && b.uses.contains old then b.move f else b}
  let two := {s with bindings := s.bindings.map fun b => if b.verb == verb && b.uses.contains old || homes.contains b.context && b.uses.contains new then b.move f else b}
  let contexts := (s.bindings.map (·.context)).eraseDups
  let fair (t : Scheme) : Bool :=
    (s.bindings.zip t.bindings).all (fun (a,b) => a == b || !locked.contains a.verb) && t.meets.all s.meets.contains &&
    contexts.all fun c => let now := t.verbs c (solo.contains c); (s.verbs c (solo.contains c)).all now.contains
  [one,two,s.remap [(old,new),(new,old)]].find? fair

/-- For players who cannot hold a key: these verbs switch on and off. -/
def Scheme.toggled (s : Scheme) (verbs : List String) : Scheme :=
  {s with bindings := s.bindings.map fun b => if verbs.contains b.verb && b.on matches .held _ then {b with on := .toggle} else b}

/-- The fingers of a scheme. Use `Grasp.issues` with the verbs that a player needs at the same time. -/
def Scheme.grasp (s : Scheme) : Grasp String := ⟨s.name,s.bindings.filterMap fun b => if b.finger == "" then none else some ⟨b.verb,b.control,b.finger⟩⟩

private def strokeVec (n : String) : Vec :=
  let has (x : String) := (n.splitOn " ").contains x
  let (x,y) : Float × Float := ((if has "forward" then 1 else if has "back" then -1 else 0),if has "up" then 1 else if has "down" then -1 else 0)
  if x != 0 && y != 0 then ⟨0.7*x,0.7*y,0⟩ else ⟨x,y,0⟩

/-- The movements of the hand for one binding alone, from a time on. `sign` is the side of the picture to which the body looks. -/
def Binding.tape (b : Binding) (device : String) (start : Float) (sign : Float := 1) : Array Input := Id.run do
  let e (t : Float) (c : String) (down : Bool) (v : Vec := {}) : Input := {time := start + t,device,control := c,down,value := v}
  let before := (b.with_.map fun c => e 0 c true).toArray
  let spot : Vec := if b.aim == .pointer then ⟨0.01,0.01,0⟩ else {}
  let press (t long : Float) := #[e t b.control true spot,e (t + long) b.control false]
  return before ++ match b.on with
    | .press | .release | .tap _ | .toggle | .again .. | .reach _ => press 0.1 0.1
    | .held t | .hold t | .charge t => press 0.1 (t + 0.1)
    | .times n gap => (Array.range n).flatMap fun k => press (0.1 + k.real*min 0.15 gap) 0.05
    | .stick _ | .turn _ => #[e 0.1 b.control true ⟨0.5,1,0⟩,e 0.3 b.control true ⟨0,0,0⟩]
    | .cross a .. => #[e 0.1 a true,e 0.3 a false]
    | .command st path _ =>
      let (out,t) := path.foldl (init := ((#[] : Array Input),(0.1 : Float))) fun (out,t) (n,long) => let v := strokeVec n; (out.push (e t st true ⟨v.x*sign,v.y,0⟩),t + max long 0.05)
      out ++ #[e (t - 0.01) b.control true,e (t + 0.1) b.control false,e (t + 0.1) st true]
    | .drag least => #[e 0.1 b.control true ⟨0.01,0.01,0⟩,e 0.3 b.control true ⟨0.01 + 2*least,0.01,0⟩,e 0.4 b.control false ⟨0.01 + 2*least,0.01,0⟩]
    | .swing speed way =>
      let d := (if way == {} then ⟨1,0,0⟩ else way.unit).scale (speed*0.05)
      (Array.range 8).map fun k => e (0.1 + k.real*0.025) b.control true (d.scale k.real + ⟨0,0,0.01⟩)
    | .fling hand full => (#[e 0.1 b.control true] ++ (Array.range 6).map fun k => e (0.1 + k.real*0.025) hand true ⟨0,0.1 + k.real*full*0.0125,0.1⟩).push (e 0.24 b.control false)
    | .zone c r => #[e 0.1 b.control true (c + ⟨3*r,0,0⟩),e 0.3 b.control true (c + ⟨r/10,0,0⟩)]
    | .mouse _ | .face | .track => #[e 0.1 b.control true ⟨1,0,0⟩]

/-- Do each binding alone and watch the orders. The answer lists the bindings whose order does not come, for example because another binding hides it. `w` needs a body for the player 0. The world
stands still, and only the context of the binding holds. -/
def Scheme.deaf (s : Scheme) (w : World) (contexts : List Context := []) : List Binding := s.bindings.filter fun b =>
  let own := contexts.filterMap fun c => if c.name == b.context then some {c with holds := fun _ _ _ => true} else none
  if b.on matches .turn _ | .mouse _ | .face || b.verb == "pick" then false else
  if b.context != "" && own.isEmpty then true else Id.run do
    let look := (s.fixed.map fun (h,_) => h)
    let t := ((bodies w 0)[0]?.bind w.thing?).getD default
    let sign : Float := match look with | some h => if t.frame.ex.dot (Vec.heading (h-90)) < 0 then -1 else 1 | none => 1
    let r := input [s] (recorded (b.tape ((s.devices[0]?).getD "") 0 sign)) own
    let mut w := {w with steps := 0}
    let mut m := r.start w
    for _ in [0:w.ticks 4] do
      let (c,m') := r.act w m
      if c.any fun (_,c) => c.any fun | .order o => o.verb == b.verb && (b.what == "" || o.what == b.what) | _ => false then return false
      m := m'
      w := {w with steps := w.steps + 1}
    return true

end Gamelib.World.Show
