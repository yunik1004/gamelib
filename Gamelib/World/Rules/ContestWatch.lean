import Gamelib.World.Rules.ContestField

/-! The eyes of a referee. `watch` tells as events what happens to balls and runners, and `course` leads runners through places in an order. Judges, sounds and reports read these events.

Limits: a zone counts for the middle of a thing, so put the area behind a line by the radius of the ball if the whole ball must cross it. Between two ticks the way is tested at four places, so a
very fast ball can miss a zone that is thinner than a quarter of its way in one tick. -/

namespace Gamelib.World.Rules.Contest
open Blockout (Vec)

/-- What `watch` remembers of one thing: its place, the zones that hold it, what it touches, and for how long it has been at rest. -/
structure Seen where
  who : Id
  at_ : Vec
  inside : List String := []
  on : List Id := []
  calm : Float := 0
  deriving Repr, Inhabited

/-- The names of the zones at a place, such as `court:a`. -/
def zonesAt (l : Array Zone) (p : Vec) : List String := (l.filterMap fun z => if z.holds p then some z.name else none).toList.eraseDups

/-- Watch all things with the stat `ball` or `watched`. The events have the thing in `who`:
* `enter` and `leave` tell the zone in `what`. The amount of `enter` is the speed upward, so a ball that falls into a zone has a negative one.
* `bounce` is a new contact with something without a side. `whom` is the other thing, and `what` lists its kind and the zones at the place, separated by `, `.
* `knock` is the same for a contact that is not below the thing, such as a wall, a net or a rim.
* `touch` is a new contact with a thing that has a side. `who` is then the one who touches, and `whom` the ball.
* `rest` comes once when a thing has been at rest for half a second.

`bump` is a new contact of two enemies who walk. `who` ran faster toward the other one, and the amount is the speed of the approach. Zones are areas but the air, and things that are not solid. -/
def watch : Rule (Array Seen × List (Id × Id)) := .keep "watch" (fun _ => (#[],[])) fun w (seen,pairs) => Id.run do
  let mut out : Array Change := #[]
  let mut next := #[]
  let l := (zones w).filter (·.kind != "air")
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.base "ball" + t.base "watched" ≤ 0 then continue
    let old := (seen.find? (·.who == i)).getD {who := i,at_ := t.at_}
    let way := t.at_ - old.at_
    -- After a jump to another place only the new place counts.
    let steps : List Float := if way.length < 0.01 || 3 < way.length then [1] else [0.25,0.5,0.75,1]
    let mut inside := old.inside
    for z in l do
      let name := z.name
      let was := inside.contains name
      if was then
        if !z.holds t.at_ && !l.any fun y => y.name == name && y.holds t.at_ then
          inside := inside.filter (· != name)
          out := out.push (.event {kind := "leave",who := some i,at_ := t.at_,what := name})
      else if let some k := steps.find? fun k => z.holds (old.at_ + way.scale k) then
        out := out.push (.event {kind := "enter",who := some i,at_ := old.at_ + way.scale k,amount := t.velocity.z,what := name})
        if z.holds t.at_ then inside := name :: inside
        else out := out.push (.event {kind := "leave",who := some i,at_ := t.at_,what := name})
    let mut on := []
    if t.on.isNone then
      for c in w.touches do
        let some j := if c.a == i then some c.b else if c.b == i then some c.a else none | continue
        let some u := w.thing? j | continue
        if !u.solid || !t.solid then continue
        on := j :: on
        if old.on.contains j then continue
        if u.side != "" then out := out.push (.event {kind := "touch",who := some j,whom := some i,at_ := c.at_,amount := c.speed})
        else if 0.3 < c.speed then
          -- The direction of the contact tells a ground from a wall, and not the place, because a fast ball has already moved on.
          let out_ := if c.a == i then c.normal else -c.normal
          let kind := if 0.5 < out_.dot (w.up c.at_) then "bounce" else "knock"
          out := out.push (.event {kind,who := some i,whom := some j,at_ := c.at_,amount := c.speed,what := ", ".intercalate (u.kind :: zonesAt l (c.at_ + ⟨0,0,0.02⟩))})
    let ground := (t.support.map (·.velocity)).getD ({} : Vec)
    let calm := if t.on.isNone && t.support.isSome && (t.velocity - ground).length < 0.15 then old.calm + w.tick else 0
    if calm ≥ 0.5 && old.calm < 0.5 then out := out.push (.event {kind := "rest",who := some i,at_ := t.at_,what := ", ".intercalate inside})
    next := next.push {who := i,at_ := t.at_,inside,on,calm}
  let mut meets := []
  for c in w.touches do
    let (some a,some b) := (w.thing? c.a,w.thing? c.b) | continue
    if a.legs ≤ 0 || b.legs ≤ 0 || !w.hostile c.a c.b then continue
    if meets.contains (c.a,c.b) then continue
    meets := (c.a,c.b) :: meets
    if c.speed < 1 || pairs.contains (c.a,c.b) then continue
    let way := (b.at_ - a.at_).unit
    let (i,j) := if -(b.velocity.dot way) < a.velocity.dot way then (c.a,c.b) else (c.b,c.a)
    out := out.push (.event {kind := "bump",who := some i,whom := some j,at_ := c.at_,amount := c.speed})
  return (out,(next,meets))

/-! ## Runs through places -/

/-- The number in the fact `leg` of a runner. -/
def leg? (t : Thing) : Option Nat := (t.fact? "leg").bind (·.toNat?)

/-- Runs through places in an order: a race with check points, the holes of a round or the bases of a diamond.

A runner has the fact `leg` with the number of places that are behind it. When it comes into the next place of `places`, the fact grows, and the event `leg` tells the number in `amount`. After the
last place the event is `home`, and the fact is empty. With `laps` the places start again so many times.

With `chased`, an enemy who holds a ball stops runners. The event `beaten` comes if the enemy is in the next place of a runner who must go there, because runners wait in all places behind. The event
`tagged` comes if the enemy is within `reach` meters of a runner who is in no place. Both have the enemy in `whom`, and the runner loses the fact. With `single` two runners never share a place: the
one who came first goes on with its fact, so a batter who gets a free base pushes the others. With `fast` above zero, a place counts only for somebody below this speed, as a hole that a quick ball
jumps over.

A runner with the fact `back` must first touch the place behind it again, for example after a caught ball. The fact ends there, and until then the enemy can stop the runner at that place too. -/
structure Course where
  places : List String
  laps : Nat := 1
  chased : Bool := false
  single : Bool := false
  reach : Float := 1
  fast : Float := 0
  deriving Repr, BEq, Inhabited

/-- Runners, riders and own balls pass the places of a course in their order, and enemies with the ball can stop a runner. -/
def course (c : Course) (name : String := "course") : Rule Unit := .of name fun w => Id.run do
  let runners := w.all.filterMap fun (i,t) => (leg? t).map (i,t,·)
  if runners.isEmpty then return #[]
  let l := zones w
  let n := c.places.length
  let place (k : Nat) : String := (c.places[k % max 1 n]?).getD ""
  let inside (k : Nat) (p : Vec) : Bool := let s := place k; l.any fun z => z.kind == s && z.holds p
  let chasers := if !c.chased then #[] else (balls w).filterMap fun b => do let i ← holder? w b; return (i,← w.thing? i)
  let mut out : Array Change := #[]
  for (i,t,k) in runners do
    let foot := t.foot + ⟨0,0,0.05⟩
    let to (k : Nat) : Array Change :=
      if n*c.laps ≤ k then #[.learn i "leg" "",.event {kind := "home",who := some i,at_ := t.at_,amount := k.real,what := place (k-1)}]
      else #[.learn i "leg" (toString k),.event {kind := "leg",who := some i,at_ := t.at_,amount := k.real,what := place (k-1)}]
    let back := (t.fact? "back").any (· != "")
    let home := k == 0 || inside (k-1) foot
    if back && home then out := out.push (.learn i "back" "")
    let late := if back && !home then chasers.find? fun (j,u) => w.hostile i j && (inside (k-1) (u.foot + ⟨0,0,0.05⟩) || inside (k-1) u.at_) else none
    if let some (j,_) := late then
      out := out ++ #[.learn i "leg" "",.learn i "back" "",.event {kind := "beaten",who := some i,whom := some j,at_ := t.at_,amount := k.real,what := place (k-1)}]
    else if back && !home then continue
    else if (c.fast ≤ 0 || t.velocity.length ≤ c.fast) && (inside k foot || inside k t.at_) then out := out ++ to (k+1) else
    let must := (List.range k).all fun m => runners.any fun (j,u,x) => j != i && u.side == t.side && x == m
    let pushed := c.single && 0 < k && inside (k-1) foot && runners.any fun (j,u,x) => j != i && x == k && u.side == t.side && !inside (k-1) (u.foot + ⟨0,0,0.05⟩)
    let gone (kind : String) (j : Id) : Array Change := #[.learn i "leg" "",.event {kind,who := some i,whom := some j,at_ := t.at_,amount := k.real,what := place k}]
    if let some (j,_) := chasers.find? fun (j,u) => w.hostile i j && must && (inside k (u.foot + ⟨0,0,0.05⟩) || inside k u.at_) then out := out ++ gone "beaten" j
    else if let some (j,_) := chasers.find? fun (j,u) => w.hostile i j && (u.at_ - t.at_).flat.length ≤ c.reach + girth t + girth u && (k == 0 || !inside (k-1) foot) then out := out ++ gone "tagged" j
    else if pushed then out := out ++ to (k+1)
  return out

end Gamelib.World.Rules.Contest
