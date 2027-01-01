import Gamelib.World.Rules.MatterLight

/-! Creatures that come by themselves where it is dark or lonely, animals that become friends, and sleep. How a creature moves and fights is a matter of its mind, and what it eats and gives is one of
`grow`. So a creature is an ordinary thing with facts for those rules. -/

namespace Gamelib.World.Matter
open Blockout (Vec Frame)

/-- A kind of thing that comes near the things with the stat `lures`, for example near players.
* One `thing` comes on average each `every` seconds for each lure, `pack` of them together. They come between `near` and `far` meters away from it and not nearer than `near` to any lure.
* `light` gives the least and the greatest light at the place, see `Lights.at_`, and `high` the least and the greatest height above the third axis zero.
* `ground` lists values of the fact `stuff` of the ground, and an empty list allows all.
* `when_` is a fact of the thing with the stat `day` and its values, for example `phase` and `night`, and `from_` the first second of the game.
* No more come while `crowd` of this kind live. Farther than `leaves` meters from all lures they go away again. Zero means never. -/
structure Haunt where
  thing : Thing
  every : Float := 10
  pack : Nat := 1
  near : Float := 15
  far : Float := 40
  light : Float × Float := (0,1)
  high : Float × Float := (-1e9,1e9)
  ground : List String := []
  when_ : Option (String × List String) := none
  from_ : Float := 0
  crowd : Nat := 8
  leaves : Float := 0
  deriving Inhabited

/-- All kinds of creatures that come by themselves. The fact `haunt` of each one names the thing of its kind. `tries` is the number of places that one birth looks at. -/
def haunts (list : List Haunt) (tries : Nat := 8) : Rule Unit := .of "haunts" fun w => Id.run do
  let mut out : Array Change := #[]
  let lures := w.things.filter fun t => !t.gone && 0 < t.base "lures"
  if lures.isEmpty then return out
  let clock := w.things.find? fun t => !t.gone && 0 < t.base "day"
  let mut dice := w.dice "haunts"
  let mut lights : Option Lights := none
  for h in list do
    let mine := w.things.zipIdx.filter fun (t,_) => !t.gone && t.fact? "haunt" == some h.thing.name
    if 0 < h.leaves then for (t,i) in mine do
      if lures.all fun u => h.leaves < (u.at_ - t.at_).length then out := out.push (.remove i)
    let open_ := match h.when_,clock with | some (f,l),some c => l.contains ((c.fact? f).getD "") | some _,none => false | none,_ => true
    if !open_ || w.time < h.from_ || h.crowd ≤ mine.size then continue
    for lure in lures do
      let (x,d) := dice.roll 1000000
      dice := d
      if 1e6*w.tick ≤ h.every*x.real then continue
      let up := w.up lure.at_
      let mut left := min h.pack (h.crowd - mine.size)
      for _ in [0:tries] do
        if left = 0 then break
        let (a,d) := dice.roll 3600
        let (b,d) := d.roll 1001
        let (c,d) := d.roll 2001
        dice := d
        let way := (upright {} (a.real/10) up).ex
        -- A height by chance, and then down to the ground there. So they also come in caves.
        let p := lure.at_ + way.scale (h.near + (h.far-h.near)*b.real/1000) + up.scale (h.far*(c.real/1000-1)/2 + 1)
        if !(w.near p 0.05).isEmpty then continue
        let some s := w.ray p (-up) h.far | continue
        let some u := w.thing? s.id | continue
        if s.normal.dot up < 0.7 || u.legs != 0 || !h.ground.isEmpty && !h.ground.contains ((u.fact? "stuff").getD "") then continue
        let body : Thing := {h.thing with frame := upright {} (a.real/10) up}.ready
        let q := s.at_ + up.scale (edge body (-up) + h.thing.legs + 0.02)
        if q.z < h.high.1 || h.high.2 < q.z || lures.any fun t => (t.at_ - q).length < h.near then continue
        if !(w.near q (body.reach*0.9) fun j _ => j != s.id).isEmpty then continue
        let all := lights.getD (lightsOf w)
        lights := some all
        let bright := all.at_ w (q + up.scale (edge body up))
        if bright < h.light.1 || h.light.2 < bright then continue
        left := left-1
        out := out ++ #[.spawn {h.thing with frame := {body.frame with at_ := q},facts := ("haunt",h.thing.name) :: h.thing.facts}]
  return out

/-- An animal with the meter `trust` and the fact `likes`, for example `corn, apple`: each such good that somebody gives it adds one to its trust. With full trust it takes the side of the giver and
gets the tie `owner` to them. The event `tamed` tells who it was. A change of its mind or its orders is a matter of other rules, which can read both. -/
def tame : Rule Unit := .of "tame" fun w => w.events.flatMap fun e => Id.run do
  if e.kind != "dealt" then return #[]
  let (some j,some i) := (e.who,e.whom) | return #[]
  let (some u,some t) := (w.thing? j,w.thing? i) | return #[]
  let some m := t.meter? "trust" | return #[]
  if m.most ≤ m.value || !(((t.fact? "likes").getD "").splitOn ",").any (·.trimAscii.toString == e.what) then return #[]
  if m.value + e.amount < m.most then return #[.fill i "trust" e.amount]
  return #[.fill i "trust" e.amount,.side i u.side,.tie i j "owner" (1 - t.tie j "owner"),.event {kind := "tamed",who := some j,whom := some i,at_ := t.at_}]

/-- Sleep. The order `sleep` with a `target` needs its stat `bed`, which is also the speed of the rest. Without a target the speed is `ground`, and zero means that nobody can sleep there.
A sleeper has the fact `asleep` and can do nothing: the stats `act`, `walk`, `jump` and `swim` are zero. The meter `rest` fills by the speed in each second.
The sleeper wakes up with a full meter, by a hit, by the order `wake` of the sleeper or of somebody in reach, and when the fact `until` of the thing with the stat `day` gets its value,
for example `phase` and `morning`. The events are `slept` and `woke`. The time goes on as always, so a game that skips the night runs more ticks. -/
def sleeps (ground : Float := 0) (until_ : Option (String × String) := none) (reach : Float := 1) : Rule Unit := .of "sleeps" fun w => Id.run do
  let mut out : Array Change := #[]
  for o in acts w do
    if o.verb != "sleep" then continue
    let some t := w.thing? o.who | continue
    let speed := match o.target with | some j => if reaches w o.who j reach then w.stat j "bed" else 0 | none => ground
    if speed ≤ 0 then out := out.push (.event {kind := "refused",who := some o.who,whom := o.target,at_ := t.at_,what := "sleep"}) else
      out := out ++ #[.learn o.who "asleep" s!"{whole (speed*1000)}",.event {kind := "slept",who := some o.who,whom := o.target,at_ := t.at_}]
  let clock := w.things.find? fun t => !t.gone && 0 < t.base "day"
  let morning := until_.any fun (f,v) => w.events.any fun e => e.kind == "calendar" && e.what == s!"{f}={v}" && clock.isSome
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.facts.isEmpty then continue
    let some speed := (t.fact? "asleep").bind (·.toNat?) | continue
    let hurt := w.events.any fun e => e.kind == "hit" && e.whom == some i && 0 < e.amount
    let called := w.orders.any fun o => o.verb == "wake" && (o.who == i || o.target == some i && 0 < w.stat o.who "act" 1 && reaches w o.who i reach)
    if hurt || called || morning || (t.meter? "rest").any fun m => m.most ≤ m.value then
      out := out ++ #[.learn i "asleep" "",.event {kind := "woke",who := some i,at_ := t.at_,what := if hurt then "hurt" else if called then "called" else ""}]
    else
      out := out.push (.fill i "rest" (speed.real/1000*w.tick*w.pace i))
      for stat in ["act","walk","jump","swim"] do out := out.push (.mark {who := i,stat,times := 0})
  return out

end Gamelib.World.Matter
