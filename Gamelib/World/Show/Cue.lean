import Gamelib.Presentation.SpellEffect
import Gamelib.World.Show.Watch

/-! One table says what the player hears, sees and feels when something happens: sounds, effects, movements of the camera, vibration, captions, animations and changes of the screen. A row names a
cause in the tables of the world and a cue. So a rule never needs to know its sounds, and a new rule gets its cues by new rows.

`cues` is a view: it gives for each tick the cues that begin, play, end and get lost. Each channel has a limit. At the limit, a cue with a higher priority takes the place of the lowest and oldest one.

Equal cues of one tick keep their order: first the row of the table, then the order of the events. Each cue has its own `serial`, and `join` makes one cue of many, for example for a shot of ten
pellets.

**Checks over a recorded run.** `uncued` finds events without a cue. `untold` finds harm on its way that no cue tells early enough. `misplaced` finds assets on a wrong channel. `unwarned` finds hits
that come too soon after their warning. `footprint` measures where and when an attack really hits, with the rules of the game itself, and `pictured` compares the picture with it.

Limits: a check sees only its run and its grid, and it knows the picture only as areas on the ground. -/

namespace Gamelib.World.Show
open Blockout (Vec)

/-- What starts a cue.
* `event` takes the events of a kind. `touch` takes the first tick of a contact with at least this impulse in newton seconds.
* `passes` acts when a meter passes a value, upward or downward. With `part`, the value is a part of the range. Use it for a low health or for the last three seconds of a clock.
* `fact` acts when a fact gets this value, or any new value if it is empty.
* `order` acts when a thing begins to give an order, for example for the sound of a choice on a page.
* `threat` acts when harm of a kind is on its way, see `World.threats`. The cue stays at the place of the harm, has its `size`, and ends with it. An empty kind takes all.
* `while_` plays as long as the state holds, for example an engine or a fire. The cue ends with the state. -/
inductive Cause where
  | event (kind : String) (what : String := "")
  | touch (least : Float := 0)
  | passes (meter : String) (value : Float) (up : Bool := false) (part : Bool := true)
  | fact (name : String) (value : String := "")
  | order (verb : String) (what : String := "")
  | threat (kind : String := "")
  | while_ (state : State)
  deriving Repr, BEq, Inhabited

/-- The place of a cue: the place of the event, or the thing that did it or got it. A cue at a thing follows it. `all` has no place, for example music and messages. An event that names neither a body
nor a place, such as the start of a wave of enemies or the news of a guild, always gives a cue without a place. -/
inductive Spot where | event | who | whom | all deriving Repr, BEq, DecidableEq, Inhabited

/-- What happens when one row gets several causes in one tick.
* `apart` gives a cue to each one.
* `pair` makes one cue for each doer and target, and `all` makes one cue for the row. The cue counts the causes and adds their amounts, and it stays where the first one was. -/
inductive Join where | apart | pair | all deriving Repr, BEq, DecidableEq, Inhabited

/-- One row of the table. Times are seconds. `channel` is for example `sound`, `effect`, `camera`, `vibration`, `caption`, `animation` or `screen`, and `asset` is the name of the sound, the picture
or the text. `gap` is the least time between two cues of this row at one thing. `least` leaves out events with a smaller amount. An amount of `full` gives the strength one, and without `full` the
strength is always one. `who` and `whom` must hold for the things of the event. `layers` is the picture on the ground around the doer, who looks along the first axis, with times from the start of the
cue. -/
structure Row where
  on : Cause
  channel : String
  asset : String
  spot : Spot := .who
  delay : Float := 0
  lasts : Float := 0.5
  priority : Nat := 1
  gap : Float := 0
  least : Float := 0
  full : Float := 0
  who : Option State := none
  whom : Option State := none
  layers : List SpellEffect.Layer := []
  join : Join := .apart
  deriving Repr, Inhabited

/-- One cue in play: the row of the table, the channel, the asset, the times in seconds, and the place and things that it belongs to. -/
structure Cue where
  row : Nat
  channel : String
  asset : String
  start : Float
  /-- Nothing for a cue that plays as long as its state or its threat holds. -/
  stop : Option Float
  at_ : Vec
  follows : Option Id
  who : Option Id
  whom : Option Id
  strength : Float
  priority : Nat
  /-- The text of the event, for example the name of an attack. -/
  what : String
  /-- The cue has no place, so everybody notices it. -/
  everywhere : Bool := false
  /-- The number of the cue in its run. No other cue has it. -/
  serial : Nat := 0
  /-- How many causes the cue stands for, and the sum of their amounts. -/
  count : Nat := 1
  amount : Float := 0
  /-- The radius of the place that a threat hurts, and the seconds until then at the start of the cue. -/
  size : Float := 0
  due : Float := 0
  deriving Repr, Inhabited

/-- The cues of one tick. `lost` found no place on their channel. -/
structure Cues where
  begins : Array Cue := #[]
  plays : Array Cue := #[]
  ends : Array Cue := #[]
  lost : Array Cue := #[]
  deriving Repr, Inhabited

/-- What the view remembers between two ticks. -/
structure Deck where
  old : World
  plays : Array Cue := #[]
  waits : Array Cue := #[]
  last : List ((Nat × Option Id) × Float) := []
  next : Nat := 0

private def part (m : Meter) (share : Bool) : Float := if share then (m.value - m.least)/max 1e-9 (m.most - m.least) else m.value

/-- For each threat of a tick, the number of the same threat in the tick before. It has the same source and kind, and it lies nearest to the place where the old one had to go, at most half a meter and
one tick of its speed away. -/
def sameThreats (old w : World) : Array (Option Nat) := Id.run do
  let mut free := (Array.range old.threats.size).toList
  let mut out := #[]
  for t in w.threats do
    let near := free.foldl (init := (none : Option (Nat × Float))) fun m k => match old.threats[k]? with
      | none => m
      | some o =>
        let d := (t.at_ - (o.at_ + o.velocity.scale w.tick)).length
        if o.source == t.source && o.kind == t.kind && d ≤ 0.5 + o.velocity.length*w.tick && m.all (d < ·.2) then some (k,d) else m
    out := out.push (near.map (·.1))
    if let some (k,_) := near then free := free.filter (· != k)
  return out

/-- The events that the table can start from: the events of the tick, and the things that changed since the tick before. -/
def causes (old w : World) (c : Cause) : Array Event := match c with
  | .event k x => w.events.filter (says · k x)
  | .touch least => w.touches.filterMap fun t =>
      if least ≤ t.force && 0 < t.force && !old.touches.any fun o => o.a == t.a && o.b == t.b then some {kind := "touch",who := some t.a,whom := some t.b,at_ := t.at_,amount := t.force} else none
  | .passes n v up share => w.things.zipIdx.filterMap fun (t,i) => if t.gone then none else do
      let a ← (← old.thing? i).meter? n
      let b ← t.meter? n
      let (x,y) := (part a share,part b share)
      if (if up then x < v && v ≤ y else v < x && y ≤ v) then some {kind := "passes",who := some i,at_ := t.at_,amount := b.value,what := n} else none
  | .fact n v => w.things.zipIdx.filterMap fun (t,i) => if t.gone then none else
      let now := t.fact? n
      if now.isSome && now != (old.thing? i).bind (·.fact? n) && (v == "" || now == some v) then some {kind := "fact",who := some i,at_ := t.at_,what := now.getD ""} else none
  | .order v x => w.orders.filterMap fun o =>
      let same (o : Order) (p : Order) : Bool := p.who == o.who && p.verb == v && p.what == o.what
      if o.verb == v && (x == "" || o.what == x) && !old.orders.any (same o) then
        some {kind := "order",who := some o.who,whom := o.target,at_ := ((w.things[o.who]?).map (·.at_)).getD {},what := o.what} else none
  | .threat k => (w.threats.zip (sameThreats old w)).filterMap fun (t,before) =>
      if before.isNone && fits k t.kind then some {kind := "threat",who := t.source,at_ := t.at_,amount := t.amount,what := t.kind} else none
  | .while_ s => w.things.zipIdx.filterMap fun (t,i) => if !t.gone && s.holds w i t then some {kind := "while",who := some i,at_ := t.at_} else none

private def fitsRow (w : World) (r : Row) (e : Event) : Bool :=
  let ok (s : Option State) (i : Option Id) := s.all fun s => i.any fun i => (w.things[i]?).any (s.holds w i)
  r.least ≤ e.amount && ok r.who e.who && ok r.whom e.whom

/-- No event is impossible to cue: whatever rule writes it, a row for its kind takes it. -/
theorem causes_event {old w : World} {e : Event} (h : e ∈ w.events) : e ∈ causes old w (.event e.kind) := by
  simp [causes,says,fits,h]

/-- The view for a table. `most` gives the limit of a channel. A channel without a limit plays everything. -/
def cues (table : List Row) (most : List (String × Nat) := []) : View Deck Cues where
  start w := {old := {w with threats := #[]}}
  look w d := Id.run do
    let now := w.time
    let mut out : Cues := {}
    let mut plays := #[]
    -- A cue of a threat goes with it.
    let same := sameThreats d.old w
    let moved (c : Cue) : Option Cue := (w.threats.zip same).findSome? fun (t,k) => do
      let o ← d.old.threats[← k]?
      guard (o.source == c.who && o.kind == c.what && o.at_ == c.at_)
      return {c with at_ := t.at_}
    let warns (c : Cue) : Bool := (table[c.row]?).any (·.on matches .threat _)
    for c in d.plays do
      if warns c then
        match moved c with
        | some c => plays := plays.push c
        | none => out := {out with ends := out.ends.push c}
        continue
      let on : Bool := match c.stop,table[c.row]? with
        | some t,_ => now < t
        | none,some r => match r.on,c.who.bind fun i => (w.thing? i).map (i,·) with
          | .while_ s,some (i,t) => s.holds w i t
          | _,_ => false
        | _,_ => false
      if on then plays := plays.push {c with at_ := ((c.follows.bind w.thing?).map (·.at_)).getD c.at_} else out := {out with ends := out.ends.push c}
    let mut last := d.last.filter fun ((r,_),t) => (table[r]?).any fun r => now < t + r.gap
    let mut waits := d.waits.filterMap fun c => if warns c then moved c else some c
    let mut next := d.next
    for (r,k) in table.zipIdx do
      for e in causes d.old w r.on do
        if !fitsRow w r e then continue
        -- The cues of this row in this tick have the numbers from `d.next` on.
        if r.join != .apart then
          if let some i := waits.findIdx? fun c => c.row == k && d.next ≤ c.serial && (r.join == .all || c.who == e.who && c.whom == e.whom) then
            waits := waits.modify i fun c =>
              let amount := c.amount + e.amount
              {c with count := c.count + 1,amount,strength := if r.full ≤ 0 then 1 else min 1 (amount.abs/r.full)}
            continue
        let threat := if r.on matches .threat _ then w.threats.find? fun t => t.source == e.who && t.kind == e.what && t.at_ == e.at_ else none
        let loop := r.on matches .while_ _
        if loop && plays.any (fun c => c.row == k && c.who == e.who && c.stop.isNone) || last.any fun (x,_) => x == (k,e.who) then continue
        if 0 < r.gap then last := ((k,e.who),now) :: last
        let body (i : Option Id) : Option Id := i.filter fun i => (w.things[i]?).any (!·.parts.isEmpty)
        let follows := if threat.isSome then none else match r.spot with | .event | .all => none | .who => body e.who | .whom => body e.whom
        let near := if threat.isNone && e.at_ == {} then (body e.who).orElse fun _ => body e.whom else none
        let everywhere := r.spot == .all || (threat.isNone && follows.isNone && near.isNone && e.at_ == {})
        let start := now + r.delay
        let stop := if loop || threat.isSome then none else some (start + r.lasts)
        let at_ := (((follows.orElse fun _ => near).bind fun i => w.things[i]?).map (·.at_)).getD e.at_
        let strength : Float := if r.full ≤ 0 then 1 else min 1 (e.amount.abs/r.full)
        let c : Cue := {row := k,channel := r.channel,asset := r.asset,start,stop,at_,follows,who := e.who,whom := e.whom,strength,priority := r.priority,what := e.what,everywhere}
        waits := waits.push {c with serial := next,amount := e.amount,size := (threat.map (·.radius)).getD 0,due := (threat.map (·.due)).getD 0}
        next := next + 1
    for c in waits.filter (·.start ≤ now + 1e-9) do
      let same := plays.filter (·.channel == c.channel)
      let full := (most.lookup c.channel).any (· ≤ same.size)
      if full then
        match same.foldl (init := (none : Option Cue)) fun m x => if m.all fun m => x.priority < m.priority || x.priority == m.priority && x.start < m.start then some x else m with
        | some x =>
          if x.priority < c.priority then
            plays := (plays.filter (·.serial != x.serial)).push c
            out := {out with begins := out.begins.push c,ends := out.ends.push x}
          else out := {out with lost := out.lost.push c}
        | none => out := {out with lost := out.lost.push c}
      else
        plays := plays.push c
        out := {out with begins := out.begins.push c}
    return ({out with plays},{old := w,plays,waits := waits.filter (now + 1e-9 < ·.start),last,next})

/-! ## Checks -/

/-- The kinds of events in a run that no row takes, with their texts and the first time. `free` lists the kinds that need no cue. -/
def uncued (table : List Row) (reel : Array World) (free : List String := ["born"]) : List (String × String × Float) := Id.run do
  let mut out := #[]
  for w in reel do
    for e in w.events do
      if free.contains e.kind || out.any (fun (k,x,_) => k == e.kind && x == e.what) then continue
      if !table.any fun r => match r.on with | .event k x => says e k x && fitsRow w r e | _ => false then out := out.push (e.kind,e.what,w.time)
  return out.toList

/-- Rows whose asset does not belong to their channel: the channel, the asset, and the channels that have it. `assets` lists the files of a game as pairs of a channel and an asset. Without a channel
the asset does not exist at all. -/
def misplaced (table : List Row) (assets : List (String × String)) : List (String × String × List String) :=
  (table.filterMap fun r => if assets.contains (r.channel,r.asset) then none else some (r.channel,r.asset,(assets.filter (·.2 == r.asset)).map (·.1))).eraseDups

/-- The hits of a tick in their order, each with the meters of its target right after it, so that a bar or a number can show each single hit. `old` is the tick before. Another change of a meter in the
same tick, for example by healing, belongs to the last hit. -/
def tallies (old w : World) : Array (World.Hit × List (String × Float)) := Id.run do
  let mut out := #[]
  let mut now : List (Id × List (String × Float)) := []
  for (h,k) in w.hits.zipIdx do
    let real (v : World) : List (String × Float) := v.soak.filterMap fun m => ((v.thing? h.target).bind (·.meter? m)).map fun x => (m,x.value)
    let least (m : String) : Float := (((w.thing? h.target).bind (·.meter? m)).map (·.least)).getD 0
    let before := (now.lookup h.target).getD (real old)
    let (after,_) := before.foldl (init := (([] : List (String × Float)),h.amount)) fun (l,left) (m,x) => let n := max (min x (least m)) (x - left); (l ++ [(m,n)],left - (x - n))
    let after := if (w.hits.extract (k + 1) w.hits.size).any (·.target == h.target) then after else real w
    now := (h.target,after) :: now.filter (·.1 != h.target)
    out := out.push (h,after)
  return out

/-- Cues that found no place on their channel, with their times. -/
def dropped (shown : Array Cues) : List (String × Float) := shown.toList.flatMap fun c => c.lost.toList.map fun c => (c.asset,c.start)

/-- A hit without a warning in time. `had` is the time since the first cue of the attacker after its last hit, or nothing. -/
structure Late where
  time : Float
  source : Option Id
  target : Id
  kind : String
  had : Option Float
  deriving Repr, BEq, Inhabited

/-- Harm that no cue told in time: when it came, who sent it, its kind and place, and the time since the first cue, or nothing. -/
structure Sudden where
  time : Float
  source : Option Id
  kind : String
  at_ : Vec
  had : Option Float
  deriving Repr, BEq, Inhabited

/-- Threats that no cue shows at least `react` seconds before they hurt. A cue counts if it belongs to the threat, or if its source caused it after the threat began. A threat hurts when its `due` is
over, also if somebody stops it before. Without `due` it hurts when it ends. A threat that still flies at the end of the run is left out. So this finds unfair harm that the players of the run avoided
by luck. `unwarned` looks at the hits. -/
def untold (reel : Array World) (shown : Array Cues) (react : Float := 0.3) (mute : List String := ["vibration","camera"]) : List Sudden := Id.run do
  let mut out := #[]
  -- The threats in flight with the time of their start and of their first cue.
  let mut live : Array (World.Threat × Float × Option Float) := #[]
  let mut old : World := {}
  for w in reel, s in shown do
    let links := sameThreats old w
    let mut now := #[]
    for (t,k) in w.threats.zip links do
      let (_,start,cue) := (k.bind fun k => live[k]?).getD (t,w.time,none)
      let tells := s.begins.any fun c => !mute.contains c.channel && c.who == t.source && (if 0 < c.size then c.what == t.kind && (1 < c.count || (c.at_ - t.at_).length < 0.01) else t.source.isSome)
      now := now.push (t,start,cue.orElse fun _ => if tells then some w.time else none)
    for ((t,_,cue),k) in live.zipIdx do
      if links.contains (some k) then continue
      let harm := max w.time (old.time + t.due)
      -- The harm itself can bring the first cue, which is too late.
      let had := cue.map (harm - ·)
      if had.all (· + 1e-6 < react) then out := out.push ⟨harm,t.source,t.kind,t.at_,had⟩
    live := now
    old := w
  return out.toList

/-- Hits on the things for which `counts` holds that come less than `react` seconds after the first cue that they could notice. `shown` belongs to the same reel. A cue warns if the attacker caused
it, and a cue of a threat without a source warns of a hit of its kind if the target is in its area. A sound warns up to `hears` meters, and any other cue needs a free line to the target. Cues on
channels in `mute` do not warn, for example the animation of the target itself. -/
def unwarned (reel : Array World) (shown : Array Cues) (react : Float := 0.3) (counts : State := .stat "sight") (hears : Float := 30) (back : Float := 3)
    (mute : List String := ["vibration","camera"]) : List Late := Id.run do
  let mut out := #[]
  let mut last : List ((Option Id × Id) × Float) := []
  for k in [0:reel.size] do
    let some w := reel[k]? | continue
    for e in w.events do
      let some j := e.whom | continue
      if e.kind != "hit" || e.amount ≤ 0 || !(w.things[j]?).any (counts.holds w j) then continue
      let before := ((last.lookup (e.who,j)).getD (-1e9))
      last := put_ last (e.who,j) w.time
      let first := (Array.range (k+1)).findSome? fun m => do
        let v ← reel[m]?
        guard (before < v.time && w.time - back ≤ v.time)
        let c ← shown[m]?
        guard ((if e.who.isSome then c.begins else c.plays).any fun c => c.who == e.who && (e.who.isSome || 0 < c.size && c.what == e.what &&
            (v.thing? j).any fun t => (c.at_ - t.at_).length ≤ c.size + t.reach) && !mute.contains c.channel && (v.thing? j).any fun t =>
          let d := c.at_ - t.at_
          let n := d.length
          if c.everywhere then true else if c.channel == "sound" then n ≤ hears else n < 0.06 ||
              (v.ray t.at_ (d.scale (1/n)) (n - 0.05) fun i => i == j || some i == c.follows || root v.things j == i).isNone)
        return w.time - v.time
      if first.all (· + 1e-6 < react) then out := out.push ⟨w.time,e.who,j,e.what,first⟩
  return out.toList
where put_ (l : List ((Option Id × Id) × Float)) (k : Option Id × Id) (v : Float) := (k,v) :: l.filter (·.1 != k)

/-- Where and when an order really hits. For each point of a grid around `who`, the rules play the order against one `dummy` at this point. A point has the way ahead and to the left of `who` in
meters, and the time of the first hit in seconds. The dummy stands still unless the rules move it. `floor` is the height of its center above that of `who`. -/
def footprint (r : Rule σ) (w : World) (who : Id) (verb : String) (dummy : Thing) (far step seconds : Float) (what : String := "") (floor : Float := 0) : Array
    (Float × Float × Option Float) := Id.run do
  let w := if w.steps == 0 then w.ready else w
  let some t := w.thing? who | return #[]
  let n := Blockout.parts (far/step)
  let mut out := #[]
  for a in [0:2*n+1] do
    for b in [0:2*n+1] do
      let (x,y) : Float × Float := ((a.real - n.real)*step,(b.real - n.real)*step)
      if far < (x*x + y*y).sqrt || (x*x + y*y).sqrt < t.reach then continue
      let spot := t.at_ + t.frame.ex.flat.unit.scale x + (Vec.up.cross t.frame.ex.flat.unit).scale y + ⟨0,0,floor⟩
      let me := w.things.size
      let mut v : World := {w with things := w.things.push ({dummy with frame := {dummy.frame with at_ := spot}} : Thing).ready,orders := w.orders.push {who,verb,what,aim := t.frame.ex}}
      let start := v.time
      let mut m := r.start v
      let mut hit := none
      for _ in [0:w.ticks seconds] do
        (v,m) := step_ r v m
        if v.events.any fun e => e.kind == "hit" && e.whom == some me && e.who == some who then
          hit := some (v.time - start)
          break
      out := out.push (x,y,hit)
  return out
where step_ (r : Rule σ) (w : World) (s : σ) : World × σ := World.step r w s

/-- Compare the picture of an attack with its footprint. `late` is the time from the order to the start of the picture. The picture must show each point that is hit, `react` seconds before the hit
and at the hit, and a focus layer must not show a point that is never hit. `tolerance` is the greatest error in meters. Add the radius of the dummy, because a hit counts as soon as its edge is in the
area. -/
def pictured (layers : List SpellEffect.Layer) (print : Array (Float × Float × Option Float)) (react : Float := 0.1) (tolerance : Float := 0.4) (seen : Float := 0.3)
    (late : Float := 0) : List SpellEffect.Issue :=
  let focus := layers.filter (·.role == .focus)
  let hits := print.filterMap fun (x,y,t) => t.map (x,y,·)
  if focus.isEmpty then (if hits.isEmpty then [] else [.noFocus]) else
  let last := hits.foldl (fun m (_,_,t) => max m t) 0
  let shows (x y t : Float) : Bool := focus.any fun l => seen ≤ l.at_ (t - late) && l.area.gap (x,y) ≤ tolerance
  let hidden := hits.findSome? fun (x,y,t) => if !shows x y t then some (SpellEffect.Issue.hidden x y t) else if !shows x y (t - react) then some (.hidden x y (t - react)) else none
  let wrong := focus.filterMap fun l => (print.find? fun (x,y,t) => t.isNone && l.area.gap (x,y) < -tolerance).map fun (x,y,_) => SpellEffect.Issue.overstates l.name x y
  let long := focus.filterMap fun l => if !hits.isEmpty && seen ≤ l.at_ (last - late + 0.6) then some (SpellEffect.Issue.lingers l.name) else none
  hidden.toList ++ wrong ++ long

/-- The pictures on the ground of a run as the casts of `SpellEffect`, the least important one first. So `SpellEffect.covered` finds warnings that other effects hide in this fight, and `Skill.issues`
compares the colors with the ground. A hit of the doer while its picture runs gives the strike, with the area of the first focus layer. -/
def casts (table : List Row) (reel : Array World) (shown : Array Cues) : List SpellEffect.Cast := Id.run do
  let hits := (happened_ reel).filter fun (_,e) => e.kind == "hit"
  let mut out : Array (Nat × SpellEffect.Cast) := #[]
  for w in reel, s in shown do
    for c in s.begins do
      let some r := table[c.row]? | continue
      if r.layers.isEmpty then continue
      let nose := ((c.who.bind fun i => w.things[i]?).map (·.frame.ex)).getD ⟨1,0,0⟩
      let long := r.layers.foldl (fun m l => max m l.stop) 0
      let area := ((r.layers.find? (·.role == .focus)).map (·.area))
      let strikes := (hits.filterMap fun (t,e) => if e.who == c.who && c.start ≤ t && t ≤ c.start + long then
        area.map fun a => (⟨t - c.start,t - c.start,a⟩ : SpellEffect.Strike) else none).toList
      let skill : SpellEffect.Skill := {name := c.asset,rank := c.priority,strikes := strikes.take 1,layers := r.layers}
      out := out.push (c.priority,{skill,time := c.start,x := c.at_.x,y := c.at_.y,turn := Angle.degrees (nose.y.atan2 nose.x)})
  return (out.toList.mergeSort fun a b => a.1 ≤ b.1).map (·.2)
where happened_ (reel : Array World) := reel.flatMap fun w => w.events.map (w.time,·)

/-- Pictures on the ground that a player can overlook: the asset and the fault. `SpellEffect` compares the color of each focus layer with the grounds of `d`, and finds black and white, details that
are louder than the warning, and opposite hues. -/
def tints (table : List Row) (d : SpellEffect.Demands) : List (String × SpellEffect.Issue) :=
  table.flatMap fun r => if r.layers.isEmpty then [] else ((SpellEffect.Skill.mk r.asset r.priority [] r.layers).issues d).map (r.asset,·)

/-- The greatest number of cues of one channel that begin within one second. Bright flashes on a large part of the picture must stay at three or fewer. -/
def rapid (shown : Array Cues) (channel : String := "screen") (asset : String := "") : Nat :=
  let l := shown.flatMap fun c => (c.begins.filter fun c => c.channel == channel && (asset == "" || c.asset == asset)).map (·.start)
  l.foldl (fun m t => max m (l.filter fun u => t ≤ u && u < t + 1 - 1e-6).size) 0

end Gamelib.World.Show
