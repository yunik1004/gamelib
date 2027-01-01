import Gamelib.Interaction.LaneChart.Judge
import Gamelib.Interaction.BodyPlay.Basic
import Gamelib.World.Show.Hands
import Gamelib.World.Show.Watch

/-! Do the right thing at the right time: press with the music, strike with a hand on the beat, hold, duck, and keep a mark on something that moves. A chart is a list of `Call`s. Everybody with the
fact `chart` and the name of a chart plays it, from the tick in which the fact comes. So a fighter can dance in a fight, and several people can play together.

`calls` judges. It writes the event `call` with the grade in `what` (`0` is the best one and `miss` the last one) and the error in seconds in `amount`, where late is above zero. The grades fill
meters, for example points, a combo or the health. `performs` is a computer player with errors of time and place who gives the same orders as a person. With no errors, its misses are the calls that
this body cannot do.

`keeps` fills the meter `catch` while a thing stays on another one that it has the tie `keep` to. `restless` lets a thing run to and fro.

Limits: one tick is the finest time for a judgment, so use a tick of 1/120 or shorter for narrow windows. The order of a press counts when the rule sees it, one tick after the input. -/

namespace Gamelib.World.Show
open Blockout (Vec)

/-- What a call asks for.
* `order` asks for an order with this verb and this text. An empty text takes each one. `keep` asks for it in each tick until the end.
* `strike` asks that the limb goes through a ball at `at_` with the speed `speed`, in about the direction `way`. A zero `way` takes each direction.
* `stay` asks that the limb is in a ball at `at_` until the end, for the given part of the time. Use it for a handle, a pose, or the head under a beam. Places are meters ahead, to the left and above
  the middle of the body.
* `brings` asks that the player makes an event happen with other rules, for example that a ball lands in a goal. A computer player gives the order `verb` with the `aim` in its own axes, `ahead`
  seconds before. -/
inductive Ask where
  | order (verb : String) (what : String := "") (keep : Bool := false)
  | strike (limb : String) (at_ : Vec) (way : Vec := {}) (radius : Float := 0.15) (speed : Float := 1)
  | stay (limb : String) (at_ : Vec) (radius : Float := 0.15) (part : Float := 0.8)
  | brings (event : String) (what : String := "") (verb : String := "") (aim : Vec := {}) (ahead : Float := 0)
  deriving Repr, BEq, Inhabited

/-- `time` is the time of the call in seconds from the start of the chart. `long` is the length of a held call. -/
structure Call where
  time : Float
  ask : Ask
  long : Float := 0
  deriving Repr, BEq, Inhabited

/-- The limb that a call needs. -/
def Call.limb? (c : Call) : Option String := match c.ask with | .strike n .. | .stay n .. => some n | _ => none

/-- A list of calls in rising time, for example one song, one dance or one drill. -/
structure Chart where
  name : String
  calls : Array Call
  deriving Repr, Inhabited

/-- `windows` are the greatest errors of the grades in milliseconds, the best one first. `worth` gives for each grade, with the miss last, the amounts that it adds to meters of the player. `lead` is
the time between the fact and the start of the chart in seconds. From a value of the meter `combo` on, `chain` multiplies all gains except the combo itself, in rising order. The stat `gain` of the
player multiplies these gains too, so other rules, for example for cards, can raise them for a time. A loss of a meter that hits empty counts with the stat `take`, as for a hit. The stat `late` of
the player is the correction for the device in seconds: `advised` finds it. With `mercy`, a missed call of a limb that the device did not see gives `lost` instead of `miss`, and costs nothing. -/
structure Judge where
  windows : List Nat := [40,80,130]
  worth : List (List (String × Float)) := []
  chain : List (Float × Float) := []
  lead : Float := 0
  mercy : Bool := true
  deriving Repr, Inhabited

/-- One player in a chart: the start, the next call and the calls that wait for a judgment, with the time at which they were held. -/
structure Play where
  who : Id
  chart : String
  start : Float
  open_ : Array (Call × Bool × Float × Bool) := #[]
  next : Nat := 0
  old : List (String × Vec) := []
  deriving Repr, Inhabited

/-- The limb of a body with this name. -/
def limb? (w : World) (i : Id) (name : String) : Option (Id × Thing) :=
  (w.things.findIdx? fun t => !t.gone && t.fact? "limb" == some name && t.ties.any fun (j,a,_) => j == i && a == "limb").bind fun k => (w.thing? k).map (k,·)

private def ball (t : Thing) (p : Vec) (r : Float) : Bool := t.parts.any fun q => ((q.shape.gap ((q.place t).toLocal p)).1 ≤ r)

/-- Keep the plays of everybody with the fact `chart`. -/
private def players (charts : List Chart) (w : World) (l : Array Play) (lead : Float) : Array Play :=
  w.things.zipIdx.filterMap fun (t,i) => if t.gone then none else do
    let n ← t.fact? "chart"
    guard (charts.any (·.name == n))
    match l.find? fun p => p.who == i && p.chart == n with
    | some p => some p
    | none => some {who := i,chart := n,start := w.time + lead}

/-- The rule that grades the players with the fact `chart` and sends one event `call` for each call. -/
def calls (charts : List Chart) (judge : Judge := {}) : Rule (Array Play) := .keep "calls" (fun _ => #[]) fun w l => Id.run do
  let widest := ((judge.windows.getLast?).getD 0).real/1000
  let mut out := #[]
  let mut next := #[]
  for p in players charts w l judge.lead do
    let some c := charts.find? (·.name == p.chart) | continue
    let some t := w.thing? p.who | continue
    let now := w.time - p.start - w.stat p.who "late"
    let mut p := p
    let mut k := p.next
    while (c.calls[k]?).any fun x => x.time - widest ≤ now do
      p := {p with open_ := p.open_.push (c.calls.getD k default,false,0,false)}
      k := k+1
    p := {p with next := k}
    let limbs := (p.open_.filterMap fun (x,_) => x.limb?).toList.eraseDups
    let places := limbs.filterMap fun n => (limb? w p.who n).map fun (j,h) => (n,j,h)
    let verdict (e : Option Float) : Array Change :=
      let n := judge.windows.length
      let g := match e with | some e => LaneChart.grade judge.windows (e*1000).round.toInt64.toInt | none => n
      #[.event {kind := "call",who := some p.who,at_ := t.at_,what := if g == n then "miss" else toString g,amount := e.getD 0}] ++
        ((judge.worth.getD g []).map fun (m,x) =>
          let chain := ((judge.chain.filter (·.1 ≤ t.level "combo")).getLast?.map (·.2)).getD 1
          Change.fill p.who m (x*if m == "combo" then 1 else if 0 < x then chain*w.stat p.who "gain" 1 else if w.soak.contains m then w.stat p.who "take" 1 else 1)).toArray
    let mut kept := #[]
    -- One order answers one call, the earliest one.
    let mut used : List Nat := []
    for (x,begun,held,blind) in p.open_ do
      let blind := blind || x.limb?.any fun n => w.orders.any fun o => o.who == p.who && o.verb == "unseen" && o.what == n
      let fail : Array Change := if blind && judge.mercy then #[.event {kind := "call",who := some p.who,at_ := t.at_,what := "lost"}] else verdict none
      let e := now - x.time
      let mut begun := begun
      let mut held := held
      let mut done := false
      match x.ask with
      | .order verb what keep =>
        let found := w.orders.zipIdx.find? fun (o,m) => o.who == p.who && o.verb == verb && (what == "" || o.what == what) && !used.contains m
        if !keep then
          if let some (_,m) := found then
            used := m :: used
            out := out ++ verdict (some e)
            done := true
        else if found.isSome then
          if !begun then
            begun := true
            held := now
          else if x.time + x.long ≤ now then
            out := out ++ verdict (some (held - x.time))
            done := true
        else if begun then
          -- The release before the end is an error of the same size.
          let early := x.time + x.long - now
          out := out ++ verdict (some (if early < (held - x.time).abs then held - x.time else -early))
          done := true
      | .strike n q way r speed =>
        if let some (_,_,h) := places.find? (·.1 == n) then
          let spot := t.at_ + t.frame.dir q
          let v := h.velocity - t.velocity
          -- The place of the limb in the tick before, for a limb that passes the ball within one tick.
          let was := (p.old.lookup n).getD h.at_
          let passed := ball h spot r || (List.range 4).any fun m => ball {h with frame := {h.frame with at_ := was + (h.at_ - was).scale (m.real/4)}} spot r
          if passed && speed ≤ v.length && (way == {} || v.within (t.frame.dir way).unit 60) then
            out := out ++ verdict (some e)
            done := true
      | .brings kind what .. =>
        if w.events.any fun o => o.who == some p.who && says o kind what then
          out := out ++ verdict (some e)
          done := true
      | .stay n q r part =>
        if 0 ≤ e then
          if let some (_,_,h) := places.find? (·.1 == n) then
            if (h.at_ - (t.at_ + t.frame.dir q)).length ≤ r + h.reach then held := held + w.tick
          if x.long ≤ e then
            out := out ++ if part*x.long ≤ held + 1e-6 then verdict (some 0) else fail
            done := true
      if !done then
        if widest < e && !begun && !(x.ask matches .stay ..) then out := out ++ fail else kept := kept.push (x,begun,held,blind)
    next := next.push {p with open_ := kept,old := places.map fun (n,_,h) => (n,h.at_)}
  return (out,next)

/-- The stat `late` that a player needs after a run: the middle error of all calls that were not missed, if there are `least` of them and it is at least `far` seconds. Nothing means that the stat is
good. -/
def advised (reel : Array World) (who : Id) (least : Nat := 30) (far : Float := 0.008) : Option Float :=
  let errors := (happened reel).toList.filterMap fun (_,e) => if e.kind == "call" && e.who == some who && e.what != "miss" && e.what != "lost" then some (e.amount*1000).round.toInt64.toInt else none
  (LaneChart.advice errors least (far*1000).round.toUInt64.toNat).map fun x => (((reel.back?.bind (·.thing? who)).map (·.base "late")).getD 0) + (Float.ofInt x)/1000

/-! ## A computer player -/

/-- Errors of a player: the standard deviation of the time in seconds and of the place in meters, a constant error, and how many of 1000 calls they miss. `sees` is how long before a call the player
starts to move. Above 60 percent of `limit` calls in a second the errors become wider, and above the limit the player misses calls: a quarter of them at 150 percent. Zero means no limit. `stroke` is
the way of the hand in a strike in meters. All are estimates, so measure real players. -/
structure Hand where
  spread : Float := 0.03
  lean : Float := 0
  aim : Float := 0.02
  slip : Nat := 20
  sees : Float := 0.6
  stroke : Float := 0.35
  limit : Float := 0
  deriving Repr, BEq, Inhabited

/-- A player without any error. -/
def Hand.exact : Hand := {spread := 0,aim := 0,slip := 0}

/-- Errors that a player has chosen for the calls of the next time: the call, the time, the place and whether it gets lost. -/
structure Mind where
  plays : Array Play := #[]
  plans : Array (Id × Nat × Float × Vec × Bool) := #[]
  deriving Repr, Inhabited

private def bell (d : Lab.Dice) (deviation : Float) : Float × Lab.Dice := Id.run do
  let mut d := d
  let mut s : Float := 0
  for _ in [0:6] do
    let (n,e) := d.roll 2001
    s := s + n.real
    d := e
  return ((s - 6000)*deviation/1415,d)

/-- Everybody with the fact `chart` and the fact `plays` with this `name` follows the chart by orders. Give each name its own rule with its own errors. The player allows for the two ticks between an
order and its effect. -/
def performs (charts : List Chart) (name : String := "computer") (skill : Hand := {}) (lead : Float := 0) : Rule Mind := .keep s!"performs {name}" (fun _ => {}) fun w m => Id.run do
  let mut out := #[]
  let mut dice := w.dice s!"performs {name}"
  let plays := (players charts w m.plays lead).filter fun p => ((w.thing? p.who).bind (·.fact? "plays")) == some name
  let mut plans := m.plans
  let mut next := #[]
  for p in plays do
    let some c := charts.find? (·.name == p.chart) | continue
    let some t := w.thing? p.who | continue
    let now := w.time - p.start
    let mut k := p.next
    while (c.calls[k]?).any fun x => x.time - skill.sees ≤ now do
      let here := (c.calls.getD k default).time
      let dense := if skill.limit ≤ 0 then 0 else (c.calls.filter fun x => here - 1 < x.time && x.time ≤ here).size.real/skill.limit
      let over := 100*max 0 (dense - 1)
      let (e,d) := bell dice (skill.spread*(1 + max 0 (dense - 0.6)))
      let (x,d) := bell d skill.aim
      let (y,d) := bell d skill.aim
      let (z,d) := bell d skill.aim
      let (n,d) := d.roll 10000
      dice := d
      plans := plans.push (p.who,k,e + skill.lean,⟨x,y,z⟩,n.real < 10*skill.slip.real + min 9500 (over*over))
      k := k+1
    next := next.push {p with next := k}
    let mut busy : List String := []
    for (who,m,e,off,lost) in plans do
      if who != p.who || lost then continue
      let some x := c.calls[m]? | continue
      let at_ := x.time + e - 2*w.tick
      let limb (n : String) (goal : Vec) : Change := .order {who,verb := "limb",what := n,aim := t.frame.dir goal}
      match x.ask with
      | .order verb what keep =>
        if keep then
          if at_ ≤ now + 1e-9 && now < at_ + x.long + 2*w.tick then out := out.push (.order {who,verb,what})
        else if at_ ≤ now + 1e-9 && now + 1e-9 < at_ + w.tick then out := out.push (.order {who,verb,what})
      | .strike n q way r _ =>
        if busy.contains n || x.time + e + 0.15 < now then continue
        busy := n :: busy
        let way := if way == {} then ⟨1,0,0⟩ else way.unit
        let some (_,h) := limb? w who n | continue
        -- The tool touches the ball before the hand is in the middle of its way.
        let tool := tool h
        let (speed,push) := (w.stat ((limb? w who n).map (·.1) |>.getD 0) "quick" 3,h.base "haste" 28)
        let reach := max 0.02 (skill.stroke/2 - r - h.reach/2)
        let rise := if 2*reach*push ≤ speed*speed then (2*reach/push).sqrt else speed/(2*push) + reach/speed
        let spot := q + off - ⟨tool,0,0⟩
        out := out.push (limb n (if now < at_ - rise then spot - way.scale (skill.stroke/2) else spot + way.scale (skill.stroke/2)))
      | .brings _ _ verb aim ahead =>
        if verb != "" && at_ - ahead ≤ now + 1e-9 && now + 1e-9 < at_ - ahead + w.tick then out := out.push (.order {who,verb,aim := t.frame.dir aim})
      | .stay n q _ _ =>
        if busy.contains n || x.time + x.long < now then continue
        busy := n :: busy
        out := out.push (limb n (q + off))
  return (out,{plays := next,plans := plans.filter fun (i,k,_) => plays.any fun p => p.who == i &&
      (charts.find? (·.name == p.chart)).any fun c => (c.calls[k]?).any fun x => w.time - p.start < x.time + x.long + 0.5})

/-- Calls of a chart that follow too fast for a limb: the two calls, the seconds that the way needs from rest to rest and the seconds between them. The speed and the push come from the limbs of
`who`. -/
def hurried (w : World) (who : Id) (c : Chart) : List (Nat × Nat × Float × Float) := Id.run do
  let mut out := #[]
  let mut last : List (String × Nat × Vec × Float) := []
  for (x,k) in c.calls.zipIdx do
    let (n,q) ← match x.ask with | .strike n q .. | .stay n q .. => pure (n,q) | _ => continue
    let some (_,h) := limb? w who n | continue
    if let some (j,p,t) := last.lookup n then
      let need := travel h (q - p).length
      if x.time - t < need then out := out.push (j,k,need,x.time - t)
    last := (n,k,q,x.time + x.long) :: last.filter (·.1 != n)
  return out.toList

/-! ## Stay on something that moves -/

/-- A thing with the tie `keep` to another one fills its meter `catch` by the value of the tie in each second, as long as the middle of the other one is within its own size. Otherwise the meter falls
by the stat `slack` in each second. The events `full` and `empty` of this meter tell the end. -/
def keeps : Rule Unit := .each "keeps" (fun t => t.ties.any (·.2.1 == "keep")) fun w i t =>
  t.ties.toArray.filterMap fun (j,a,x) => if a != "keep" then none else (w.thing? j).map fun u =>
    .fill i "catch" ((if (u.at_ - t.at_).length ≤ t.reach then x else -(w.stat i "slack"))*w.tick)

/-- A thing with the stat `dart` runs in a new direction of the line `along` about every `dart` seconds, or rests. It gives the order `go`. The memory holds the direction and the end of each run. -/
def restless (along : Vec := ⟨1,0,0⟩) : Rule (List (Id × Float × Float)) := .keep "restless" (fun _ => []) fun w l => Id.run do
  let mut dice := w.dice "restless"
  let mut out := #[]
  let mut next := []
  for (t,i) in w.things.zipIdx do
    let long := if t.gone then 0 else w.stat i "dart"
    if long ≤ 0 then continue
    let mut (way,stop) := (l.lookup i).getD (0,0)
    if stop ≤ w.time then
      let (a,d) := dice.roll 201
      let (b,d) := d.roll 101
      dice := d
      (way,stop) := ((a.real - 100)/100,w.time + long*(0.5 + b.real/100))
    next := (i,way,stop) :: next
    if 0.1 < way.abs then out := out.push (.order {who := i,verb := "go",aim := along.scale way})
  return (out,next)

end Gamelib.World.Show
