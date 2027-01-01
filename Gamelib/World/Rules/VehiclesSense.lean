import Gamelib.World.Rules.VehiclesTools

/-! Sonar and radar: who notices whom from far away, and how well they know the place.

A source has the stat `noise`, its loudness in decibels one meter away while it stands still, and `noise:way`, the loudness of its way at 5 m/s. Each doubling of the speed adds 15. Above the stat
`tears` in m/s its propeller tears the water and adds 18. The stat `echo` is the strength of an echo in decibels for a ping, and for a radar the size in square meters.

Each listener with a set looks again and again. A look that finds somebody writes the event `contact` with the believed place and its error in meters, and the fact `seen:ID` of the listener and of
its riders, as the rule `senses` does. A sound gives a bearing, so its place is wrong by a tenth of the distance for each degree. The order `ping` of a sonar finds the distance, but all others hear
it.

Limits: sound runs straight, and nothing stands in its way. Each border between two areas takes the same part of it. Two areas of water, one above the other, are the warm and the cold layer. A radar
sees only what a ray reaches, and not through water. -/

namespace Gamelib.World.Rules.Vehicles
open Blockout (Vec)

/-- A set of ears or a radar. All things whose stat `stat` is above zero have it. `gain` is its help against the noise around in decibels, `needs` the excess for one half chance in a look. `look` is
the seconds between two looks and `error` the degrees of a bearing. `deaf` is the degrees beside the own stern without hearing. `ping` is the loudness of a ping. `radar` is the range in meters for a
target of one square meter, and zero stands for a set that hears. -/
structure Ears where
  stat : String
  gain : Float := 15
  needs : Float := 3
  look : Float := 2
  error : Float := 2
  deaf : Float := 0
  ping : Float := 0
  radar : Float := 0
  deriving Repr, BEq, Inhabited

/-- The sum of two levels in decibels. -/
def louder (a b : Float) : Float := let (x,y) := if a < b then (b,a) else (a,b); if 40 < x - y then x else x + 10*(1 + (10:Float).pow ((y - x)/10)).log10

/-- The loudness of a thing now. -/
def loudness (w : World) (i : Id) (t : Thing) : Float :=
  let speed := t.velocity.length
  let way := w.stat i "noise:way"
  let all := if way ≤ 0 then w.stat i "noise" else louder (w.stat i "noise") (way + 50*(max 0.3 speed/5).log10)
  let tears := w.stat i "tears"
  if 0 < tears && tears < speed then all + 18 else all

/-- The chance of a look with an excess in decibels. -/
def heard (excess : Float) : Float := 1/(1 + (10:Float).pow (-excess/7))

/-- `murmur` is the noise of the place in decibels, and `border` the loss at a border between two areas. -/
def sonar (sets : List Ears) (murmur : Float := 55) (border : Float := 12) : Rule Unit := .of "sonar" fun w => Id.run do
  let air := media w
  let mut out := #[]
  let mut dice := w.dice "sonar"
  let loud := w.things.zipIdx.filterMap fun (t,i) => if t.gone || t.base "noise" ≤ 0 && t.base "echo" ≤ 0 then none else some (i,t,air t.at_)
  -- The pings of this tick are heard in this tick.
  let fresh := w.orders.toList.filterMap fun o => if o.verb == "ping" && (w.thing? o.who).any (fun t => sets.any fun e => 0 < e.ping && 0 < t.base e.stat) then some o.who else none
  for i in fresh do out := out.push (.event {kind := "ping",who := some i,at_ := (((w.thing? i).map (·.at_)).getD {})})
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone then continue
    for e in sets do
      if t.base e.stat ≤ 0 then continue
      let every := w.ticks e.look
      let now := (w.steps + i) % every == 0
      let pinged := 0 < e.ping && fresh.contains i
      if !(now || pinged || fresh.any (· != i)) then continue
      let here := air t.at_
      let own := loudness w i t
      let hum := louder murmur (own - 60)
      for (j,u,there) in loud do
        if j == i || root w.things j == root w.things i then continue
        let gap := u.at_ - t.at_
        let d := max 1 gap.length
        let loss := 20*d.log10 + d/1000 + (if here.name == there.name then 0 else if (here.density < 50) != (there.density < 50) then 60 else border)
        let behind := 0 < e.deaf && (gap.scale (1/d)).dot t.frame.ex < -(Angle.radians e.deaf).cos
        let excess : Float :=
          if 0 < e.radar then
            if !now || 50 < there.density || 50 < here.density || !w.sees i j then -1000 else
            40*(e.radar*(max 0.001 (w.stat j "echo" 1)).sqrt.sqrt/d).log10
          else
            let hears := if behind || (!now && !fresh.contains j) then -1000 else (if fresh.contains j
                then louder (loudness w j u) (((sets.find? fun x => 0 < x.ping && 0 < u.base x.stat).map (·.ping)).getD 0) else loudness w j u) - loss - hum + e.gain - e.needs
            let echo := if pinged then e.ping + w.stat j "echo" 10 - 2*loss - hum + e.gain - e.needs else -1000
            max hears echo
        if excess < -30 then continue
        let (n,d1) := dice.roll 10000
        dice := d1
        if heard excess*10000 ≤ n.real then continue
        let exact := 0 < e.radar || pinged
        let miss := Angle.radians e.error*d
        let (a,d2) := shaky dice
        let (b,d3) := shaky d2
        dice := d3
        let error := if exact then miss + 5 else e.error*d/10
        let way := gap.scale (1/d)
        let side := way.across
        let at_ := u.at_ + side.scale (a*miss) + way.scale (b*error)
        out := out.push (.event {kind := "contact",who := some i,whom := some j,at_,amount := error,what := if 0 < e.radar then "radar" else if pinged then "ping" else "sound"})
        let c (x : Float) : String := let k := (100*x).round; if k < 0 then s!"-{(-k).toUInt64}" else s!"{k.toUInt64}"
        let fact := s!"{c w.time} {c at_.x} {c at_.y} {c at_.z}"
        out := out.push (.learn i s!"seen:{j}" fact)
        for q in w.things.zipIdx do if q.1.on.any (·.1 == i) && 0 < q.1.legs then out := out.push (.learn q.2 s!"seen:{j}" fact)
  return out

end Gamelib.World.Rules.Vehicles
