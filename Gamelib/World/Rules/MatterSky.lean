import Gamelib.World.Rules.MatterLight

/-! Light, rain, fire and the air around a body. All results are meters and facts of the things, so plants, guards and players read the same light and the same warmth. -/

namespace Gamelib.World.Matter
open Blockout (Vec Frame)

/-- The meter `light` of a thing holds the light on it, from 0 to 1, see `Lights.at_`. Write this meter for what needs it, and the rule keeps it up to date every `every` seconds.
The sun comes from the meter `hour` of the thing with the stat `day`, without such a clock it is noon.
A thing with the stat `glow` lights so many meters around it, unless its fact `on` is `no`. So does a thing with the fact `burning`, for four meters.
A thing with the stat `mirror`, from 0 to 1, gives this part of the light back at the face along its first axis. -/
def light (every : Float := 0.25) (shade : Float := 0.4) (moon : Float := 0.05) : Rule Unit := .of "light" fun w => Id.run do
  if w.steps % w.ticks every != 0 then return #[]
  let lights := lightsOf w
  return w.things.zipIdx.filterMap fun (t,i) => do
    guard !t.gone
    let m ← t.meter? "light"
    let own (k : Id) : Bool := root w.things k == root w.things i && k != t.support.elim k (·.on) || k == i
    let lit := if lights.lamps.any (·.1 == i) then 1 else lights.at_ w (topOf w t) shade moon own
    let x := m.least + (m.most - m.least)*lit
    guard (1e-3 < (x - m.value).abs)
    return .fill i "light" (x - m.value)

/-- A thing with the stat `ray` sends a beam of so many meters along its first axis, unless its fact `on` is `no`. Mirrors turn it, see `beamOf`.
A thing with the stat `sensor` at its end gets the fact `on`, so wires and doors can read it, and loses it with the beam. -/
def rays : Rule Unit := .of "rays" fun w =>
  let hit := w.things.zipIdx.filterMap fun (t,i) => if t.gone || t.base "ray" ≤ 0 || t.fact? "on" == some "no" then none else (beamOf w i (w.stat i "ray")).2
  w.things.zipIdx.filterMap fun (t,i) => if t.gone || t.base "sensor" ≤ 0 then none else
    let now := if hit.contains i then "yes" else "no"
    if (t.fact? "on").getD "no" == now then none else some (.learn i "on" now)

/-- Rain and water wet a body: its meter `wet` rises to full in `soaks` seconds under the open sky in an area of the kind `rain`, and at once in water.
It dries in `dries` seconds, and ten times as fast at a fire. -/
def wets (soaks : Float := 20) (dries : Float := 120) : Rule Unit := .each "wets" (fun t => (t.meter? "wet").isSome) fun w i t =>
  match t.meter? "wet" with
  | none => #[]
  | some m =>
    let top := topOf w t
    let size := m.most - m.least
    let dt := w.tick*w.pace i
    let rain := w.areas.any fun a => a.kind == "rain" && a.holds w.gravity w.time top && (w.ray top (w.up top) (max 0.01 (a.at_.z + a.size.z/2 - top.z)) (· == i)).isNone
    let x := if !(w.areasAt "water" t.at_).isEmpty then size else if rain then size*dt/soaks else if !(w.areasAt "fire" t.at_).isEmpty then -10*size*dt/dries else -size*dt/dries
    if x < 0 && m.value ≤ m.least || 0 < x && m.most ≤ m.value then #[] else #[.fill i "wet" x]

/-- Things that catch fire: those with the meter `heat`. In an area of the kind `fire` it rises by one in a second, and a full meter means that the thing burns. Away from fire it falls by `cools`.
A burning thing has the fact `burning` and is an area of fire `spread` meters around its body, so it lights its neighbors and every rule about fire sees it.
It burns for the seconds of its stat `burns`, or without an end, and
can then not burn again. Water at its center and a meter `wet` above its half put it out. The event `lit` tells who burns. This rule does no harm: use `hazards`. -/
def blaze (spread : Float := 0.5) (cools : Float := 0.3) : Rule Unit := .of "blaze" fun w => Id.run do
  let mut out : Array Change := #[]
  let fires := w.areas.filter (·.kind == "fire")
  for e in w.events do
    if let some i := e.who then if e.kind == "gone" && fires.any (·.name == s!"blaze {i}") then out := out.push (.dry s!"blaze {i}")
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.meters.isEmpty then continue
    let some m := t.meter? "heat" | continue
    let name := s!"blaze {i}"
    let wet := !(w.areasAt "water" t.at_).isEmpty || (t.meter? "wet").any fun m => (m.least + m.most)/2 < m.value
    let dt := w.tick*w.pace i
    match t.fact? "burning" with
    | some "yes" =>
      let time := t.base "burns"
      if wet || 0 < time && m.value ≤ m.least then
        out := out ++ #[.learn i "burning" (if wet then "no" else "burnt"),.fill i "heat" (m.least - m.value),.dry name]
      else
        let size : Vec := ⟨edge t ⟨1,0,0⟩,edge t ⟨0,1,0⟩,edge t ⟨0,0,1⟩⟩
        out := out.push (.area {name,kind := "fire",at_ := t.at_ + t.velocity.scale w.tick,size := size.scale 2 + (⟨2,2,2⟩ : Vec).scale spread})
        if 0 < time then out := out.push (.fill i "heat" (-(m.most - m.least)*dt/time))
    | some "burnt" => continue
    | _ =>
      let close (d : Vec) (way size : Float) : Bool := way.abs ≤ size/2 + edge t d
      let near := fires.any fun a => a.name != name && close ⟨1,0,0⟩ (t.at_.x - a.at_.x) a.size.x && close ⟨0,1,0⟩ (t.at_.y - a.at_.y) a.size.y && close ⟨0,0,1⟩ (t.at_.z - a.at_.z) a.size.z
      if m.most ≤ m.value && !wet then out := out ++ #[.learn i "burning" "yes",.event {kind := "lit",who := some i,at_ := t.at_}]
      else if near && !wet then out := out.push (.fill i "heat" dt)
      else if m.least < m.value then out := out.push (.fill i "heat" (-cools*dt))
  return out

/-- How the surroundings change a meter of a body, for example breath, warmth or radiation. `places` gives kinds of areas with the change in a second, and the first one that holds the head counts.
`else_` holds in no such place.
An empty meter costs `harm` points in a second by hits of the kind `meter`. So on land `breath` has water with -1 and `else_` 5, and in space it has `air` with 5 and `else_` -1. -/
structure Around where
  meter : String
  places : List (String × Float)
  else_ : Float := 0
  harm : Float := 0
  /-- The change comes only while this other meter lies between the two limits, for example while somebody is fed or stands in the sun. -/
  while_ : Option (String × Float × Float) := none
  deriving Repr, BEq, Inhabited

/-- The stat `METER:else` of a thing, for example of somebody in a warm coat, replaces `else_`, and a mark on it adds to it. -/
def around (list : List Around) : Rule Unit := .each "around" (!·.meters.isEmpty) fun w i t => list.toArray.flatMap fun a => match t.meter? a.meter with
  | none => #[]
  | some m => if a.while_.any fun (k,low,high) => (t.meter? k).all fun n => n.value < low || high < n.value then #[] else
    let p := topOf w t - (w.up t.at_).scale 0.05
    let rate := ((a.places.find? fun (k,_) => w.areas.any fun x => x.kind == k && x.holds w.gravity w.time p).map (·.2)).getD (w.stat i s!"{a.meter}:else" a.else_)
    let dt := w.tick*w.pace i
    let hurt : Array Change := if m.value ≤ m.least && (0 : Float) < a.harm && rate ≤ 0 then #[.hit {target := i,amount := a.harm*dt,kind := a.meter,at_ := t.at_}] else #[]
    (if rate < 0 && m.value ≤ m.least || 0 < rate && m.most ≤ m.value || rate == 0 then #[] else #[.fill i a.meter (rate*dt)]) ++ hurt

/-- The order `eat` uses up one unit of the good `what` and adds its `food` to the meters of the eater. -/
def eat (goods : List Good) : Rule Unit := .of "eat" fun w => (acts w).filterMap fun o => do
  guard (o.verb == "eat")
  let t ← w.thing? o.who
  let g := goodOf goods o.what
  guard (!g.food.isEmpty && 0 < t.count g.name)
  return .pay [⟨some o.who,none,g.name,1⟩] ((g.food.map fun (m,x) => Change.fill o.who m x).toArray.push (.event {kind := "eaten",who := some o.who,at_ := t.at_,what := g.name}))

end Gamelib.World.Matter
