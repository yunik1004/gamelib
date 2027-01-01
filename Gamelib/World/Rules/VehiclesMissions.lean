import Gamelib.World.Rules.VehiclesCharts

/-! Computer pilots for whole flights: take off, pass the gates of a course, keep clear of the hills, land, go around after a bad approach, and fly to another strip in need.

A pilot has the fact `mind` with the name of an entry in the list, and is the aircraft itself or sits in its first seat. The fact `to` holds the number of the strip for the landing. A strip is a
thing whose first axis points the way of the landing, and the stat `strip` above zero makes it a place to which a pilot can divert. Without `to`, the pilot only flies the course. The pilot gives the
orders `go` and `land`, so its rule for the body is `fly`.

Events: `around` for a broken approach with its reason, `divert` with the new strip, and `touchdown`.

Limits: the pilot sees the land below the line of its flight. In the last part of the landing it trusts that others keep away. It knows the distance to each strip. -/

namespace Gamelib.World.Rules.Vehicles
open Blockout (Vec)

/-- A pilot. It flies at least `spare` meters over the land on the next `looks` seconds. `climb` in degrees is the steepest way up that the aircraft can fly, and `slow` its stall speed in m/s. An
approach is bad if the aircraft is more than the part `aside` of the strip beside its middle, faster than `fast` times `slow`, or banked by more than `bank` degrees between the heights `high` and
`low` over the strip. After `tries` bad approaches, below the part `reserve` of the fuel, above `ice` millimeters of ice, or with the part `hurt` of a meter in `cares`, the pilot flies to the
nearest other strip. It sees other aircraft within `eyes` meters and passes them at `room` meters. `react` is the delay of its orders in seconds and `wobble` the error of its heading in degrees. -/
structure Airman where
  name : String
  slow : Float := 25
  climb : Float := 8
  spare : Float := 150
  looks : Float := 40
  aside : Float := 0.35
  fast : Float := 1.8
  bank : Float := 15
  high : Float := 45
  low : Float := 15
  tries : Nat := 2
  reserve : Float := 0.15
  ice : Float := 15
  hurt : Float := 0.3
  cares : List String := ["part:engine"]
  room : Float := 200
  eyes : Float := 8000
  react : Float := 0
  wobble : Float := 0
  deriving Repr, BEq, Inhabited

/-- What a pilot remembers: the next gate, the strip with the bad approaches to it, the strips that were bad, whether it climbs away now, and whether the flight is over. -/
structure FlightLog where
  who : Id
  gate : Nat := 0
  strip : Option Id := none
  tries : Nat := 0
  bad : List Id := []
  away : Bool := false
  over : Bool := false
  deriving Repr, Inhabited

/-- The angle in degrees that clears the land ahead in a direction with `spare` meters. -/
def clearing (w : World) (p d : Vec) (far spare : Float) (skip : Id → Bool) : Float :=
  let up := w.up p
  let d := (level up d).unit
  ([0.1,0.25,0.4,0.6,0.8,1] : List Float).foldl (init := -90) fun m k =>
    let q := p + d.scale (far*k)
    match w.ray (q + up.scale 5000) (-up) 10000 fun i => skip i || 0 < (w.things.getD i default).mass with
    | some s => max m (Angle.degrees (((s.at_ - q).dot up + spare)/(far*k)).atan)
    | none => m

/-- Something that is not the strip stands on it. -/
private def blocked (w : World) (i strip : Id) (s : Thing) : Bool :=
  let half : Vec := match (s.parts.getD 0 default).shape with | .box b => b.scale 0.5 | _ => {}
  w.things.zipIdx.any fun (t,j) => j != i && j != strip && !t.gone && t.solid && 0 < t.mass && root w.things j != i &&
    (let q := s.frame.toLocal t.at_; q.x.abs < half.x && q.y.abs < half.y && 0 < q.z && q.z < half.z + 15)

/-- Two aircraft come nearer than `room` meters within `looks` seconds. `gap` is the way to the other one and `drift` its velocity against the own one. -/
def converging (gap drift : Vec) (looks room : Float) : Bool :=
  let s := bound 0 looks (-(gap.dot drift)/max 1e-6 (drift.dot drift))
  (gap + drift.scale s).length < room

def airmen (list : List Airman) : Rule (List FlightLog) := .keep "airmen" (fun _ => []) fun w old => Id.run do
  let mut out := #[]
  let mut next := []
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.facts.isEmpty then continue
    let some c := (t.fact? "mind").bind fun n => list.find? (·.name == n) | continue
    let some v := driven w i t | continue
    let u := w.things.getD v default
    let p := u.at_
    let up := w.up p
    let order (o : Order) : Change := if c.react ≤ 0 then .order {o with who := i} else .later c.react (.order {o with who := i})
    let wish := ((u.fact? "to").or (t.fact? "to")).bind (·.toNat?)
    let mut m := (old.find? (·.who == i)).getD {who := i,strip := wish}
    if m.over then
      -- A new goal begins a new flight.
      if wish == m.strip || m.bad.contains (wish.getD 0) then next := m :: next; out := out.push (order {who := i,verb := "brake",amount := 1}); continue
      m := {who := i,strip := wish}
    let gates := (((u.fact? "course").or (t.fact? "course")).map (gatesOf w)).getD #[]
    let speed := u.velocity.length
    let skip (k : Id) : Bool := k == v || root w.things k == v
    let ground := u.support.isSome || 0 < w.stat v "wheels"
    -- A need: the nearest strip that was not bad.
    let fuel := (u.meter? "fuel").any fun x => x.value < c.reserve*x.most
    let hurt := c.cares.any fun n => (u.meter? n).any fun x => x.value < c.hurt*x.most
    let need := if fuel then "fuel" else if c.ice < u.level "ice" then "ice" else if hurt then "engine" else if c.tries ≤ m.tries then "approach" else ""
    if need != "" && !m.away && !ground && m.bad.isEmpty || c.tries ≤ m.tries then
      let bad := if c.tries ≤ m.tries then m.strip.toList ++ m.bad else m.bad
      let found := w.things.zipIdx.foldl (init := (none : Option (Id × Float))) fun b (s,k) =>
        if s.gone || s.base "strip" ≤ 0 || bad.contains k || blocked w v k s then b else let d := (s.at_ - p).length; if b.all (d < ·.2) then some (k,d) else b
      match found with
      | some (k,_) =>
        if m.strip != some k then out := out.push (.event {kind := "divert",who := some v,whom := some k,at_ := p,what := need})
        m := {m with strip := some k,tries := 0,bad := if bad.isEmpty then [k] else bad,gate := gates.size}
      -- Nothing else is there, so the pilot tries again.
      | none => m := {m with tries := 0,bad := if bad.isEmpty then m.strip.toList else bad}
    let strip := m.strip.bind w.thing?
    let others := if ground then #[] else w.things.zipIdx.filterMap fun (t,j) =>
      if j != v && !t.gone && 0 < t.mass && t.on.isNone && t.support.isNone && 5 < t.velocity.length && (t.at_ - p).length < c.eyes && w.sees v j then some t else none
    let fly (d : Vec) (least : Float := -90) : Array Change := Id.run do
      -- The first direction in which the aircraft can climb over the land, or else the best one.
      let far := c.looks*max c.slow speed
      let d := Blockout.Frame.spin up (c.wobble*(shaky (moment w i 4)).1) (level up d).unit
      let mut best := (1e9,d)
      for a in ([0,-25,25,-50,50,-80,80,-120,120] : List Float) do
        let e := Blockout.Frame.spin up a d
        let x := clearing w p e far c.spare skip
        -- Another aircraft on this way counts like a mountain.
        let x := if others.any fun t => converging (t.at_ - p) (t.velocity - e.scale (max c.slow speed)) c.looks c.room then max x 0 + 60 else x
        if x < best.1 then best := (x,e)
        if x ≤ 0.8*c.climb then break
      let angle := Angle.radians (bound (-c.climb/2) c.climb (max least best.1))
      return #[order {who := i,verb := "go",aim := (best.2.scale angle.cos + up.scale angle.sin).scale 0.85}]
    match strip with
    | some s =>
      let half : Vec := match (s.parts.getD 0 default).shape with | .box b => b.scale 0.5 | _ => {}
      let r := s.frame.toLocal p
      let high := (p - s.at_).dot up - half.z
      let over := r.x.abs < half.x && r.y.abs < half.y
      if ground && over && speed < 1 && (wish != none) && (m.gate == gates.size || gates.isEmpty) then
        out := out.push (.event {kind := "touchdown",who := some v,whom := m.strip,at_ := p})
        next := {m with over := true,strip := wish,bad := if wish == m.strip then m.bad else wish.toList ++ m.bad} :: next
        continue
      if m.away then
        out := out ++ fly s.frame.ex c.climb
        if 120 < high then m := {m with away := false}
      else if m.gate < gates.size then
        let g := (nearestGate (gates.getD m.gate #[]) p).2
        let d := g.at_ - p
        if (level up d).length < 4*speed + 30 || (if ground then false else d.dot u.frame.ex < 0 && d.length < 8*speed) then m := {m with gate := m.gate+1}
        out := out ++ (if ground && speed < 1.3*c.slow then #[order {who := i,verb := "go",aim := (level up u.frame.ex).unit + up.scale 0.1}] else fly d (rising d up |> min c.climb))
      else if ground && (!over || speed < 1) && r.x < half.x - 1 && !(over && m.tries == 0 && 0 < m.gate) && !over then
        out := out.push (order {who := i,verb := "go",aim := (level up u.frame.ex).unit + up.scale 0.1})
      else
        -- On the way to the strip the hills count until the last kilometers.
        let far := (level up (s.at_ - p)).length
        let why := if high < c.low || c.high < high || -half.x*0.8 < r.x && ground || r.x < -half.x - 800 || half.x < r.x then "" else
          let bank := (Angle.degrees ((u.frame.ey.dot up).atan2 (u.frame.ez.dot up))).abs
          if c.aside*2*half.y < r.y.abs then "aside" else if c.fast*c.slow < speed then "fast" else if c.bank < bank then "bank" else
          if !(w.areasAt "cloud" p).isEmpty then "cloud" else if blocked w v (m.strip.getD 0) s then "blocked" else if half.x*0.3 < r.x then "long" else ""
        -- The one that is nearer to the strip lands first.
        let waits := c.high < high && others.any fun t =>
          (t.at_ - s.at_).length < (p - s.at_).length && converging (t.at_ - p) (t.velocity - u.velocity) c.looks c.room
        if why != "" then
          m := {m with away := true,tries := m.tries+1}
          out := out.push (.event {kind := "around",who := some v,whom := m.strip,at_ := p,what := why})
          out := out ++ fly s.frame.ex c.climb
        else if 4000 < far || waits then out := out ++ fly (s.at_ - p)
        else out := out.push (order {who := i,verb := "land",target := m.strip})
    | none =>
      if gates.isEmpty then next := m :: next; continue
      let g := (nearestGate (gates.getD (m.gate % gates.size) #[]) p).2
      let d := g.at_ - p
      if (level up d).length < 4*speed + 30 then m := {m with gate := m.gate+1}
      out := out ++ (if ground && speed < 1.3*c.slow then #[order {who := i,verb := "go",aim := (level up u.frame.ex).unit + up.scale 0.1}] else fly d (min c.climb (rising d up)))
    next := m :: next
  return (out,next)

end Gamelib.World.Rules.Vehicles
