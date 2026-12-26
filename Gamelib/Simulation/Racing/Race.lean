import Gamelib.Simulation.Racing.Course
import Gamelib.Verification.Balance.Field

/-! A race of many vehicles with items, other ways, collisions and help at the back, played by the drivers of `Gamelib.Simulation.Racing.Driver`.

Use it to compare drivers, vehicles, item tables and help on the same seeds. `race` is a function of its arguments, so the same machine repeats each race exactly. Between two systems the floating-point functions can differ, see `Gamelib.Simulation.Racing.Vehicle`.

Limits: the drivers follow simple rules for items and do not plan ahead. Vehicles that touch only push each other to the side. A shot needs no line of sight, and it flies along the main road. A person can find uses of an item that these drivers do not know. -/

namespace Gamelib.Racing
open Vehicle

/-- What an item does.
`boost` gives seconds of a boost. `sure` is a boost during which nothing hits the user. `trap` lies behind the user until somebody drives into it. `shot` flies with `speed` meters per second to the next one ahead, up to `reach` meters, and it arrives after `warning` seconds or later.
`shield` stops the next hit and stays in the hand until then. `slow` multiplies the top speed of everybody ahead by `part`. -/
inductive Effect where
  | boost (seconds : Float)
  | sure (seconds : Float)
  | trap
  | shot (speed warning reach : Float)
  | shield
  | slow (seconds part : Float)
  deriving Repr, BEq, Inhabited

/-- `weights` holds the weight of the item for each place, the leader first. A place after the end of the list has the weight zero. -/
structure Item where
  name : String
  effect : Effect
  weights : List Nat
  deriving Repr, BEq, Inhabited

/-- The chance to get an item at a place, with zero for the leader. -/
def chance (items : List Item) (place : Nat) (name : String) : Rat :=
  let weight (l : List Item) := (l.map fun i => i.weights.getD place 0).sum
  let all := weight items
  if all == 0 then 0 else (weight (items.filter (·.name == name)) : Rat)/all

private def draw (items : List Item) (place ticket : Nat) : Option Item := match items with
  | [] => none
  | i :: rest => let n := i.weights.getD place 0; if ticket < n then some i else draw rest place (ticket-n)

/-- A hit takes away the control for `spin` seconds, and nothing hits again for `safe` seconds after it. Behind the leader the top speed grows evenly up to the part `help` at a distance of `far` meters. A box gives its item after the reaction of the driver and `roll` seconds.
A trap has the width `trapWidth` and works after one second. A pad gives `pad` seconds of a boost. -/
structure Rules where
  world : World := {}
  items : List Item := []
  spin : Float := 1.1
  safe : Float := 2.5
  help : Float := 0
  far : Float := 150
  roll : Float := 0.8
  pad : Float := 1
  trapWidth : Float := 2.4
  deriving Repr, Inhabited

/-- Somebody in a race. With `lurk` above zero the driver stays this number of meters behind the leader until the last round, to get better items. -/
structure Seat where
  id : Nat := 0
  vehicle : Vehicle
  driver : Driver
  lurk : Float := 0
  deriving Repr, Inhabited

/-- The state of one vehicle in a race. `goal` is the way in meters from the first start line. -/
structure Racer where
  ride : Ride := {}
  way : Nat := 0
  round : Nat := 0
  item : Option Item := none
  wait : Float := 0
  slip : Driver.Slip := {}
  slow : Float := 0
  part : Float := 1
  sure : Float := 0
  hits : Nat := 0
  blocked : Nat := 0
  used : Nat := 0
  goal : Float := 0
  finish : Option Float := none
  place : Nat := 0
  helpless : Float := 0
  deriving Repr, Inhabited

/-- A hit counts if no shield, no sure boost and no protection stops it. -/
def Racer.hit (r : Racer) (g : Rules) : Racer :=
  if 0 < r.sure || 0 < r.ride.safe then r
  else if (r.item.map (·.effect)) == some .shield then {r with item := none, blocked := r.blocked+1}
  else {r with hits := r.hits+1, ride := {r.ride with out := g.spin, safe := g.spin+g.safe, boost := 0}}

/-- The result of a race. All lists have the order of the seats. `laps` holds the places at the end of each round of the leader. `helpless` is the longest time without control for one driver, where hits in the protection after a hit count as one chain. `passes` counts better places after the first five seconds. -/
structure Heat where
  times : List (Option Float)
  laps : List (List Nat)
  hits : List Nat
  falls : List Nat
  used : List Nat
  blocked : Nat
  passes : Nat
  bumps : Nat
  helpless : Float
  deriving Repr, Inhabited

private def placesOf (l : Array Racer) : List Nat :=
  let score (r : Racer) := match r.finish with | some t => 1e9-t | none => r.goal
  l.toList.map fun a => l.toList.countP fun b => score a < score b

/-- One race. Two vehicles start in each row, and the seats give the order of the start. The race stops after `time` seconds, and a driver without a finish has no time.

The drivers use a boost on a straight road, keep it for a fork that is less than 150 meters ahead, and take a way with a boost. A driver who is not careful takes each way. They drop a trap if somebody is less than 25 meters behind. All other items go off at once. -/
def race (g : Rules) (c : Course) (seats : Array Seat) (seed : Nat) (time : Float := 300) : Heat := Id.run do
  let n := seats.size
  let size := c.main.length
  let dt := g.world.tick
  let full := c.laps.toFloat*size
  let beat := max 1 (1/dt).round.toUInt64.toNat
  let roads := (Array.range (c.ways.size+1)).map c.lane
  let plans := seats.map fun s => (Array.range (c.ways.size+1)).map fun w => s.vehicle.guide g.world (c.lane w) (c.line w) s.driver.share
  let mut dice := Lab.Dice.ofSeed seed
  let mut l : Array Racer := (Array.range n).map fun i => {ride := {s := size-6-5*(i/2).toFloat-(i%2).toFloat*2, d := if i%2==0 then 2.5 else -2.5}, place := i}
  let mut traps : List (Float × Float × Float) := []
  let mut shots : List (Nat × Float) := []
  let mut laps : List (List Nat) := []
  let mut passes := 0
  let mut bumps := 0
  let mut helpless := 0.0
  for tick in List.range (time/dt).toUInt64.toNat do
    let now := tick.toFloat*dt
    -- Places change four times in a second.
    if tick%(max 1 (beat/4)) == 0 then
      for (p,i) in (placesOf l).zipIdx do
        if 5 < now && p < (l[i]?.getD default).place then passes := passes+1
        l := l.modify i fun r => {r with place := p}
    let lead := l.foldl (fun m r => max m r.goal) (-1e9)
    for (i,t) in shots do if t ≤ dt then l := l.modify i (·.hit g)
    shots := shots.filterMap fun (i,t) => if t ≤ dt then none else some (i,t-dt)
    for i in [0:n] do
      let mut r := l[i]?.getD default
      if r.finish.isSome then continue
      let some s := seats[i]? | continue
      if tick%beat == 0 then
        let (slip,d) := s.driver.slip dice
        dice := d
        r := {r with slip}
      -- Choose a way 15 meters before the fork.
      if r.way == 0 then
        for (w,k) in c.ways.toList.zipIdx do
          if w.fork-16 ≤ r.ride.s && r.ride.s < w.fork-14 && r.ride.out ≤ 0 then
            if let some (Effect.boost t) := r.item.map (·.effect) then
              if r.wait ≤ 0 && r.ride.boost < 1 then r := {r with item := none, used := r.used+1, ride := {r.ride with boost := t}}
            if 1 < r.ride.boost || !s.driver.careful then r := {r with way := k+1}
      else if let some w := c.ways[r.way-1]? then
        if w.join ≤ r.ride.s then r := {r with way := 0, ride := {r.ride with s := r.ride.s+w.saves}}
      let road := roads[r.way]?.getD c.main
      -- Go around a trap that is far enough to react and near enough to see.
      let mut aside := 0.0
      for (ts,td,_) in traps do
        let gap := ts-c.along r.way r.ride.s
        if s.driver.react*r.ride.v < gap && gap < 35 && (td-r.ride.d).abs < 2.2 then aside := if 0 < td then -3 else 3
      let gap := lead-r.goal
      let help := 1+g.help*max 0 (min 1 (gap/max 1 g.far))
      let most := help*(if 0 < r.slow && r.sure ≤ 0 then r.part else 1)*(if 0 < s.lurk && gap < s.lurk && r.goal < full-size then 0.8 else 1)
      let plan := (plans[i]?.getD #[])[r.way]?.getD default
      let before := c.along r.way r.ride.s
      let ride := s.vehicle.step g.world road r.ride (s.driver.wheel s.vehicle road plan r.ride r.slip aside) most
      let after := c.along r.way ride.s
      r := {r with ride, slow := max 0 (r.slow-dt), sure := max 0 (r.sure-dt), wait := max 0 (r.wait-dt)}
      for p in c.boxes do
        if before < p && p ≤ after && r.item.isNone && ride.air ≤ 0 then
          let (t,d) := dice.roll (g.items.map fun x => x.weights.getD r.place 0).sum
          dice := d
          r := {r with item := draw g.items r.place t, wait := s.driver.react+g.roll}
      for p in c.pads do
        if before < p && p ≤ after && r.way == 0 && ride.d.abs < 3 then r := {r with ride := {r.ride with boost := max r.ride.boost g.pad}}
      if r.way == 0 && ride.air ≤ 0 then
        for (ts,td,born) in traps do
          if before-0.5 < ts && ts ≤ after+0.5 && (td-ride.d).abs < g.trapWidth/2 && born+1 < now then
            traps := traps.filter fun x => x != (ts,td,born)
            r := r.hit g
      if r.wait ≤ 0 && r.ride.out ≤ 0 && r.ride.air ≤ 0 then if let some item := r.item then
        let spent := {r with item := none, used := r.used+1}
        match item.effect with
        | .boost t =>
          let near := r.way == 0 && c.ways.any fun w => r.ride.s < w.fork-14 && w.fork-150 < r.ride.s
          if !near && road.left r.ride.s == 0 && road.left (r.ride.s+25) == 0 && r.ride.boost ≤ 0 then r := {spent with ride := {r.ride with boost := t}}
        | .sure t => r := {spent with sure := t, ride := {r.ride with boost := t}}
        | .trap =>
          if r.way == 0 && l.any fun o => 0 < r.goal-o.goal && r.goal-o.goal < 25 then
            r := spent
            traps := (after-2,ride.d,now) :: traps
        | .shot speed warning reach =>
          if let some j := (List.range n).find? fun j => let o := l[j]?.getD default; o.place+1 == r.place && o.finish.isNone then
            let gap := (l[j]?.getD default).goal-r.goal
            if gap < reach then
              r := spent
              shots := (j,max warning (max 0 gap/max 1 (speed-(l[j]?.getD default).ride.v))) :: shots
        | .shield => pure ()
        | .slow t part =>
          r := spent
          let mine := r.goal
          l := l.map fun o => if o.goal ≤ mine || 0 < o.sure then o else if (o.item.map (·.effect)) == some .shield then {o with item := none, blocked := o.blocked+1} else {o with slow := t, part}
      -- A round ends on the main road only, so nobody can win a round on a way.
      if r.way == 0 && size ≤ r.ride.s then r := {r with round := r.round+1, ride := {r.ride with s := r.ride.s-size}}
      let goal := (r.round.toFloat-1)*size+c.along r.way r.ride.s
      r := {r with goal, helpless := if 0 < r.ride.out then r.helpless+dt else if 0 < r.ride.safe then r.helpless else 0}
      helpless := max helpless r.helpless
      if full ≤ goal then r := {r with finish := some (now+dt-(goal-full)/max 1 r.ride.v)}
      l := l.set! i r
    -- Vehicles that touch push each other to the side. The heavy one moves less.
    for i in [0:n] do for j in [0:i] do
      let (a,b) := (l[i]?.getD default,l[j]?.getD default)
      if let (some x,some y) := (seats[i]?,seats[j]?) then
        let (x,y) := (x.vehicle,y.vehicle)
        let wide := (x.width+y.width)/2
        let off := a.ride.d-b.ride.d
        if a.finish.isNone && b.finish.isNone && a.way == b.way && (a.ride.s-b.ride.s).abs < (x.length+y.length)/2 && off.abs < wide then
          let push := (wide-off.abs)*0.6*(if off < 0 then -1 else 1)/(x.mass+y.mass)
          bumps := bumps+1
          l := l.set! i {a with ride := {a.ride with d := a.ride.d+push*y.mass}}
          l := l.set! j {b with ride := {b.ride with d := b.ride.d-push*x.mass}}
    if laps.length < c.laps && l.any (fun r => (laps.length+1).toFloat*size ≤ r.goal) then laps := laps ++ [placesOf l]
    if l.all (·.finish.isSome) then break
  let all := l.toList
  return {times := all.map (·.finish), laps, hits := all.map (·.hits), falls := all.map (·.ride.falls), used := all.map (·.used), blocked := (all.map (·.blocked)).sum, passes, bumps, helpless}

namespace Heat
variable (h : Heat)
private def seconds : List Float := h.times.map (·.getD 1e9)
/-- The places of the seats, with zero for the winner. Equal times share a place, and all without a finish share the last one. -/
def places : List Nat := h.seconds.map fun t => h.seconds.countP (· < t)
/-- Each driver arrived. -/
def complete : Bool := h.times.all (·.isSome)
/-- Seconds between the first and the last driver, if all arrived. -/
def spread? : Option Float := if h.complete then some (h.seconds.foldl max 0-h.seconds.foldl min 1e9) else none
/-- The leader at the start of the last round also wins. -/
def held : Bool := match h.laps.reverse with | _ :: before :: _ => before.idxOf 0 == h.places.idxOf 0 | _ => false
end Heat

/-- A race with its course and its seats. -/
structure Record where
  course : String
  seats : Array Seat
  heat : Heat
  deriving Inhabited

/-- Put a list into a random order. -/
def shuffle {A : Type} [Inhabited A] (l : Array A) (dice : Lab.Dice) : Array A × Lab.Dice := Id.run do
  let mut l := l
  let mut d := dice
  for i in [0:l.size] do
    let (j,e) := d.roll (l.size-i)
    d := e
    l := l.swapIfInBounds i (i+j)
  return (l,d)

/-- Race `runs` times, each time on the next course. The seats get a random start order in each race, so the start place does not follow the driver. The same `first` gives the same start orders and the same seeds, so two versions of the rules can be compared race by race. -/
def races (g : Rules) (courses : Array Course) (seats : Array Seat) (runs : Nat) (first : Nat := 0) : List Record :=
  if courses.isEmpty then [] else Lab.sweep runs fun k =>
    let (seats,d) := shuffle seats (.ofSeed (first+k+500000))
    let c := courses[k%courses.size]?.getD default
    {course := c.name, seats, heat := race g c seats (d.roll 1000000).1}

/-- The label and the place of each seat, for the checks in `Gamelib.Verification.Balance.Field`. -/
def table {A : Type} (l : List Record) (label : Seat → A) : List (Lab.Table A) := l.map fun r => (r.seats.toList.map label).zip r.heat.places
/-- The part of the races with a property, or zero without a race. -/
def part (l : List Record) (test : Record → Bool) : Rat := (l.countP test : Rat)/l.length
/-- The value in the middle of a list, for example of the gaps between the first and the last driver. -/
def median (l : List Float) : Option Float := (l.mergeSort (· ≤ ·))[l.length/2]?

/-- Seconds that a hit costs at full speed on a straight and flat road, without the items that others win in that time. -/
def hitCost (g : Rules) (v : Vehicle) : Option Float :=
  let l := ({pieces := [Road.go 2000 12]} : Road).lane
  let far (r : Ride) : Option Float := passed ((List.range (60/g.world.tick).toUInt64.toNat).foldl (init := #[r]) fun a _ => a.push (v.step g.world l (a.back?.getD {}) {})) 600
  do return (← far {v := v.top, out := g.spin})-(← far {v := v.top})
/-- Seconds that a fall costs against a road without the gap: the crane and the way to the top speed. -/
def fallCost (g : Rules) (v : Vehicle) (gap : Float := 15) : Option Float :=
  let l := ({pieces := [Road.go 100 12,{Road.go gap 12 with tag := g.world.gap},Road.go 1900 12]} : Road).lane
  let flat := ({pieces := [Road.go 2000 12]} : Road).lane
  let slow := (Vehicle.leapSpeed g.world.gravity gap g.world.ramp)*0.95
  let far (l : Road.Lane) (r : Ride) : Option Float := passed ((List.range (60/g.world.tick).toUInt64.toNat).foldl (init := #[r]) fun a _ => a.push (v.step g.world l (a.back?.getD {}) {})) 600
  -- The first try starts just before the gap and is a little too slow.
  do return (← far l {s := 99.9,v := min v.top slow})-(← far flat {s := 99.9,v := min v.top slow})

end Gamelib.Racing
