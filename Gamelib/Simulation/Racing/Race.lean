import Gamelib.Core.Decimal
import Gamelib.Simulation.Racing.Course
import Gamelib.Verification.Balance.Field
import Gamelib.Verification.Balance.Sample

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

/-- Two vehicles that still race touch each other. Most pairs do not, so this question makes no copy of a racer. -/
private def touches (c : @& Course) (x y : @& Seat) (a b : @& Racer) : Bool :=
  a.way == b.way && (a.ride.d-b.ride.d).abs < (x.vehicle.width+y.vehicle.width)/2 && a.finish.isNone && b.finish.isNone && c.apart a.way a.ride.s b.ride.s < (x.vehicle.length+y.vehicle.length)/2

/-- Vehicles that touch push each other to the side. The heavy one moves less. The number counts the contacts. -/
def shoulder (c : Course) (seats : Array Seat) (l : Array Racer) : Array Racer × Nat := Id.run do
  let mut l := l
  let mut bumps := 0
  for i in [0:l.size] do for j in [0:i] do
    if i < seats.size then
      if touches c seats[i]! seats[j]! l[i]! l[j]! then
        let (a,b,x,y) := (l[i]!,l[j]!,seats[i]!.vehicle,seats[j]!.vehicle)
        let wide := (x.width+y.width)/2
        let off := a.ride.d-b.ride.d
        let push := (wide-off.abs)*0.6*(if off < 0 then -1 else 1)/(x.mass+y.mass)
        bumps := bumps+1
        l := l.set! i {a with ride := {a.ride with d := a.ride.d+push*y.mass}}
        l := l.set! j {b with ride := {b.ride with d := b.ride.d-push*x.mass}}
  return (l,bumps)

/-! ## One race in steps -/

/-- What stays the same during a race. Element zero of `roads` and of each driver in `plans` is the main road, and the other ways follow. -/
private structure Track where
  g : Rules
  c : Course
  seats : Array Seat
  roads : Array Road.Lane
  plans : Array (Array Guide)

/-- The state of a race. A trap has a place on the main road, a place across it and the time of its drop. A shot has its target and the seconds until the hit. -/
private structure Progress where
  racers : Array Racer
  dice : Lab.Dice
  traps : List (Float × Float × Float) := []
  shots : List (Nat × Float) := []
  laps : List (List Nat) := []
  passes : Nat := 0
  bumps : Nat := 0
  helpless : Float := 0

namespace Track
variable (x : @& Track)

private def tick : Float := x.g.world.tick
/-- The length of all rounds. -/
private def full : Float := x.c.laps.real*x.c.main.length

/-- The vehicles behind the start line, two in each row. -/
private def grid : Array Racer := (Array.range x.seats.size).map fun i =>
  {ride := {s := x.c.main.length-6-5*(i/2).real-(i%2).real*2, d := if i%2==0 then 2.5 else -2.5}, place := i}

/-- Give everybody the present place. A better place after the first five seconds counts as a pass. -/
private def rank (now : Float) (p : Progress) : Progress := Id.run do
  let mut p := p
  for (place,i) in (placesOf p.racers).zipIdx do
    if 5 < now && place < (p.racers[i]?.getD default).place then p := {p with passes := p.passes+1}
    p := {p with racers := p.racers.modify i fun r => {r with place}}
  return p

/-- Shots come nearer, and those that arrive hit their targets. -/
private def shoot (p : Progress) : Progress :=
  let dt := x.tick
  {p with racers := p.shots.foldl (fun l (i,t) => if t ≤ dt then l.modify i (·.hit x.g) else l) p.racers
          shots := p.shots.filterMap fun (i,t) => if t ≤ dt then none else some (i,t-dt)}

/-- Choose a way 15 meters before its fork. A driver uses a boost for it, and a careful one takes it only with a boost. -/
private def branch (s : Seat) (r : Racer) : Racer := Id.run do
  let mut r := r
  for (w,k) in x.c.ways.toList.zipIdx do
    if w.chooses r.ride.s r.ride.v x.tick && r.ride.out ≤ 0 then
      if let some (Effect.boost t) := r.item.map (·.effect) then
        if r.wait ≤ 0 && r.ride.boost < 1 then r := {r with item := none, used := r.used+1, ride := {r.ride with boost := t}}
      if 1 < r.ride.boost || !s.driver.careful then r := {r with way := k+1}
  return r

/-- Return from a way to the main road at its end. -/
private def rejoin (r : Racer) : Racer := match x.c.ways[r.way-1]? with
  | some w => if w.join ≤ r.ride.s then {r with way := 0, ride := {r.ride with s := r.ride.s+w.saves}} else r
  | none => r

/-- The way to the side around a trap that is far enough to react and near enough to see. -/
private def dodge (traps : List (Float × Float × Float)) (s : Seat) (r : Racer) : Float :=
  traps.foldl (init := 0) fun aside (ts,td,_) =>
    let gap := x.c.wrap (ts-x.c.along r.way r.ride.s)
    if s.driver.react*r.ride.v < gap && gap < 35 && (td-r.ride.d).abs < 2.2 then if 0 < td then -3 else 3 else aside

/-- The part of the top speed: help behind the leader, less after an item of somebody behind, and less for a driver who lurks. -/
private def pace (lead : Float) (s : Seat) (r : Racer) : Float :=
  let gap := lead-r.goal
  let help := 1+x.g.help*max 0 (min 1 (gap/max 1 x.g.far))
  help*(if 0 < r.slow && r.sure ≤ 0 then r.part else 1)*(if 0 < s.lurk && gap < s.lurk && r.goal < x.full-x.c.main.length then 0.8 else 1)

/-- Drive for one tick. -/
private def drive (traps : List (Float × Float × Float)) (lead : Float) (i : Nat) (s : Seat) (r : Racer) : Racer :=
  let dt := x.tick
  let road := x.roads[r.way]?.getD x.c.main
  let plan := (x.plans[i]?.getD #[])[r.way]?.getD default
  let ride := s.vehicle.step x.g.world road r.ride (s.driver.wheel s.vehicle road plan r.ride r.slip (x.dodge traps s r)) (x.pace lead s r)
  {r with ride, slow := max 0 (r.slow-dt), sure := max 0 (r.sure-dt), wait := max 0 (r.wait-dt)}

/-- Take items from the boxes, use the pads and hit the traps between the places `before` and `after`. -/
private def pass (now before after : Float) (s : Seat) (r : Racer) (p : Progress) : Racer × Progress := Id.run do
  let ride := r.ride
  let mut r := r
  let mut p := p
  for b in x.c.boxes do
    if x.c.meets before after b && r.item.isNone && ride.air ≤ 0 then
      let (t,dice) := p.dice.roll (x.g.items.map fun x => x.weights.getD r.place 0).sum
      p := {p with dice}
      r := {r with item := draw x.g.items r.place t, wait := s.driver.react+x.g.roll}
  for b in x.c.pads do
    if x.c.meets before after b && r.way == 0 && ride.d.abs < 3 then r := {r with ride := {r.ride with boost := max r.ride.boost x.g.pad}}
  if r.way == 0 && ride.air ≤ 0 then
    for (ts,td,born) in p.traps do
      if x.c.meets (before-0.5) (after+0.5) ts && (td-ride.d).abs < x.g.trapWidth/2 && born+1 < now then
        p := {p with traps := p.traps.filter fun x => x != (ts,td,born)}
        r := r.hit x.g
  return (r,p)

/-- Use the item, if the rule of the driver for it holds. `after` is the present place on the main road. -/
private def spend (now after : Float) (r : Racer) (p : Progress) : Racer × Progress :=
  match r.item with
  | none => (r,p)
  | some item =>
  if !(r.wait ≤ 0 && r.ride.out ≤ 0 && r.ride.air ≤ 0) then (r,p) else
  let spent := {r with item := none, used := r.used+1}
  match item.effect with
  | .boost t =>
    let road := x.roads[r.way]?.getD x.c.main
    let near := r.way == 0 && x.c.ways.any fun w => r.ride.s < w.fork-14 && w.fork-150 < r.ride.s
    (if !near && road.left r.ride.s == 0 && road.left (r.ride.s+25) == 0 && r.ride.boost ≤ 0 then {spent with ride := {r.ride with boost := t}} else r,p)
  | .sure t => ({spent with sure := t, ride := {r.ride with boost := t}},p)
  | .trap =>
    if r.way == 0 && p.racers.any fun o => 0 < r.goal-o.goal && r.goal-o.goal < 25 then (spent,{p with traps := (x.c.wrap (after-2),r.ride.d,now) :: p.traps}) else (r,p)
  | .shot speed warning reach =>
    match (List.range p.racers.size).find? fun j => let o := p.racers[j]?.getD default; o.place+1 == r.place && o.finish.isNone with
    | none => (r,p)
    | some j =>
      let o := p.racers[j]?.getD default
      let gap := o.goal-r.goal
      if gap < reach then (spent,{p with shots := (j,max warning (max 0 gap/max 1 (speed-o.ride.v))) :: p.shots}) else (r,p)
  | .shield => (r,p)
  | .slow t part =>
    let mine := r.goal
    (spent,{p with racers := p.racers.map fun o => if o.goal ≤ mine || 0 < o.sure then o
      else if (o.item.map (·.effect)) == some .shield then {o with item := none, blocked := o.blocked+1} else {o with slow := t, part}})

/-- Count the rounds, the time without control and the finish. A round ends on the main road only, so nobody can win a round on a way. -/
private def count (now : Float) (r : Racer) : Racer :=
  let size := x.c.main.length
  let r := if r.way == 0 && size ≤ r.ride.s then {r with round := r.round+1, ride := {r.ride with s := r.ride.s-size}} else r
  let goal := (r.round.real-1)*size+x.c.along r.way r.ride.s
  {r with
    goal, helpless := if 0 < r.ride.out then r.helpless+x.tick else if 0 < r.ride.safe then r.helpless else 0
    finish := if x.full ≤ goal then some (now+x.tick-(goal-x.full)/max 1 r.ride.v) else r.finish}

/-- One tick of the driver `i`. With `slips` the driver makes new errors. -/
private def turn (now lead : Float) (slips : Bool) (i : Nat) (p : Progress) : Progress :=
  let r := p.racers[i]?.getD default
  if r.finish.isSome then p else
  match x.seats[i]? with
  | none => p
  | some s =>
  let (r,p) := if slips then let (slip,dice) := s.driver.slip p.dice; ({r with slip},{p with dice}) else (r,p)
  let r := if r.way == 0 then x.branch s r else x.rejoin r
  let before := x.c.along r.way r.ride.s
  let r := x.drive p.traps lead i s r
  let after := x.c.along r.way r.ride.s
  let (r,p) := x.pass now before after s r p
  let (r,p) := x.spend now after r p
  let r := x.count now r
  {p with racers := p.racers.set! i r,helpless := max p.helpless r.helpless}

end Track

/-- One race. Two vehicles start in each row, and the seats give the order of the start. The race stops after `time` seconds, and a driver without a finish has no time.

The drivers use a boost on a straight road, keep it for a fork that is less than 150 meters ahead, and take a way with a boost. A driver who is not careful takes each way. They drop a trap if somebody is less than 25 meters behind. All other items go off at once. -/
def race (g : Rules) (c : Course) (seats : Array Seat) (seed : Nat) (time : Float := 300) : Heat := Id.run do
  let dt := g.world.tick
  let beat := max 1 (1/dt).round.toUInt64.toNat
  let ways := Array.range (c.ways.size+1)
  let x : Track := {g,c,seats,roads := ways.map c.lane,plans := seats.map fun s => ways.map fun w => s.vehicle.guide g.world (c.lane w) (c.line w) s.driver.share}
  let mut p : Progress := {racers := x.grid,dice := Lab.Dice.ofSeed seed}
  for tick in List.range (time/dt).toUInt64.toNat do
    let now := tick.real*dt
    -- Places change four times in a second.
    if tick%(max 1 (beat/4)) == 0 then p := Track.rank now p
    let lead := p.racers.foldl (fun m r => max m r.goal) (-1e9)
    p := x.shoot p
    for i in [0:seats.size] do p := x.turn now lead (tick%beat == 0) i p
    let (racers,more) := shoulder c seats p.racers
    let laps := if p.laps.length < c.laps && racers.any (fun r => (p.laps.length+1).real*c.main.length ≤ r.goal) then p.laps ++ [placesOf racers] else p.laps
    p := {p with racers,laps,bumps := p.bumps+more}
    if p.racers.all (·.finish.isSome) then break
  let all := p.racers.toList
  return {times := all.map (·.finish), laps := p.laps, hits := all.map (·.hits), falls := all.map (·.ride.falls), used := all.map (·.used), blocked := (all.map (·.blocked)).sum
          passes := p.passes, bumps := p.bumps, helpless := p.helpless}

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

/-- Race `runs` times, each time on the next course. The seats get a random start order in each race, so the start place does not follow the driver. The same `first` gives the same start orders and the same seeds, so two versions of the rules can be compared race by race. -/
def races (g : Rules) (courses : Array Course) (seats : Array Seat) (runs : Nat) (first : Nat := 0) : List Record :=
  if courses.isEmpty then [] else Lab.sweep runs fun k =>
    let (seats,d) := (Lab.Dice.ofSeed (first+k+500000)).shuffle seats
    let c := courses[k%courses.size]?.getD default
    {course := c.name, seats, heat := race g c seats (d.roll 1000000).1}

/-- The label and the place of each seat, for the checks in `Gamelib.Verification.Balance.Field`. -/
def table {A : Type} (l : List Record) (label : Seat → A) : List (Lab.Table A) := l.map fun r => (r.seats.toList.map label).zip r.heat.places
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
