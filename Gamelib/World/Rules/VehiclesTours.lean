import Gamelib.World.Rules.VehiclesSpace

/-! Plans for trips through space: the best days for a start, trips with full turns on the way, and tours with passes by other planets.

A `Port` of the plan is a body with its path around the sun of the trip. `portOf` reads it from the world, and a path can also be a function of the caller. Times are seconds, speeds m/s, and the
whole change of the speed is the price. Each price counts burns low over a planet, where they are worth more.

Limits: for the flight around the sun each planet is a point, and a pass takes no time. The searches look at a grid of times and then between the best neighbors, so they can miss a narrow window. -/

namespace Gamelib.World.Rules.Vehicles
open Blockout (Vec)

/-- A body of a trip. `path` gives its place and its velocity against the sun at a second. `park` is the radius of the circle on which a ship waits there, and `floor` the least radius of a pass. -/
structure Port where
  path : Float → Vec × Vec
  mu : Float
  park : Float
  floor : Float

/-- A planet of the world as a port. It moves around `sun` by free flight, and the second zero is now. Ships wait `height` meters over the ground. -/
def portOf (w : World) (sun planet : Id) (height : Float) : Option Port := do
  let s ← w.thing? sun
  let t ← w.thing? planet
  let r := t.base "radius" + height
  some {path := fun time => coast (s.base "mu") (t.at_ - s.at_) (t.velocity - s.velocity) time,mu := t.base "mu",park := r,floor := r}

/-- A free flight from one port to another one. `out` and `arrive` are the velocities against the ports far away from them, and `first` and `second` are the burns. -/
structure Voyage where
  depart : Float
  time : Float
  out : Vec
  arrive : Vec
  first : Float
  second : Float
  deriving Repr, Inhabited
def Voyage.cost (v : Voyage) : Float := v.first + v.second

/-- All flights with exactly `turns` full turns around the sun, whose pull is `mu`. -/
def voyages (mu : Float) (a b : Port) (depart time : Float) (turns : Nat := 0) : List Voyage :=
  let ((p,u),(q,v)) := (a.path depart,b.path (depart + time))
  (lamberts mu p q time turns (p.cross u)).map fun (x,y) =>
    let (out,arrive) := (x - u,y - v)
    {depart,time,out,arrive,first := leaving a.mu a.park out.length,second := leaving b.mu b.park arrive.length}

private def cheaper (l : Option Voyage) (r : List Voyage) : Option Voyage := r.foldl (fun m v => if m.all (v.cost < ·.cost) then some v else m) l

/-- The seconds of a flight on half of an ellipse between both paths. -/
def usual (mu : Float) (a b : Port) (depart : Float) : Float :=
  let semi (x : Port) : Float := let (p,v) := x.path depart; 1/(2/p.length - v.dot v/mu)
  orbitPeriod mu ((semi a + semi b)/2)/2

/-- The cheapest flight of one day, with up to `turns` full turns around the sun. -/
def bestVoyage (mu : Float) (a b : Port) (depart : Float) (turns : Nat := 0) (tries : Nat := 16) : Option Voyage := Id.run do
  let u := usual mu a b depart
  let mut best := none
  for n in [0:turns+1] do
    let count := tries*(n+1)
    let mut gap := (1.5*u + 2*n.real*u)/(max 1 (count-1)).real
    let mut found := (List.range count).foldl (fun m k => cheaper m (voyages mu a b depart (0.5*u + gap*k.real) n)) none
    for _ in [0:14] do
      gap := gap*0.6
      if let some v := found then found := cheaper (cheaper found (voyages mu a b depart (v.time - gap) n)) (voyages mu a b depart (v.time + gap) n)
    best := cheaper best found.toList
  return best

/-- The launch windows from one second to another one: the days on which a flight is cheaper than on the days before and after it, up to the cost `budget`. Two cheap days belong to one window if the
cost between them rises by less than the part `dip`. The first and the last day are no window. -/
def windows (mu : Float) (a b : Port) (budget from_ until_ step : Float) (turns : Nat := 0) (dip : Float := 0.05) : List Voyage := Id.run do
  let count := ((until_ - from_)/step).toUInt64.toNat
  let days := (Array.range (count+1)).map fun k => bestVoyage mu a b (from_ + step*k.real) turns
  let cost (k : Nat) : Float := match days[k]? with | some (some v) => v.cost | _ => 1e300
  let mut out : List Voyage := []
  let mut peak : Float := 0
  for k in [1:count] do
    let c := cost k
    if let some (some v) := days[k]? then
      if c < cost (k-1) && c ≤ cost (k+1) then
        match out with
        | u :: l => if max c u.cost*(1 + dip) < peak then (out,peak) := (v :: out,0) else if c < u.cost then (out,peak) := (v :: l,0)
        | [] => (out,peak) := ([v],0)
    peak := max peak c
  return out.reverse.filter (·.cost ≤ budget)

/-! ## Tours -/

/-- A pass by a port on the way. `low` is the least distance from its middle, `burn` the change of the speed there, and `late` the burn for the part of the turn that the port cannot give. -/
structure SwingBy where
  time : Float
  low : Float
  burn : Float
  late : Float
  deriving Repr, Inhabited

/-- Half of the angle in radians by which a body turns a ship with the speed `far` far away. -/
def bending (mu low far : Float) : Float := (1/(1 + low*far*far/mu)).asin

/-- The cheapest pass between two velocities against a port. -/
def swingBy (p : Port) (time : Float) (arrive out : Vec) : SwingBy := Id.run do
  let (a,b) := (arrive.length,out.length)
  let angle := (bound (-1) 1 (arrive.unit.dot out.unit)).acos
  let turn (r : Float) : Float := bending p.mu r a + bending p.mu r b
  let mut low := p.floor
  let mut high := p.floor
  if angle < turn low then
    for _ in [0:60] do
      if turn high ≤ angle then break
      high := high*2
    for _ in [0:50] do
      let r := (low + high)/2
      if angle < turn r then low := r else high := r
  return {time,low,burn := ((a*a + 2*p.mu/low).sqrt - (b*b + 2*p.mu/low).sqrt).abs,late := 2*b*(max 0 (angle - turn low)/2).sin}

/-- A trip with passes on the way. -/
structure Tour where
  legs : List Voyage
  passes : List SwingBy
  deriving Repr, Inhabited
def Tour.cost (t : Tour) : Float := t.passes.foldl (fun n p => n + p.burn + p.late) ((t.legs.head?.map (·.first)).getD 0 + (t.legs.getLast?.map (·.second)).getD 0)
def Tour.time (t : Tour) : Float := t.legs.foldl (fun n v => n + v.time) 0

/-- The tour through the ports with these seconds for each flight. -/
def tourOf (mu : Float) (ports : List Port) (depart : Float) (times : List Float) : Option Tour := do
  guard (2 ≤ ports.length && times.length + 1 == ports.length)
  let (_,legs) ← ((ports.zip (ports.drop 1)).zip times).foldlM (init := (depart,([] : List Voyage))) fun (now,l) ((a,b),time) => do
    let v ← (voyages mu a b now time).head?
    some (now + time,v :: l)
  let legs := legs.reverse
  some {legs,passes := ((legs.zip (legs.drop 1)).zip (ports.drop 1)).map fun ((x,y),p) => swingBy p y.depart x.arrive y.out}

/-- The cheapest tour of one day. It tries `tries` times for each flight and goes downhill from the best `starts` ones. The work grows with `tries` to the power of the number of flights. -/
def bestTour (mu : Float) (ports : List Port) (depart : Float) (tries : Nat := 12) (starts : Nat := 4) : Option Tour := Id.run do
  let usual := (ports.zip (ports.drop 1)).map fun (a,b) => usual mu a b depart
  let gap := 1.2/(max 1 (tries-1)).real
  let grid := usual.foldr (init := [[]]) fun u l => (List.range tries).flatMap fun k => l.map fun x => u*(0.33 + gap*k.real) :: x
  let sorted := (grid.filterMap fun x => tourOf mu ports depart x).toArray.qsort fun x y => x.cost < y.cost
  let mut best : Option Tour := none
  for t in sorted.toList.take (max 1 starts) do
    let mut t := t
    let mut step := gap/2
    for _ in [0:40] do
      let mut moved := false
      for i in [0:usual.length] do
        for side in [step,-step] do
          if let some u := tourOf mu ports depart ((t.legs.map (·.time)).modify i (· + side*(usual[i]?.getD 0))) then
            if u.cost < t.cost then
              t := u
              moved := true
      unless moved do step := step/2
    if best.all (t.cost < ·.cost) then best := some t
  return best

/-- All lists of ports from `a` to `b` with up to `most` of the others between them, and never the same one twice in a row. The direct way comes first. Names stand for the ports. -/
def waysBetween (others : List String) (a b : String) : Nat → List (List String)
  | most => (go most).eraseDups.map (· ++ [b])
where
  go : Nat → List (List String)
    | 0 => [[a]]
    | n+1 => [a] :: (go n).flatMap fun l => (others.filter fun k => k != b && l.getLast? != some k).map fun k => l ++ [k]

end Gamelib.World.Rules.Vehicles
