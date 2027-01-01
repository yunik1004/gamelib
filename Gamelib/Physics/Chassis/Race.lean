import Gamelib.Physics.Chassis.Driver
import Gamelib.Verification.Balance.Sample

/-! A race of cars on real tires: grid, slipstream, passes, contacts, pit stops, rain, flags and penalties. All cars drive each meter with `Rig.step`.

A race runs in ticks. In each tick, first the flags and the weather change, then all cars move in the order of the seats with the picture of the last decision, and then cars that touch push each
other. Ten times in a second each driver decides again: follow, pass, give way or stop. `Seat.call` decides about stops,
so a caller can test each strategy. The same seed gives the same race.

Limits: a car in the pits is a clock and not a body, so nobody waits for a free box. Two cars touch as boxes along the road, and a contact changes speeds but does not spin a car by itself. A
driver looks at one car ahead and one beside. There are no teams, no radio and no jump start. -/

namespace Gamelib.Chassis

/-- A stop in the pits: the number of the tires in `Rules.tires`, and the fuel to add in kilograms. -/
structure Stop where
  tire : Nat
  fuel : Float := 0
  deriving Repr, BEq, Inhabited

/-- What the crew knows when the car comes near the pits. `lap` is the round that ends now, from one on. `age` counts the rounds of the tires, `wear` is the wear of the worst one, and `burn` the
fuel of the last round. `water` is the mean water on the line and `rain` the rain per second. `harm` is the damage, `slow` tells
that the whole course is under a yellow flag, and `ahead` and `behind` are the gaps in seconds. -/
structure Call where
  lap : Nat
  laps : Nat
  tire : Nat
  age : Nat
  wear : Float
  fuel : Float
  burn : Float
  water : Float
  rain : Float
  harm : Float
  slow : Bool
  ahead : Float
  behind : Float
  stops : Nat
  kinds : List Nat
  deriving Repr, Inhabited

/-- A plan: the first tires, the fuel at the start and stops after fixed rounds. With `wet` and `dry` the crew changes to the tires `rain` when the water on the line rises above `wet`, and back
to the tires of the plan below `dry` if it does not rain. It also stops for damage above `harm`, for a wear above `worn` and for fuel that does not last for the next round. -/
structure Plan where
  tire : Nat := 0
  fuel : Float := 30
  stops : List (Nat × Stop) := []
  rain : Nat := 99
  wet : Float := 0.3
  dry : Float := 0.15
  harm : Float := 0.6
  worn : Float := 1.1
  deriving Repr, BEq, Inhabited

/-- The stop that a plan asks for. In the last round nobody stops. -/
def Plan.call (p : Plan) (c : Call) : Option Stop :=
  if c.laps ≤ c.lap then none else
  let last := ((p.stops.filter (·.1 ≤ c.lap)).getLast?.map (·.2.tire)).getD p.tire
  let need := max 0 ((c.laps-c.lap).real*c.burn*1.05+0.5-c.fuel)
  if p.rain < 99 && c.tire != p.rain && p.wet < c.water then some {tire := p.rain}
  else if c.tire == p.rain && c.water < p.dry && c.rain ≤ 0 then some {tire := last}
  else match p.stops.find? (·.1 == c.lap) with
    | some (_,s) => some (if c.tire == p.rain && p.dry ≤ c.water then {s with tire := p.rain} else s)
    | none => if p.harm < c.harm || p.worn < c.wear then some {tire := if c.tire == p.rain then p.rain else last} else if c.fuel < 1.1*c.burn && 0 < need then some {tire := c.tire, fuel := need}
      else none

/-- The rules of a race. `tires` lists all compounds. New tires take `change` seconds, a kilogram of fuel takes `pour` seconds, and full damage takes `repair` seconds. Tires and fuel go on at the
same time, and the repair comes after them. `calm` is the fixed loss of the stop.

`rain` lists the seconds from which it rains with a rate, in water per second. The sun takes the part `sun` of the water in each second, and each car the part `sweep` of the cell below it.

A driver who has all wheels off the road for `free` seconds gets a warning. Each group of `warnings` warnings costs `fine` seconds at the end, and so does a hit from behind faster than `rude`
m/s after the first five seconds of the race. The whole course goes yellow for `yellow` seconds when helpers must work, and then nobody drives faster than `crawl` m/s or passes.
`kinds` is the least number of different dry tires, and each missing one costs `short` seconds. `rainTires` lists the tires that free a driver from this rule. -/
structure Rules where
  laps : Nat := 10
  tick : Float := 0.01
  tires : Array Compound
  change : Float := 4
  pour : Float := 0.4
  repair : Float := 20
  calm : Float := 2
  water : Float := 0
  rain : List (Float × Float) := []
  sun : Float := 0.004
  sweep : Float := 0.02
  air : Float := 22
  free : Float := 0.4
  warnings : Nat := 3
  fine : Float := 5
  rude : Float := 6
  yellow : Float := 20
  crawl : Float := 22
  kinds : Nat := 1
  short : Float := 30
  rainTires : List Nat := []
  /-- The part of the corner speed that a driver has beside the line. -/
  dirty : Float := 0.98
  /-- The meters of radius that a bend loses for each meter beside the line. -/
  away : Float := 2.5
  /-- The part of the speed that a driver gives up after each warning, up to ten of them. -/
  care : Float := 0.004
  deriving Repr, Inhabited

/-- Somebody in a race. `call` replaces the stops of the plan, and `change` the seconds for new tires in the rules. `id` is only a name for the caller. -/
structure Seat where
  id : Nat := 0
  car : Car
  aids : Aids := {}
  driver : Driver
  plan : Plan := {}
  call : Option (Call → Option Stop) := none
  change : Option Float := none
  deriving Inhabited

/-- One car in a race. `pit` is the rest of the time in the pits. `fines` are the seconds of the penalties. `beside` is the side of a pass, and `whom` the car that the driver passes. `touched` is
the time of the last contact. `yellow` and `blue` count the seconds since the driver could first see the present yellow flag and the faster car behind. -/
structure Racer where
  ride : Track.Ride := {}
  tire : Nat := 0
  age : Nat := 0
  kinds : List Nat := []
  pit : Float := 0
  stops : Nat := 0
  slip : Driver.Slip := {}
  wish : Driver.Wish := {}
  tow : Float := 1
  wake : Float := 1
  grip : Float := 1
  whom : Option Nat := none
  beside : Float := 0
  warned : Nat := 0
  wide : Float := 0
  fines : Float := 0
  start : Float := 0
  laps : Array Float := #[]
  burn : Float := 2
  tank : Float := 0
  cell : Nat := 0
  finish : Option Float := none
  out : Bool := false
  bumps : Nat := 0
  touched : Float := -9
  passes : Nat := 0
  yellow : Float := 0
  blue : Float := 0
  deriving Inhabited

/-- The meters since the start line, for the order. -/
@[inline] def Racer.way (t : Track) (r : Racer) : Float := r.ride.round.real*t.length+r.ride.s

/-- A picture of one car in a race: its round, its place on the road, its speed, the car that it tries to pass and whether it is in the pits or out. -/
structure Frame where
  round : Nat
  s : Float
  d : Float
  u : Float
  whom : Option Nat
  away : Bool
  deriving Repr, Inhabited

/-- The result of a race. All arrays have the order of the seats. `places` starts with zero for the winner. A car with fewer rounds stands behind all cars with more. `times` holds the seconds
with the penalties, and `rounds` the seconds of each round. `leads` holds the leader at the end of each round. -/
structure Result where
  places : Array Nat
  times : Array Float
  rounds : Array (Array Float)
  out : Array Bool
  stops : Array Nat
  fines : Array Float
  passes : Array Nat
  bumps : Array Nat
  rescues : Array Nat
  leads : Array Nat
  yellows : Nat
  wear : Array Float
  /-- The damage and the kilograms of fuel at the end. They tell why a car is out: a damage of one or an empty tank. -/
  harm : Array Float
  fuel : Array Float
  film : Array (Array Frame)
  deriving Repr, Inhabited

/-- What stays the same: the course, the rules and for each seat one rig and one plan of the speed for each compound. -/
private structure Field where
  t : Track
  g : Rules
  seats : Array Seat
  rigs : Array (Array Rig)
  paces : Array (Array Track.Pace)

namespace Field
variable (f : @& Field)

private def rig (i tire : Nat) : Rig := (f.rigs[i]?.getD #[])[tire]?.getD default
private def pace (i tire : Nat) : Track.Pace := (f.paces[i]?.getD #[])[tire]?.getD default

/-- The rain at a time. -/
private def rainAt (now : Float) : Float := f.g.rain.foldl (fun r (s,x) => if s ≤ now then x else r) 0

/-- The way to the next car on the road, positive ahead. -/
private def gap (a b : Racer) : Float :=
  let d := b.ride.s-a.ride.s
  let l := f.t.length
  if l/2 < d then d-l else if d < -(l/2) then d+l else d

/-- One decision of a driver: whom to follow or to pass, and how much help the air gives. -/
private def decide (l : Array Racer) (slow : Bool) (yellow : Nat → Bool) (i : Nat) (r : Racer) : Racer := Id.run do
  let t := f.t
  let some seat := f.seats[i]? | return r
  let u := r.ride.car.u
  let mut near := 1e9
  let mut who : Option Nat := none
  let mut lapped := false
  let mut tow := 0.0
  let mut side := 0.0
  let mut close := 1e9
  for j in [0:l.size] do
    if j != i then if let some o := l[j]? then
      if !(o.out || 0 < o.pit || o.finish.isSome) then
        let d := f.gap r o
        if 0 < d && d < 80 then
          let off := (o.ride.d-r.ride.d).abs
          tow := max tow (max 0 (1-off/2.5)/(1+d/seat.car.aero.reach))
          if d < near then
            near := d
            who := some j
        if d.abs < seat.car.length+1.5 && d.abs < close then
          close := d.abs
          side := o.ride.d
        if d < 0 && -30 < d && r.ride.round+1 ≤ o.ride.round && Racer.way t r+t.length*0.7 < Racer.way t o then lapped := true
  let half := t.read t.width r.ride.s/2-seat.car.width/2-0.2
  -- Is a third car on the way at the side `d`?
  let taken (d : Float) (but : Nat) : Bool := (List.range l.size).any fun k => k != i && k != but && match l[k]? with
    | some o => !(o.out || 0 < o.pit || o.finish.isSome) && (o.ride.d-d).abs < seat.car.width+0.2 && (let g := f.gap r o; -6 < g && g < near+6)
    | none => false
  let line := t.read t.line r.ride.s*seat.driver.share
  let wide := seat.car.width+0.9
  -- Beside the line, a driver keeps more room to the edge.
  let near_ := max 0 (half-0.7)
  let keep (d : Float) : Float := max (-near_) (min near_ d)
  let mut wish : Driver.Wish := {}
  let mut whom := none
  let mut beside := 0.0
  -- The driver answers a flag after the time `react`, and goes on as soon as it is gone.
  let shown := slow || yellow i
  let flag := shown && seat.driver.react ≤ r.yellow
  let lapped' := lapped && seat.driver.react ≤ r.blue
  let r := {r with yellow := if shown then r.yellow+0.1 else 0, blue := if lapped then r.blue+0.1 else 0}
  if flag && slow then wish := {wish with limit := f.g.crawl}
  else if flag then wish := {wish with part := 0.8}
  if let some j := who then
    let o := l[j]?.getD default
    let v := o.ride.car.u
    let body := (seat.car.length+(f.seats[j]?.elim 4 (·.car.length)))/2
    let time := (near-body)/max 5 u
    -- Pull out on a straight, behind a slower car or right behind another one. Keep the side of the pass until it is over.
    -- A pass must begin before the brake zone, because the way beside the line needs a lower speed.
    let plan := f.pace i r.tire
    let straight := (t.read t.curl (t.fit (r.ride.s+0.6*u))).abs < 0.006 && u < 0.95*t.read plan.most (t.fit (r.ride.s+0.8*u))
    if !flag && (if r.whom == some j then time < seat.driver.bold+0.2 && v < u+3 && (straight || near < 1.4*body) else straight && 12 < u && time < seat.driver.bold && (v+1 < u || time < 0.35)) then
      -- The inner side of the next corner is the better one.
      let ahead := t.fit (r.ride.s+min 200 (2.5*u))
      let turn := t.read t.curl ahead
      let room (s : Float) : Float := half-s*o.ride.d
      let first := if turn.abs < 0.002 then (if o.ride.d < 0 then 1 else -1) else if 0 < turn then 1 else -1
      let s := if r.whom == some j && r.beside != 0 then r.beside else if wide-0.6 < room first then first else -first
      if wide-0.6 < room s && !taken (o.ride.d+s*wide) j then
        whom := some j
        beside := s
        wish := {wish with aside := keep (o.ride.d+s*wide)-line, part := wish.part*f.g.dirty}
  -- Behind each car on the same way, take its speed before the gap is gone.
  for j in [0:l.size] do
    if j != i then if let some o := l[j]? then
      if !(o.out || 0 < o.pit || o.finish.isSome) && (o.ride.d-r.ride.d).abs < wide-0.6 then
        let body := (seat.car.length+(f.seats[j]?.elim 4 (·.car.length)))/2
        let d := f.gap r o
        if 0.7*body < d && d < 200 then
          let v := o.ride.car.u
          let free := d-body-0.8-seat.driver.room*u
          -- With this speed the car can still stop behind the other one, if both brake alike.
          wish := {wish with limit := min wish.limit (max 2 (max 0 (v*v+12*free)).sqrt)}
  if close < 1e8 then
    -- Somebody is beside: leave one width.
    let s := if side < r.ride.d then 1 else -1
    let goal := keep (side+s*wide)
    if (line+wish.aside-side)*s < wide then wish := {wish with aside := goal-line, part := min wish.part f.g.dirty}
  if lapped' && !flag then wish := {wish with aside := keep (if line < 0 then line+2.5 else line-2.5)-line, part := wish.part*0.93}
  -- A car that leaves the pits keeps to the right until it is nearly as fast as the others.
  let plan := f.pace i r.tire
  if 0 < r.stops && r.age == 0 && t.land.pit.leave ≤ r.ride.s && r.ride.s < t.land.pit.leave+400 && u < 0.75*t.read plan.flow r.ride.s then wish := {wish with aside := -(max 0 half)-line}
  -- Nobody jumps to the side: the aim moves at most three meters in a second, and half of that in a bend.
  let old := r.wish.aside
  let most := if (t.read t.curl r.ride.s).abs < 0.006 then 0.3 else 0.15
  let aside := max (old-most) (min (old+most) wish.aside)
  -- Far from the line the bends are tighter. The tightest one of the next three seconds counts.
  let tight := (List.range 7).foldl (fun a k => max a (t.read t.curl (t.fit (r.ride.s+0.5*k.real*u))).abs) 0
  wish := {wish with aside, part := wish.part*(1-min 0.4 (f.g.away*aside.abs*tight)).sqrt*(1-f.g.care*(min 10 r.warned).real)}
  let aero := seat.car.aero
  return {r with wish, whom, beside, tow := 1-aero.tow*tow, wake := 1-aero.wake*tow}

/-- Ask the crew about a stop, and start it. -/
private def enter (l : Array Racer) (w : Track.Water) (now : Float) (slow : Bool) (i : Nat) (r : Racer) : Racer := Id.run do
  let some seat := f.seats[i]? | return r
  let t := f.t
  let wheels := r.ride.car.wheels
  let me := Racer.way t r
  let mut ahead := 1e9
  let mut behind := 1e9
  for j in [0:l.size] do
    if j != i then if let some o := l[j]? then
      let d := (Racer.way t o-me)/max 10 r.ride.car.u
      if 0 < d then ahead := min ahead d else behind := min behind (-d)
  let c : Call := {lap := r.ride.round, laps := f.g.laps, tire := r.tire, age := r.age+1, fuel := r.ride.car.fuel, burn := r.burn
                   wear := max (max wheels.fl.wear wheels.fr.wear) (max wheels.rl.wear wheels.rr.wear)
                   water := t.onLine w, rain := f.rainAt now, harm := max r.ride.car.skin r.ride.car.arms, slow, ahead, behind, stops := r.stops, kinds := r.kinds}
  match (seat.call.getD seat.plan.call) c with
  | none => return r
  | some s =>
    let y := r.ride.car
    let fuel := min s.fuel (seat.car.tank-y.fuel)
    let work := f.g.calm+max (seat.change.getD f.g.change) (fuel*f.g.pour)+f.g.repair*max y.skin y.arms
    let z := (f.rig i s.tire).still t.land.pit.speed (y.fuel+fuel) 60
    let brakes (a : Wheel) (b : Wheel) : Wheel := {a with brake := 0.5*b.brake+50}
    let z := {z with wheels := ⟨brakes z.wheels.fl y.wheels.fl,brakes z.wheels.fr y.wheels.fr,brakes z.wheels.rl y.wheels.rl,brakes z.wheels.rr y.wheels.rr⟩, time := y.time}
    return {r with pit := (t.land.pit.enter+t.land.pit.leave)/t.land.pit.speed+work, tire := s.tire, age := 0, stops := r.stops+1, kinds := if r.kinds.contains s.tire then r.kinds else r.kinds ++
      [s.tire]
                   tank := r.tank+fuel, ride := {r.ride with car := z, stuck := 0, turn := 0, d := -(t.read t.width 0/2)}, whom := none, beside := 0,
                     wish := {aside := -(t.read t.width t.land.pit.leave/2)-t.read t.line t.land.pit.leave}}

/-- One round ends at the line. -/
private def crossed (now : Float) (over : Bool) (r : Racer) : Racer :=
  let dt := f.g.tick
  let at_ := now+dt-r.ride.s/max 1 r.ride.car.u
  let laps := if r.ride.round ≤ 1 then r.laps else r.laps.push (at_-r.start)
  let burn := if r.ride.round ≤ 1 then r.burn else max 0.1 (r.tank-r.ride.car.fuel)
  {r with laps, start := at_, age := if 0 < r.pit then r.age else r.age+1, burn, tank := r.ride.car.fuel, finish := if f.g.laps < r.ride.round || (over && 1 < r.ride.round) then some at_ else none}

/-- Move one car for one tick. -/
private def move (l : Array Racer) (w : Track.Water) (now : Float) (over slow : Bool) (i : Nat) (r : Racer) : Racer :=
  let t := f.t
  let dt := f.g.tick
  let before := r.ride.round
  let pit := t.land.pit
  let r :=
    if 0 < r.pit then
      -- The car moves evenly from the entry to the exit, and the way out is free after the whole time.
      let left := if t.length/2 < r.ride.s then t.length-r.ride.s+pit.leave else pit.leave-r.ride.s
      let s := r.ride.s+left*min 1 (dt/r.pit)
      let (s,round) := if t.length ≤ s then (s-t.length,r.ride.round+1) else (s,r.ride.round)
      {r with pit := max 0 (r.pit-dt), ride := {r.ride with s, round}}
    else
      let g := f.rig i r.tire
      let s := r.ride.s
      let seat := f.seats[i]?.getD default
      let ride := t.rescue g (t.move g dt w r.ride (seat.driver.act t g (f.pace i r.tire) r.ride r.slip r.grip r.wish) r.tow r.wake f.g.air)
      let r := {r with ride}
      let door := t.length-pit.enter
      if s < door && door ≤ ride.s && 1 ≤ ride.round then f.enter l w now slow i r else r
  if before < r.ride.round then f.crossed now over r else r

/-- The damage of one tick of a contact. The first tick counts the speed difference `close` above 1.5 m/s, and a contact that lasts or only touches the sides rubs. -/
def _root_.Gamelib.Chassis.blow (fresh side : Bool) (close : Float) : Float := if !fresh || side then 0.0002 else max 0.0002 ((close.abs-1.5)*0.015)

/-- Cars that touch push each other to the side, and the one behind loses speed to the one ahead. The blow damages both once, with the difference of the speeds, and each later tick of the same
contact only rubs. The next blow needs half a second without a touch of one of both cars. In `bumps`, touches within one second count as one contact. -/
private def touch (now : Float) (l : Array Racer) : Array Racer := Id.run do
  let mut l := l
  for i in [0:l.size] do for j in [0:i] do
    let (a,b) := (l[i]?.getD default,l[j]?.getD default)
    if a.out || b.out || 0 < a.pit || 0 < b.pit || a.finish.isSome || b.finish.isSome then continue
    let d := f.gap a b
    if 6 < d.abs then continue
    let (x,y) := ((f.seats[i]?.getD default).car,(f.seats[j]?.getD default).car)
    let (long,wide) := ((x.length+y.length)/2,(x.width+y.width)/2)
    let off := a.ride.d-b.ride.d
    if d.abs < long && off.abs < wide then
      -- The car behind is the first one of the pair from here on.
      let (p,q,i,j,x,y) := if 0 ≤ d then (a,b,i,j,x,y) else (b,a,j,i,y,x)
      let off := p.ride.d-q.ride.d
      let s := if off < 0 then -1 else 1
      let (in_,back) := (wide-off.abs,long-d.abs)
      let close := p.ride.car.u-q.ride.car.u
      -- The blow counts once for each contact. After it, the cars only rub.
      let fresh := p.touched+0.5 < now || q.touched+0.5 < now
      let hurt := blow fresh (in_ < 0.5 && back > in_) close
      let bump (r : Racer) (du dd : Float) : Racer :=
        let car := {r.ride.car with u := r.ride.car.u+du, skin := min 1 (r.ride.car.skin+hurt), arms := min 1 (r.ride.car.arms+0.4*hurt)}
        {r with bumps := if r.touched+1 < now then r.bumps+1 else r.bumps, touched := now, ride := {r.ride with d := r.ride.d+dd, car}}
      let share := y.mass/(x.mass+y.mass)
      let (du,dd) := if back < in_ || 0.9 < in_ then (if 0 < close then 1.2*close else 0,0.1*in_) else (0,0.5*in_)
      let rude := f.g.rude < close && in_ > 0.6 && 5 < now
      l := l.set! i {bump p (-du*share) (s*dd) with fines := p.fines+(if rude then f.g.fine else 0)}
      l := l.set! j (bump q (du*(1-share)) (-s*dd))
  return l
end Field

/-- Drive one race. The seats give the order of the grid. With `film` the result holds a picture of all cars for each so many tenths of a second. -/
def race (t : Track) (g : Rules) (seats : Array Seat) (seed : Nat := 1) (limit : Float := 3600) (film : Nat := 0) : Result := Id.run do
  let rigs := seats.map fun s => g.tires.map fun c => s.car.rig c s.aids
  let f : Field := {t, g, seats, rigs, paces := (rigs.zip seats).map fun (l,s) => l.map fun r => t.pace r s.plan.fuel}
  let n := seats.size
  let dt := g.tick
  let beat := (0.1/dt).round.toUInt64.toNat
  let mut dice := Lab.Dice.ofSeed seed
  let mut w := t.flood g.water
  let mut l : Array Racer := (Array.range n).map fun i =>
    let s := seats[i]?.getD default
    {ride := {s := t.length-8-8*i.real, d := if i%2 == 0 then 2 else -2, car := {(f.rig i s.plan.tire).still 0 s.plan.fuel 70 with turns := s.car.engine.idle*1.8*pi/30}}, tire := s.plan.tire,
      kinds := [s.plan.tire], tank := s.plan.fuel, start := 0}
  let mut order := Array.range n
  let mut leads := #[]
  let mut slow := 0.0
  let mut yellows := 0
  let sectors := 12
  let mut warn : Array Float := .replicate sectors 0
  let mut over := false
  let mut seen := #[]
  for tick in [0:(limit/dt).toUInt64.toNat] do
    let now := tick.real*dt
    if tick%beat == 0 then
      if slow > 0 then slow := slow-0.1
      warn := warn.map fun x => max 0 (x-0.1)
      if tick%(10*beat) == 0 then
        if g.water != 0 || !g.rain.isEmpty then w := Track.weather w (f.rainAt now) g.sun 1
      let sector (r : Racer) : Nat := (r.ride.s/t.length*sectors.real).toUInt64.toNat
      for i in [0:n] do
        let some r := l[i]? | continue
        if r.out || r.finish.isSome then continue
        let mut r := r
        if tick%(10*beat) == 0 then
          let (e,d) := (seats[i]?.getD default).driver.slip dice
          dice := d
          r := {r with slip := e}
        -- A car that stands still brings out a flag in its part of the course.
        if 1 < r.ride.stuck && 8 < now then warn := warn.modify (sector r) fun _ => 5
        let warned := warn
        r := f.decide l (0 < slow) (fun _ => 0 < (warned[(sector r+1)%sectors]?.getD 0) || 0 < (warned[sector r]?.getD 0)) i r
        r := {r with grip := t.feelGrip (f.rig i r.tire) (f.pace i r.tire) w r.ride r.wish.aside}
        let cell := t.cell r.ride.s r.ride.d
        if cell != r.cell then
          w := t.swept w r.ride.s r.ride.d g.sweep
          r := {r with cell}
        -- The limits of the road.
        if g.free < r.ride.wide-r.wide then
          let warned := r.warned+1
          r := {r with wide := r.ride.wide, warned, fines := if warned%g.warnings == 0 then r.fines+g.fine else r.fines}
        let car := r.ride.car
        if 1 ≤ car.skin || 1 ≤ car.arms || (car.fuel ≤ 0 && r.pit ≤ 0) then
          r := {r with out := true}
          slow := g.yellow
          yellows := yellows+1
        l := l.set! i r
      -- A better place on the road counts as a pass, unless one of both is in the pits.
      let score (r : Racer) : Float := match r.finish with | some x => 1e9-x | none => Racer.way t r
      let new := order.insertionSort fun a b => score (l[b]?.getD default) < score (l[a]?.getD default)
      if 15 < now && new != order then
        for k in [0:n] do
          let i := new[k]?.getD 0
          for m in [k+1:n] do
            let j := new[m]?.getD 0
            if order.idxOf j < order.idxOf i then
              let (a,b) := (l[i]?.getD default,l[j]?.getD default)
              if a.finish.isNone && b.finish.isNone && a.pit ≤ 0 && b.pit ≤ 0 && !b.out then l := l.set! i {a with passes := a.passes+1}
      order := new
      if film != 0 && tick/beat%film == 0 then
        seen := seen.push (l.map fun r => {round := r.ride.round, s := r.ride.s, d := r.ride.d, u := r.ride.car.u, whom := r.whom, away := r.out || 0 < r.pit || r.finish.isSome})
      let first := l[order[0]?.getD 0]?.getD default
      if leads.size+1 < first.ride.round then leads := leads.push (order[0]?.getD 0)
    for i in [0:n] do
      let some r := l[i]? | continue
      if r.out || r.finish.isSome then continue
      let rescues := r.ride.rescues
      let r := f.move l w now over (0 < slow) i r
      if rescues < r.ride.rescues && g.yellow > 0 then
        slow := g.yellow
        yellows := yellows+1
      l := l.set! i r
    l := f.touch now l
    if !over && l.any (fun r => r.finish.isSome && g.laps < r.ride.round) then over := true
    if l.all fun r => r.out || r.finish.isSome then break
  -- A driver without enough kinds of tires gets a penalty too.
  let fines := l.map fun r => r.fines+(if r.kinds.any g.rainTires.contains then 0 else (g.kinds-r.kinds.length).real*g.short)
  let times := (l.zip fines).map fun (r,x) => match r.finish with | some t => t+x | none => limit
  let score := (l.zip times).map fun (r,x) => if r.out then 1e8-Racer.way t r else (g.laps+1-r.ride.round).real*1e5+x
  return {places := score.map fun a => score.foldl (fun k b => if b < a then k+1 else k) 0, times, rounds := l.map (·.laps), out := l.map (·.out), stops := l.map (·.stops), fines
          passes := l.map (·.passes), bumps := l.map (·.bumps)
          rescues := l.map (·.ride.rescues), leads, yellows, film := seen
          harm := l.map (fun r => max r.ride.car.skin r.ride.car.arms), fuel := l.map (·.ride.car.fuel)
          wear := l.map fun r => let x := r.ride.car.wheels; max (max x.fl.wear x.fr.wear) (max x.rl.wear x.rr.wear)}

end Gamelib.Chassis
