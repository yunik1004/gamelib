import Gamelib.Physics.Chassis

/-! The cars of `Gamelib.Physics.Chassis` against closed formulas, and short races on a small course. All numbers of the motion are `Float`, so each check allows a small error. -/

namespace GamelibTest.Chassis
open Gamelib Gamelib.Chassis Gamelib.Racing Road

/-- A tire without load, heat and wear, so the friction is constant. -/
def flat : Compound := {name := "flat", grip := 1.2, sense := 0, range := 1e6, heat := 1e-9, cool := 1e-9, life := 1e9, worn := 0, flex := 0, along := 1, best := 70}
/-- An engine of about 230 horsepower. -/
def engine : Engine := {torque := [(1000,180),(3000,260),(5000,290),(6500,270),(7000,240)], limit := 7200}
/-- The car of the tests. -/
def car : Car := {name := "test", engine, box := {gears := [3.2,2.2,1.65,1.3,1.05,0.88], final := 3.7}}
/-- The car without air and rolling resistance, for the closed formulas. -/
def noair : Car := {car with aero := {car.aero with down := 0, drag := 1e-6}, rolling := 0}
/-- Equal up to a part of the second number. -/
def near (a b part : Float) : Bool := (a-b).abs ≤ part*b.abs

/-! ## Data -/

#guard car.issues == [] && flat.issues == []
#guard {car with box := {car.box with gears := [2,3]}}.issues == ["test: the ratios must fall from gear to gear"]
#guard {car with height := 1.5}.issues == ["test: the car tips over"]
#guard {flat with soak := 1.5}.issues == ["flat: soak must lie between 0 and 1"]

/-! ## Tire -/

#guard flat.curve 0 == 0 && flat.curve 1 == 1 && flat.curve 0.5 == 0.875 && flat.curve 2 < 1 && flat.slide < flat.curve 20
-- Brake and turn share one limit: together they give no more than the friction.
#guard let (x,y) := flat.force 1000 (-0.1) flat.peak; near (x*x+y*y).sqrt (1000*flat.curve (2:Float).sqrt) 0.001 && x < 0 && 0 < y
#guard let c : Compound := {name := "real"}; c.friction 7000 80 0 0 < c.friction 3500 80 0 0 && c.friction 3500 30 0 0 < c.friction 3500 80 0 0 && c.friction 3500 80 1 0 < 0.75*c.grip &&
  c.friction 3500 80 0 1 == 0.5*c.grip

/-! ## Formulas against the motion -/

/-- Meters of a full stop from 40 m/s. -/
def stop (c : Car) (aids : Aids) (brake : Float) (dt : Float := 0.01) (o : Around := {}) : Float :=
  let g := c.rig flat aids
  (g.straight dt (g.still 40) {brake} (fun x => x.u < 0.3) o).2
/-- Perfect lock control. -/
def best : Aids := {brake := 1, waste := 1}
#guard near (noair.stopping 1.2 40) (40*40/(2*1.2*gravity)) 0.0001
#guard near (stop noair best 1.3) (noair.stopping 1.2 40 30) 0.02 && near (stop car best 1.3) (car.stopping 1.2 40 30) 0.02
#guard near (stop noair best 1.3 0.0025) (stop noair best 1.3) 0.005
-- Locked wheels and a weak foot need more meters.
#guard 1.1*noair.stopping 1.2 40 30 < stop noair {} 1.3 && 1.1*noair.stopping 1.2 40 30 < stop noair best 0.5
-- A balance far from the best one locks an axle early.
#guard let c := {noair with brakes := {noair.brakes with front := 0.95}}; c.firstLock 1.2 < 0.8*1.2*gravity && near (noair.ideal 1.2) (0.48+1.2*0.45/2.5) 0.0001

-- The top speed: the car comes near it and never passes it.
#guard let v := ((car.rig flat).hold 0.01 90 ((car.rig flat).still 55) {gas := 1}).u; near v (car.top 30) 0.02 && v < 1.002*car.top 30 && car.top 30 < car.topByPower && car.top 30 < car.top 30 0.65

/-- A steady corner: hold the steering in degrees and keep the speed. -/
def skid (c : Car) (speed degrees : Float) : State := Id.run do
  let g := c.rig flat
  let mut x := g.still speed
  for i in [0:1500] do x := g.step 0.01 x {steer := degrees*pi/180*min 1 (i.real/200), gas := max 0 (min 1 ((speed-x.u)*0.5+0.02))} {}
  return x
-- The greatest side acceleration stays below that of the formula, but by less than eight percent.
#guard let most := [4,5,6,7,8,9,10].foldl (fun a d => let x := skid noair 25 d; max a (x.u*x.r)) 0; let v := noair.cornering 1.2 60; near (v*v/60) (1.2*gravity) 0.0001 && most < 1.2*gravity &&
  0.92*1.2*gravity < most
-- Load moves forward under the brake and to the outer side in a corner. The formulas know how much.
#guard let g := noair.rig flat best; let x := g.hold 0.01 1 (g.still 45) {brake := 0.6}; let rest := (g.still 45).load; near (x.load.fl+x.load.fr-rest.fl-rest.fr) (noair.dive (-x.along) 30) 0.05
#guard let x := skid noair 20 2; let (front,rear) := noair.shift (x.u*x.r) 30; near ((x.load.fr-x.load.fl)/2) front 0.06 && near ((x.load.rr-x.load.rl)/2) rear 0.06
-- The understeer gradient gives the steering of a corner. A nose with more weight needs more steering.
#guard let x := skid noair 20 1; near (noair.steering flat (x.u/x.r) x.u) 1 0.12
#guard let tire : Compound := {flat with sense := 0.2}; let heavy : Car := {noair with front := 0.62}; noair.understeer tire < 0 && 0 < heavy.understeer tire && (noair.understeer flat).abs < 1e-6

/-! ## Heat, wear and fuel -/

/-- A tire with load sensitivity, heat and wear. -/
def real_ : Compound := {name := "real", life := 2}
/-- The car on that tire. -/
def rig := car.rig real_ {brake := 0.85}
#guard let x := rig.hold 0.01 3 (rig.still 50) {brake := 0.8}; let y := rig.hold 0.01 3 (rig.still 50) {}; y.wheels.fl.brake < x.wheels.fl.brake && y.wheels.fl.wear < x.wheels.fl.wear &&
  x.wheels.rl.brake < x.wheels.fl.brake
#guard let x := rig.hold 0.01 10 (rig.still 30) {gas := 1}; x.fuel < 30 && 29 < x.fuel && 0 < x.gear
#guard rig.fading 500 == 1 && near (rig.fading 900) 0.5 0.0001
-- Without the automatic gears the car keeps the gear that the player asks for.
#guard let g := car.rig real_ {shift := false}; (g.hold 0.01 5 (g.still 20) {gas := 1, gear := 2}).gear == 2 && (g.hold 0.01 5 (g.still 20) {gas := 1, gear := 9}).gear == 5
/-- The gears of a start on ice with full gas, one after the other. -/
def slippery (grip : Float) : List Nat := Id.run do
  let mut x := rig.still 0 30 80
  let mut out := [x.gear]
  for _ in [0:1500] do
    x := rig.step 0.01 x {gas := 1} {ground := .all {grip}}
    if out.head? != some x.gear then out := x.gear :: out
  return out.reverse
-- Wheels that spin in place do not change the gear. The first rule changed up and down more than ten times here. The gears still go up when the car is fast enough.
#guard let l := slippery 0.3; 1 < l.length && l == List.range l.length
#guard let l := slippery 1; 2 < l.length && l == List.range l.length
-- Anti-lock brakes stop shorter than a full foot without them.
#guard stop car {brake := 0.85} 1.3 < stop car {} 1.3

/-! ## Rounds -/

/-- A closed road with eight corners. -/
def road : Road := {pieces := [go 200 12,arc 60 90 12,go 150 12,arc 35 90 12,go 120 12,arc 90 (-60) 12,go 60 12,arc 45 150 12,go 300 12,arc 120 90 12,go 100 12]}
/-- The road as a course. -/
def course : Course := match (road.closing 2 4).toOption.bind (Course.of? "test" · |>.toOption) with | some c => c | none => default
/-- The course with ground. -/
def track : Track := .of course
#guard let t := track; 1600 < t.length && t.line.size == t.curl.size && (List.range t.line.size).all fun i => 2*(t.line.get! i).abs+1.8 ≤ t.width.get! i
/-- A driver without noise and mistakes. -/
def calm (d : Driver) : Driver := {d with wobble := 0, lapse := 0}
/-- The time of the second round at a depth of water. -/
def round (d : Driver) (water : Float := 0) : Float := ((track.laps (car.rig {name := "tire"}) d 2 1 15 (water := some (track.flood water))).rounds[1]?).getD 999
#guard let p := track.pace (car.rig {name := "tire"}) 15; let t := round (calm .ace); 0.93*t < p.time && p.time < 1.02*t
#guard round (calm .ace) < round (calm .quick) && round (calm .quick) < round (calm .club) && round (calm .club) < round (calm .novice)
-- More trust than grip costs time, and so does a wet road.
#guard round (calm .ace) < round {calm .ace with trust := 1.15} && 1.05*round (calm .ace) < round (calm .ace) 0.5
#guard let run (late : Float) := ((track.laps (car.rig {name := "tire"}) (calm .ace) 3 1 15 (mistake := some (track.length-300,late))).rounds.toList.drop 1).foldl (·+·) 0; run 0+0.3 < run 0.5

/-! ## Water -/

#guard let w := track.flood 0.5; let s := (List.range 100).foldl (fun w _ => track.swept w 10 (track.read track.line 10)) w; s.get! (track.cell 10 (track.read track.line 10)) < 0.1 &&
  near (track.onLine w) 0.5 0.001 && track.onLine s < 0.5
#guard let w := Track.weather (track.flood 0) 0.01 0 30; near (track.onLine w) 0.3 0.001 && track.onLine (Track.weather w 0 0.01 60) < 0.2

/-! ## Stops and races -/

/-- A call in the middle of a race. -/
def asks : Call := {lap := 5, laps := 10, tire := 0, age := 5, wear := 0.4, fuel := 20, burn := 2, water := 0, rain := 0, harm := 0, slow := false, ahead := 9, behind := 9, stops := 0, kinds := [0]}
/-- One stop after round five. -/
def plan : Plan := {stops := [(5,{tire := 1})], rain := 2}
#guard plan.call asks == some {tire := 1} && plan.call {asks with lap := 4} == none && plan.call {asks with lap := 10} == none
#guard plan.call {asks with lap := 3, water := 0.6} == some {tire := 2} && plan.call {asks with lap := 7, tire := 2, water := 0.05} == some {tire := 1} &&
  plan.call {asks with lap := 7, tire := 2, water := 0.05, rain := 0.01} == none
#guard (plan.call {asks with lap := 7, harm := 0.8}).isSome && (plan.call {asks with lap := 7, fuel := 1}).any fun s => 5 < s.fuel

/-- Three rounds with three tires. -/
def rules : Rules := {laps := 3, tires := #[{name := "a"},{name := "b", grip := 1.18, life := 40},{name := "rain", grip := 1.05, soak := 0.85}], rainTires := [2]}
/-- A seat with the test car. -/
def seat (d : Driver) (p : Plan := {fuel := 12}) : Seat := {car, driver := d, plan := p}
/-- A short race of three drivers. -/
def result : Result := race track rules #[seat .quick,seat .club,seat .novice] 1
#guard result.harm.all (· < 0.2) && result.fuel.all (0 < ·)
-- A contact of one second with a speed difference of 8 m/s. The first draft counted the blow in each tick, so the car was out.
#guard blow true false 8+99*blow false false 8 < 0.13 && blow true false 8 > 0.09 && 1 < 100*blow true false 8
#guard blow true true 8 == blow false false 0 && blow true false 1 == blow false false 0
#guard result.places == #[0,1,2] && result.rounds.all (·.size == 3) && result.out == #[false,false,false] && result.stops == #[0,0,0]
-- The same seed gives the same race.
#guard (race track rules #[seat .quick,seat .club,seat .novice] 1).times == result.times
-- A fast driver from behind passes a slow one.
#guard let r := race track rules #[seat .novice,seat .ace] 1; r.places == #[1,0] && 0 < r.passes[1]!
-- A stop costs time and changes the tires. A driver with one kind of tire pays if the rules ask for two.
#guard let r := race track {rules with kinds := 2} #[seat .quick,seat .quick {fuel := 12, stops := [(2,{tire := 1})]}] 1; r.stops == #[0,1] && r.fines[0]! ≥ 30 && r.fines[1]! < 30
-- A crew of its own needs its own time. The one second more than in the rules comes back in the time at the end.
#guard let run (change : Option Float) := (race track rules #[{seat .quick {fuel := 12, stops := [(2,{tire := 1})]} with change}] 1).times[0]!; near (run (some 5)-run none) 1 0.25 &&
  run (some 4) == run none
-- Under a yellow flag for the whole course, a driver with a slow answer is faster for a moment, so this driver ends the race a little earlier.
#guard let run (react : Float) := (race track rules #[{seat {Driver.quick with react} with id := 0},seat .quick {fuel := 0.6, stops := [(1,{tire := 0}),(2,{tire := 0})]}] 1).times[0]!; run 3 < run 0
-- Without fuel a car stops, and the whole course goes yellow.
#guard let r := race track rules #[seat .quick,seat .quick {fuel := 0.6, stops := [(1,{tire := 0}),(2,{tire := 0})]}] 1; r.out == #[false,true] && r.places == #[0,1] && 0 < r.yellows

/-! ## Books and fast races -/

/-- A small book with two tires. -/
def book : Book := {rounds := #[#[60,60,61,63,66,70],#[61,61,61,61.5,62,62.5]], load := 0.02, burn := 2, loss := 14}
#guard near (book.total [(1,6)]) (61*3+61.5+62+62.5+0.02*2*18) 1e-9 && near (book.total [(0,3),(0,3)]) (2*181+14+0.02*2*18) 1e-9
#guard ((book.ranking [0,1] 6 1).head?.map (·.1)) == some [(1,6)] && ((Book.ranking {book with loss := 2} [0,1] 6 1).head?.map (·.1)) == some [(0,3),(0,3)]
#guard Book.plans [0,1] 6 1 == [[(0,6)],[(1,6)]] ++ [0,1].flatMap fun k => [2,3,4].flatMap fun a => [[(k,a),(0,6-a)],[(k,a),(1,6-a)]]
#guard (Plan.ofStints [(1,4),(0,3),(1,2)] 20).stops == [(4,{tire := 0}),(7,{tire := 1})]
/-- An entrant with equal rounds. -/
def entrant (x : Float) : Entrant := {rounds := .replicate 10 x}
#guard (quick #[entrant 63,entrant 60] (dice := .ofSeed 1)).1 == #[1,0]
-- With equal cars the place on the grid helps, and it does not decide.
#guard let l := (List.range 200).countP fun k => (quick #[entrant 60,entrant 60] (dice := .ofSeed k)).1 == #[0,1]; 100 < l && l < 190
end GamelibTest.Chassis
