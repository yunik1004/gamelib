import Gamelib.Simulation.Racing.Race
import Gamelib.Simulation.Racing.Sight

/-! Test vehicles, racing lines, drivers, shortcuts and races with formulas, smaller steps and broken versions. -/

namespace Gamelib.RacingTest
open Gamelib Vehicle Road Racing

def close (a b : Float) (e : Float := 1e-6) : Bool := (a-b).abs ≤ e
def near (a b : Option Float) (e : Float) : Bool := match a,b with | some a,some b => close a b e | _,_ => false
def kart : Vehicle := {name := "kart", slide := some {}}
def truck : Vehicle := {name := "truck", top := 25, pull := 3, brake := 7, coast := 0.5, grip := 6, agile := 30, lock := 9, mass := 9000, width := 2.5, length := 9, extra := 0}
def boat : Vehicle := {name := "boat", top := 14, pull := 4, brake := 2, coast := 1.5, grip := 5, agile := 40, lock := 8, mass := 700, width := 2, length := 5}
def bike : Vehicle := {name := "bike", top := 12, pull := 2.5, brake := 6, coast := 0.3, grip := 5, agile := 90, lock := 3, mass := 85, width := 0.6, length := 1.8, extra := 0}
def all : List Vehicle := [kart,truck,boat,bike]
def ticks : List Float := [0.1,0.05,0.025]

/-! ## A vehicle against its formulas -/
#guard all.all (·.issues.isEmpty)
#guard ({kart with top := 0} : Vehicle).issues == ["top must be positive"]
#guard ({kart with slide := some {levels := [(2,1),(1,2)]}} : Vehicle).issues == ["the levels must rise"]
-- The speed under full gas is exact for each step, and the way has a small error.
#guard all.all fun v => ticks.all fun dt => close (v.hold dt 2 {} {}).v (v.speedAfter 2)
#guard all.all fun v => close (v.hold 0.1 2 {} {}).s (v.hold 0.0125 2 {} {}).s 0.02
#guard all.all fun v => near ((v.timeTo (v.top*0.8)).map v.speedAfter) (some (v.top*0.8)) 1e-6
#guard (kart.timeTo 23).isNone && kart.speedAfter 100 == 22
-- A full brake.
#guard all.all fun v => ticks.all fun dt => close (v.hold dt 30 {v := v.top} {gas := -1}).s (v.stopping v.top) (v.top*dt)
-- Half a circle at a constant speed ends two radii beside the start.
#guard all.all fun v => ticks.all fun dt =>
  let speed := v.top
  let t := 3.141592653589793/v.turning speed
  let n := (t/dt).ceil
  close (v.hold (t/n) t {v := speed} {yaw := 99}).d (2*v.radius speed) (0.01*v.radius speed)
-- Slow vehicles turn on the smallest circle, and fast ones need the radius of the grip.
#guard close (truck.radius 1) 9 && close (truck.radius 25) (25*25/6) 1e-6 && close (truck.cornering 40) (240 : Float).sqrt && truck.cornering 8 == 0
#guard kart.radius 22 true < kart.radius 22

/-! ## The slide -/
#guard ({} : Slide).reward 0.9 == 0 && ({} : Slide).reward 1 == 0.2 && ({} : Slide).reward 9 == 1
def slid (time : Float) : Ride := kart.cruise 0.05 (kart.hold 0.05 time {v := 20} {yaw := 9, slide := true}) {}
-- Letting go before the first level gives nothing.
#guard (slid 0.8).boost == 0 && close (slid 2).boost 0.45
-- Nobody slides straight on: the turn has a lower limit. Without a wish to turn no slide starts.
#guard (kart.hold 0.05 1 {v := 20} {yaw := 0.01, slide := true}).turn > 0.4
#guard (kart.hold 0.05 1 {v := 20} {yaw := 0, slide := true}).side == 0 && (kart.hold 0.05 0.5 {v := 5} {yaw := 1, slide := true}).charge == 0
-- Two boosts do not add up, and the speed never passes the limit of the boost.
#guard (kart.hold 0.05 3 {v := 20, boost := 5} {}).v == 27.5
def beats : List Float := (List.range 60).map fun i => 0.5+i.toFloat*0.05
-- Slides from side to side do not pay on a straight. With greater boosts they do, and the check finds it.
#guard beats.all fun b => kart.snake b < 0.1
#guard beats.any fun b => 15 < ({kart with slide := some {levels := [(1,0.35),(1.8,0.8),(2.8,1.4)]}} : Vehicle).snake b
#guard truck.snake 1 == 0

/-! ## Jumps, slopes and rails -/
def flight (gap v dt : Float) (g : World := {}) (drop : Float := 0) : Ride :=
  let l := ({pieces := [go 20 8,{go gap 8 (-drop) with tag := "gap"},go 60 8]} : Road).lane
  (List.range (2/dt).toUInt64.toNat).foldl (fun r _ => ({kart with top := v}).step {g with tick := dt} l r {}) {s := 15, v}
-- The formula gives 20.39 meters at 20 m/s. The step does not move this limit.
#guard close (leap 9.81 20 15) 20.387 0.001 && close (leapSpeed 9.81 (leap 9.81 20 15) 15) 20
#guard ticks.all fun dt => (flight 20.3 20 dt).falls == 0 && (flight 20.5 20 dt).falls == 1
-- A lower landing allows more. A higher one can be out of reach.
#guard (flight 25 20 0.05 {} 2).falls == 0 && (flight 20 20 0.05 {} (-1)).falls == 1 && leap 9.81 20 15 (-2) == 0
-- The crane puts the vehicle before the gap or behind it.
#guard let r := flight 30 20 0.05 {crane := 9}; r.v == 0 && close r.s (-10) 0.01
#guard let r := flight 30 20 0.05 {crane := 9, over := true}; close r.s 50.1 0.01
def slope (rise : Float) (g : World := {}) : Ride := let l := ({pieces := [go 500 8 rise]} : Road).lane; (List.range 200).foldl (fun r _ => bike.step g l r {}) {v := 5}
-- A bike climbs one meter in ten slower than on the flat. Without `hills` the height does not count.
#guard (slope 50).v < (slope 0).v && (slope 50).v > 3 && (slope 50 {hills := 0}).v == (slope 0).v
-- Up a wall the bike stops and does not roll back.
#guard (slope 250).v == 0
def straight : Lane := ({pieces := [go 200 10,{go 200 10 with tag := "sand"}]} : Road).lane
def aside : Ride := (List.range 60).foldl (fun r _ => kart.step {} straight r {}) {v := 20, turn := 0.5}
#guard aside.d == 7 && 2 < aside.lost && aside.v < 20
#guard ((List.range 100).foldl (fun r _ => kart.step {} straight r {}) {s := 190, v := 22}).v == 11
#guard close (straight.tagLeft 150) 50 && close (straight.tagLeft 250) 150
-- A road that is too tight for a truck and not for a kart.
#guard (({pieces := [go 9,arc 12 90,arc 60 (-90)]} : Road).hard truck 15).map (·.1) == [1]
#guard (({pieces := [go 9,arc 12 90]} : Road).hard kart 12).isEmpty

/-! ## Line and drivers -/
def oval : Road := {pieces := [go 30 12,go 50 12,arc 25 180 12,go 80 12,arc 25 180 12], closed := true}
def lane : Lane := oval.lane
def best : Array Float := lane.racing
#guard oval.issues.isEmpty && best.size == lane.meters
-- The line goes to the inner side of the bend and stays on the road.
#guard best.all (·.abs ≤ 4.5) && 3 < lane.read best (80+39)
#guard (({pieces := [go 100 12]} : Road).lane.racing).all (·.abs < 1e-9)
def alone (v : Vehicle) (dr : Driver) (line : Array Float := best) (g : World := {}) : Option Float := v.lapTime g dr lane line
def calm (dr : Driver) : Driver := {dr with wobble := 0, lapse := 0}
-- The line is faster than the middle of the road for each vehicle, and the drivers arrive in the order of their skill.
#guard all.all fun v => match alone v (calm {Driver.ace with slides := 0}),alone v (calm {Driver.ace with slides := 0, share := 0}) with | some a,some b => a < b | _,_ => false
def mean (dr : Driver) : Float := ((List.range 12).map fun s => (kart.lapTime {} dr lane best s).getD 1e9).sum/12
#guard let l := Driver.ladder.map mean; (l.zip l.tail).all fun (a,b) => b < a
-- The plan leaves enough way to brake, and the speed in the bend fits to the grip.
def plan : Array Float := truck.plan {} lane best
#guard (List.range plan.size).all fun i => let (a,b) := (plan[i]?.getD 0,plan[(i+1)%plan.size]?.getD 0); a*a-b*b ≤ 2*truck.brake*0.8+1e-6
-- A smaller step changes the round of a truck by less than one percent.
#guard near (alone truck (calm .ace)) (alone truck (calm .ace) best {tick := 0.0125}) 0.3
#guard close ((passed (truck.drive {} .ace lane (truck.guide {} lane best) 100) 0).getD 9) 0 && (passed #[] 5).isNone

/-! ## Shortcuts -/
def course (gap : Float) (laps : Nat := 2) : Except String Course :=
  Course.of? "bay" oval [⟨1,3,[go 10 9,arc 20 90 9,{go gap 9 with tag := "gap"},go 10 9,arc 20 90 9,go 20 9],(3,5)⟩] [30] [] laps
def bay : Course := match course 8 with | .ok c => c | .error _ => default
def way : Racing.Way := bay.ways[0]?.getD default
#guard way.saves > 0 && close (bay.along 1 way.fork) way.fork && close (bay.along 1 way.join) (way.join+way.saves) && close (bay.along 0 7) 7
-- A way that needs a straight with a negative length is an error and no road.
#guard match course 40 with | .error e => e.startsWith "bay: the way at piece 1 does not meet the road again: Gamelib.Road.Gap.short" | _ => false
#guard match Course.of? "early" oval [⟨0,1,[go 30 9],(0,0)⟩] with | .error e => e == "early: the way at piece 0 starts less than 20 meters after the start line" | _ => false
#guard match Course.of? "open" {oval with closed := false} with | .error e => e == "open: the road is not closed" | _ => false
#guard match Course.of? "gap" {oval with pieces := oval.pieces.dropLast} with | .error _ => true | _ => false

-- The way pays without a boost, so each good driver takes it. This is a mistake in the design of the bay.
#guard match bay.detour way kart {} .regular with | some (main,cut) => cut < main-1 | none => false

/-! ## A race -/
def loop : Course := {bay with ways := #[]}
def items : List Item := [⟨"rocket",.boost 1.5,[1,2]⟩,⟨"nail",.trap,[1]⟩,⟨"arrow",.shot 40 1.5 100,[0,1]⟩]
#guard chance items 0 "nail" == 1/2 && chance items 1 "nail" == 0 && chance items 5 "nail" == 0
def rules : Rules := {items}
def seats (l : List Driver) : Array Seat := (l.zipIdx.map fun (driver,id) => {id, vehicle := kart, driver}).toArray
def heat : Heat := race rules loop (seats [.ace,.novice,.regular,.casual]) 5
#guard heat.complete && heat.places.length == 4 && heat.laps.length == 2
-- The same seed gives the same race, bit by bit. Another seed gives another one.
#guard heat.times == (race rules loop (seats [.ace,.novice,.regular,.casual]) 5).times && heat.times != (race rules loop (seats [.ace,.novice,.regular,.casual]) 6).times
-- A race that ends too early is no result.
#guard let h := race rules loop (seats [.ace,.novice]) 5 10; !h.complete && h.spread?.isNone && h.places == [0,0]
-- A box directly behind the start line gives as many items as a box in the middle of the straight.
#guard let used (box : Float) := ((races rules #[{loop with boxes := [box]}] (seats [.ace,.ace,.regular,.regular]) 12).map fun r => r.heat.used.sum).sum
  used 40 ≤ used 0.1 + 6 && 24 < used 0.1
-- The start line lies between two places. A trap one meter before it is hit, and a place that is not on the way is not.
#guard let l := loop.main.length
  loop.wrap (-1) == l-1 && loop.wrap 3 == 3 && loop.wrap 0 == 0 &&
    loop.meets (l-1.5) (l+0.5) (loop.wrap (-1)) && loop.meets (l-1) (l+1) 0.5 && !loop.meets (l-1) (l+1) 1.5 && !loop.meets 3 4 2 && loop.meets 3 4 4
-- Two karts that touch over the start line push each other to the side. Karts on a way or far away do not.
#guard let touch (way : Nat) (s t : Float) := (Racing.shoulder loop (seats [.ace,.ace]) #[{way,ride := {s,d := 0.2}},{way,ride := {s := t}}]).2
  let l := loop.main.length
  [touch 0 (l-0.4) 0.4,touch 0 0.4 (l-0.4),touch 0 40 40.5,touch 1 (l-0.4) 0.4,touch 0 (l-9) 9] == [1,1,1,0,0]
-- A vehicle of any speed gets the choice of a way in at least one tick, wherever the ticks begin.
#guard [5,20,40,90].all fun (v : Float) => (List.range 10).all fun k =>
  (List.range 400).any fun n => way.chooses (way.fork-30+k.toFloat*v*0.005+n.toFloat*v*0.05) v 0.05
-- A boost pad directly behind the start line makes a lone driver faster too.
#guard let time (pads : List Float) := ((race {rules with items := []} {loop with pads} (seats [calm .ace]) 1).times.head?.join).getD 1e9
  [0.02,0.1,0.2,0.3,0.4].all fun pad => (time [pad] - time [2]).abs < 0.1 && time [pad] + 0.2 < time []
def r : Racer := {}
#guard (r.hit rules).hits == 1 && ((r.hit rules).hit rules).hits == 1 && ({r with sure := 1}.hit rules).hits == 0
#guard let h := {r with item := some ⟨"wall",.shield,[]⟩}.hit rules; h.hits == 0 && h.blocked == 1 && h.item.isNone
def runs : List Record := races rules #[loop] (seats [.ace,.novice,.regular,.casual]) 24
#guard Lab.share runs (·.heat.complete) == 1 && (races rules #[] #[] 9).isEmpty
#guard Lab.outlast (table runs (·.driver.name)) "ace" "novice" > 9/10
#guard (Lab.firsts (table runs (·.driver.name)) "novice").1 ≤ 3
-- The start order changes, and nobody gets lost.
#guard (runs.map fun r => r.seats.toList.map (·.id)).eraseDups.length > 5 && runs.all fun r => (r.seats.toList.map (·.id)).mergeSort == [0,1,2,3]
-- On the bay the careless novice takes the short way and wins more often than on the loop.
#guard (Lab.firsts (table runs (·.driver.name)) "novice").1 < (Lab.firsts (table (races rules #[bay] (seats [.ace,.novice,.regular,.casual]) 24) (·.driver.name)) "novice").1
-- Help at the back brings the field together.
def gap (help : Float) : Float := (median ((races {rules with help} #[loop] (seats [.ace,.novice,.regular,.casual]) 24).filterMap (·.heat.spread?))).getD 0
#guard gap 0.3 < gap 0
-- A spin of 1.1 seconds costs that time and the way back to the top speed.
#guard match hitCost rules kart,fallCost rules kart with | some a,some b => 1.1 < a && a < b | _,_ => false
-- A run-up that is too short: the vehicle falls again and again.
#guard (fallCost {rules with world := {runup := 5}} kart).isNone

/-! ## Sight and solids -/
def wall : Blockout.Solid := .box "wall" ⟨40,8.8,3⟩ ⟨60,0.5,6⟩
#guard close (bay.corners.headD 0) 80 && bay.corners.length == 2
def cam : Viewpoint.Chase := {}
def early (houses : List Blockout.Solid) : List Float := (bay.warnings (Blockout.Scene.blocks (bay.level houses)) cam 22).map (·.2)
#guard (early []).all (1 < ·)
-- A house across the road before the first corner hides it.
#guard (early [.box "arch" ⟨70,0,3⟩ ⟨1,40,8⟩]).headD 9 < 1
/-- Bodies start on the road and look for the yard outside. The road lies on a pier, and box number 7 can lose its rails. -/
def out (gaps : List Nat) : Bool := ((bay.escape 20 ⟨37,-16,1⟩ ⟨12,8,4⟩ [.box "yard" ⟨37,-24,-0.3⟩ ⟨60,32,0.6⟩] {build with gaps}).run? {width := 12, hold := 6, decisions := 20}).script?.isSome
#guard out [6,7,8] && !out []
-- The search along the whole course finds the hole near its place, on both sides, and nothing without a hole.
#guard let l := bay.leaks [] {build with gaps := [7]}; l.any (·.2 == 1) && l.any (·.2 == -1) && l.all fun (s,_) => s < 45
#guard (bay.leaks).isEmpty && bay.unread.length < 8

end Gamelib.RacingTest
