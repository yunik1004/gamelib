import Gamelib.Physics.Airframe

open Gamelib Gamelib.Airframe

namespace AirframeTest

/-! ## An aircraft and its formulas -/
def wren : Airframe := ({
  name := "Wren",empty := 700,heaviest := 1100,fuel := 110,load := 330,span := 11,area := 16,arm := 4.6,tail := 3,fin := 1.6
  motors := #[{power := 120000}],swirl := 4} : Layout).build
def near (x y percent : Float) : Bool := (x-y).abs ≤ y.abs*percent/100
def mass : Float := (wren.massWith 50 160).mass
def rho : Float := density 1000

#guard wren.faults == []
#guard ({wren with heaviest := 0} : Airframe).faults != []
#guard near seaDensity 1.225 0.1 && near (density 5500) (seaDensity/2) 15
-- Warm air is thinner, so the stall comes at a higher speed.
#guard density 1000 20 < density 1000 && wren.stallSpeed mass < wren.stallSpeed mass rho
#guard near (wren.stallSpeed (4*mass)) (2*wren.stallSpeed mass) 0.01
-- Flaps lower the stall speed, and ice raises it.
#guard wren.stallSpeed mass seaDensity 1 < wren.stallSpeed mass && wren.stallSpeed mass < wren.stallSpeed mass seaDensity 0 1 5
-- The best glide does not depend on the mass, but its speed does.
#guard near (wren.bestGlide mass).2 (wren.bestGlide (2*mass)).2 0.01 && near (wren.bestGlide (2*mass)).1 ((wren.bestGlide mass).1*2.0.sqrt) 0.01
#guard near (turn 45 30).2 7.21 0.1 && near (turnGees 60) 2 0.01

/-! ## Flights against the formulas -/
def test : Flight := {craft := wren,load := 160}
#guard near (test.stallTest 1000) (wren.stallSpeed mass rho) 2
#guard near (test.steady 1000 40 (some 1)).climb (wren.climb mass 40 rho) 12
#guard near (test.steady 1000 38 (some 0)).climb (wren.climb mass 38 rho 1 0) 12
#guard let t := test.steady 1000 50 none 45; near t.turning (turn 50 45).2 1 && near t.gees (turnGees 45) 1
#guard near (test.steady 1000 45).burning (wren.burning mass 45 rho) 5
-- The slow wave has the time of the formula of Lanchester within 15 percent and gets smaller. A knock on the nose is gone after one second.
#guard let (time,rest) := test.waves 1500 45; near time (3.14159*2.0.sqrt*45/gravity) 15 && 0 < rest && rest < 0.8
#guard ((test.nods 1500 45).drop 1).all fun x => x.abs < 0.03
-- The flight uses a step of 20 milliseconds. Half of the step gives the same climb.
def fine : Flight := {test with rules := {tick := 0.01}}
#guard near (fine.steady 1000 40 (some 1)).climb (test.steady 1000 40 (some 1)).climb 1

/-! ## Stall and spin -/
def high : State := test.aloft ⟨0,0,3000⟩ 36 0
def spun : State := test.hold {pitch := 1,yaw := 1} 500 high
#guard 0.6 < max spun.left spun.right && 40 < spun.spin.length/rad
-- Neutral hands do not stall the wing.
#guard let s := test.hold {throttle := 0.5} 500 high; max s.left s.right < 0.1
#guard let s := (List.range 300).foldl (fun s _ => test.step {pitch := -0.7,yaw := clamp (-1) 1 (2*s.spin.z)} s) spun; max s.left s.right < 0.1

/-! ## A land, orders and whole flights -/
def land : Land := {hills := fun x _ => if 6000 < x && x < 9000 then 300 else 0,fields := #[
  {name := "West",at_ := ⟨0,0,0⟩,heading := 90,length := 700,width := 30},{name := "East",at_ := ⟨16000,0,0⟩,heading := 90,length := 700,width := 30},
  {name := "Ledge",at_ := ⟨16000,6000,0⟩,heading := 0,length := 90,width := 30}]}
def pilot : Pilot := {name := "good"}
def flight (w : Weather := {}) : Flight := {craft := wren,land,weather := w,load := 160,rules := {tick := 0.04}}
def trip (w : Weather := {}) (goal : Nat := 1) : Mission := {from_ := 0,out := 90,goal,into := land.upwind w goal,via := land.over ⟨0,0,0⟩ land.fields[goal]!.at_,fuel := 40}
def calm : Log := pilot.fly (flight) (trip) 1
#guard calm.reached 1 && calm.touch < 2 && 200 < calm.clear && calm.gees < 2.5 && calm.stalled == 0
-- The same seed gives the same flight.
#guard calm.seconds == (pilot.fly flight trip 1).seconds && calm.fuel == (pilot.fly flight trip 1).fuel
-- A strip of 90 meters is too short, and the formula says so before the flight.
#guard !(pilot.fly flight (trip {} 2) 1).reached 2
def ask : Demand := {name := "letters",load := 160,distance := 20000,start := land.fields[0]!,goal := land.fields[1]!}
#guard wren.refuses ask == []
#guard wren.refuses {ask with goal := land.fields[2]!} == ["landing"]
#guard "load" ∈ wren.refuses {ask with load := 400} && "fuel" ∈ wren.refuses {ask with distance := 2000000} && "cross wind" ∈ wren.refuses {ask with cross := 15}
#guard (orphans [wren] [ask,{ask with name := "piano",load := 400}]).map (·.1) == ["piano"] && grounded [wren] [{ask with load := 400}] == ["Wren"]
-- Without an engine after 100 seconds, nobody reaches the goal.
#guard !(pilot.fly {flight with fails := some (0,100)} trip 1).reached 1

/-! ## Needles, signs and help -/
def cold : Weather := {name := "ice",base := 200,top := 3000,ice := 2,warm := -15}
def frozen : State := (flight cold).hold {throttle := 0.8} 3000 ((flight cold).aloft ⟨0,0,2500⟩ 45 90)
#guard 1.5 < frozen.ice && frozen.held.isSome && (signs (flight cold) frozen 15 5).contains .needle
-- Heat keeps the probe open only if the aircraft has a warm probe.
#guard let f := {flight cold with craft := {wren with probe := true}}; (f.hold {throttle := 0.8,heat := true} 3000 (f.aloft ⟨0,0,2500⟩ 45 90)).held.isNone
#guard (({speed := 1.02} : Gauges).read test high).speed == 1.02*high.even
#guard (({gyro := false} : Gauges).read (flight cold) frozen {bank := 7}).bank == 7
-- The help lets the nose rise only to its limit.
#guard let guarded : Assist := {guard := some 11}
  let s := (List.range 500).foldl (fun s _ => test.step (guarded.apply test s {} {pitch := 1}) s) high
  s.attack < 14 && max s.left s.right < 0.2
-- A pilot who moves only the levers does not finish a flight, also with all help.
#guard !(Pilot.still.fly flight trip 1 {feet := true,trim := true,guard := some 11,level := true,crew := some 50}).safe
#guard ({ending := .lost .struck,seconds := 100,signs := [(.horn,95,99)]} : Log).blind && !({ending := .lost .struck,seconds := 100,signs := [(.horn,80,99)]} : Log).blind && !calm.blind
/-- Three meters over the ground, sinking at `sink` meters per second. -/
def low (sink : Float) : State := let s := test.aloft ⟨0,0,3⟩ 30 0; {s with velocity := {s.velocity with z := -sink}}
-- The soft help pulls against a fast sinking and leaves a slow one to the hand.
#guard 0.2 < (({soft := true} : Assist).apply test (low 3) {} {}).pitch && (({soft := true} : Assist).apply test (low 0.5) {} {}).pitch == 0
#guard (({} : Assist).apply test (low 3) {} {}).pitch == 0

end AirframeTest
