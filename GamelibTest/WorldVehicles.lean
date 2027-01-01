import Gamelib.World
import Gamelib.World.Rules.FightArms
import Gamelib.World.Rules.FightShots
import Gamelib.World.Rules.MatterJoints
import Gamelib.World.Rules.VehiclesAstro
import Gamelib.World.Rules.VehiclesBench
import Gamelib.World.Rules.VehiclesBoards
import Gamelib.World.Rules.VehiclesCaptains
import Gamelib.World.Rules.VehiclesDamage
import Gamelib.World.Rules.VehiclesDrivers
import Gamelib.World.Rules.VehiclesFoils
import Gamelib.World.Rules.VehiclesFuel
import Gamelib.World.Rules.VehiclesGauges
import Gamelib.World.Rules.VehiclesHull
import Gamelib.World.Rules.VehiclesMissions
import Gamelib.World.Rules.VehiclesMotors
import Gamelib.World.Rules.VehiclesPilots
import Gamelib.World.Rules.VehiclesPlans
import Gamelib.World.Rules.VehiclesRace
import Gamelib.World.Rules.VehiclesRider
import Gamelib.World.Rules.VehiclesSense
import Gamelib.World.Rules.VehiclesTours
import Gamelib.World.Rules.VehiclesWeather
import Gamelib.World.Rules.VehiclesWheels

/-! Vehicles are bodies that some small rules push. Each test puts bodies into a world, runs the rules and looks at the places. The last group puts vehicles next to the rules for walking, water,
blows,
seats and trade. -/

open Gamelib Gamelib.World Gamelib.World.Rules Gamelib.World.Rules.Vehicles
open Gamelib.World.Rules.Fight (Attack arms shots)
open Blockout (Vec Frame)

private def block (name : String) (at_ size : Vec) (mass : Float := 0) : Thing := {name,mass,frame := {at_},parts := #[{shape := .box size}]}
private def floor : Thing := block "floor" ⟨0,0,-0.5⟩ ⟨2000,2000,1⟩
private def air (flow : Vec := {}) : Area := {name := "air",kind := "air",at_ := ⟨0,0,2000⟩,size := ⟨100000,100000,4200⟩,density := 1.2,drag := 0.3,flow}
private def sea : Area := {name := "sea",kind := "water",at_ := ⟨0,0,-100⟩,size := ⟨10000,10000,200⟩,density := 1000,drag := 0.1}
private def turned (degrees : Float) (axis : Vec) (at_ : Vec) : Frame := {({} : Frame).turn {} axis degrees with at_}
/-- Orders from a second to another one. -/
private def script (l : List (Float × Float × Order)) : Rule Unit := .of "script" fun w => (l.filter fun (a,b,_) => a ≤ w.time && w.time < b).toArray.map fun (_,_,o) => .order o
private def lever (verb : String) (amount : Float) : Order := {who := 0,verb,amount}
private def one (w : World) (i : Id := 0) : Thing := w.things.getD i default
private def after {σ} (r : Rule σ) (things : Array Thing) (ticks : Nat) (areas : Array Area := #[]) (gravity : Float := 9.8) : World := run r {things,areas,gravity} ticks
private def heading (t : Thing) : Float := Angle.degrees (t.frame.ex.y.atan2 t.frame.ex.x)
private def events {σ} (r : Rule σ) (w : World) (ticks : Nat) (kind : String) : List Event := ((record r w ticks).2.toList.map (·.2)).filter (·.kind == kind)

/-! ## Wheels -/

private def car : Thing := {block "car" ⟨0,0,0.6⟩ ⟨4,1.7,0.6⟩ 1200 with stats := [("car",1)]}
private def carSet : Wheels := {stat := "car",mounts := fourWheels 2.5 1.6 (-0.1) 0.5 1200,aids := 1}
private def drive (l : List (Float × Float × Order)) := wheels [carSet] ++ script l
-- It stands on its springs, drives, and stops. Without the stat it is a crate, and without ground the engine does nothing.
#guard let t := one (after (drive []) #[car,floor] 120); 0.4 < t.at_.z && t.at_.z < 0.6 && t.velocity.length < 0.02
#guard let w := after (drive [(1,8,lever "gas" 1),(8,14,lever "brake" 1)]) #[car,floor] 560; 100 < (one w).at_.x && (one w).velocity.length < 0.1
#guard (one (after (drive [(1,8,lever "gas" 1)]) #[{car with stats := []},floor] 300)).at_.x < 0.1
#guard (one (after (drive [(0,8,lever "gas" 1)]) #[car] 80)).velocity.x == 0
-- The wheel turns it to the left. Ice and water make the way of the brake longer.
#guard 20 < heading (one (after (drive [(1,3,lever "gas" 1),(3,6,lever "steer" 0.3)]) #[car,floor] 180))
#guard let stop (g : Float) (wet : Array Area) := (one (after (drive [(0.5,8,lever "brake" 1)])
    #[{car with velocity := ⟨20,0,0⟩},{floor with parts := #[{shape := .box ⟨2000,2000,1⟩,grip := g}]}] 200 wet)).at_.x
  let wet : Area := {name := "rain",kind := "wet",at_ := {},size := ⟨2000,2000,2⟩}
  stop 1 #[] + 5 < stop 1 #[wet] && stop 1 #[wet] < stop 0.2 #[]
-- The brake holds it on a slope, and without the brake it rolls.
#guard let way (l) := ((one (after (drive l) #[car,{floor with frame := turned 12 ⟨0,1,0⟩ ⟨0,0,-0.5⟩}] 200)).at_ - ⟨0,0,0.6⟩).length
  way [(0,9,lever "brake" 1)] < 1 && 5 < way []
-- A tank gets empty, and then the engine stops.
#guard let w := after (drive [(0,20,lever "gas" 1)]) #[{car with meters := [("fuel",⟨0.01,40,0⟩)]},floor] 400; (one w).level "fuel" == 0 && (one w).velocity.x < 20
#guard let w (s : Float) := after (drive [(0,9,{who := 0,verb := "go",aim := ⟨0,s,0⟩})]) #[{car with velocity := ⟨8,0,0⟩},floor] 300; 60 < heading (one (w 1)) && heading (one (w (-1))) < -60
#guard table [(0,1),(10,3)] 5 == 2 && table [] 5 == 0 && table [(0,1),(10,3)] 99 == 3
#guard (geared [(1000,200),(6000,300)] [3,1] 4 0.3).head?.any (fun p => 7000 < p.2) && (cornering 1 90 10 - 30).abs < 0.01 && stopping 1 20 10 == 20
#guard events (drive [(0,3,lever "gas" 1),(1,3,lever "steer" 1),(1,3,lever "slide" 1)] ++
    slideBoost) {things := #[{car with velocity := ⟨22,0,0⟩,stats := [("car",1),("drifts",1)]},floor]} 200 "drift" != []

/-! ## Wings, propellers and rotors -/

private def bird : Thing where
  name := "bird"
  mass := 1000
  frame := {at_ := ⟨0,0,500⟩}
  velocity := ⟨45,0,0⟩
  parts := #[{shape := .box ⟨7,1.2,1.2⟩},{shape := .box ⟨1.5,10,0.2⟩}]
  stats := [("bird",1)]
private def leg (x y b s : Float) : Mount := {at_ := ⟨x,y,-0.5⟩,long := 1,spring := 35000,damper := 3500,drive := 0,brake := b,steer := s}
private def flight := foils [{stat := "bird",foils := plane 10 15 4.5 3 1.6,body := ⟨0.35,4,5⟩,span := 10}] ++ motors [("bird",#[{at_ := ⟨2,0,0⟩,power := 120000,disk := 2.8,quality := 0.75}])] ++
  wheels [{stat := "bird",mounts := #[leg 1.8 0 0.2 20,leg (-0.5) 1.3 0.4 0,leg (-0.5) (-1.3) 0.4 0],push := [],brake := 6000}]
-- It glides in air and falls like a stone without air. A roll to the right turns it to the right. A long pull ends in a stall.
#guard let fall (a) := 500 - (one (after flight #[bird] 200 a)).at_.z; fall #[air] < 60 && 110 < fall #[]
#guard heading (one (after (flight ++ script [(1,2,{who := 0,verb := "stick",aim := ⟨1,0,0⟩})]) #[bird] 200 #[air])) < -10
#guard let lost (l) := (one (after (flight ++ script l) #[bird] 100 #[air])).at_.z > 0 && 0.5 < (after (flight ++ script l) #[bird] 100 #[air]).stat 0 "stall"
  lost [(1,9,{who := 0,verb := "stick",aim := ⟨0,1,0⟩})] && !lost []
-- The autopilot flies to the north, starts from a strip and lands on it.
private def pilot := flight ++ fly [{stat := "bird"}]
private def strip : Thing := block "strip" ⟨0,0,-0.5⟩ ⟨1000,30,1⟩
#guard let t := one (after (pilot ++ script [(0,30,{who := 0,verb := "go",aim := ⟨0,0.8,0⟩})]) #[bird] 800 #[air]); (heading t - 90).abs < 3 && (t.at_.z - 500).abs < 30
private def parkedBird : Thing := {bird with frame := {at_ := ⟨-450,0,1.4⟩},velocity := {}}
#guard let w := after (pilot ++ script [(0,40,{who := 0,verb := "go",aim := ⟨1,0,0.1⟩})]) #[parkedBird,block "strip" ⟨0,0,-0.5⟩ ⟨3000,30,1⟩] 1000 #[air]
  20 < (one w).at_.z
#guard let t := one (after (pilot ++ script [(0,99,{who := 0,verb := "land",target := some 1})]) #[{bird with frame := {at_ := ⟨-2000,100,100⟩}},strip] 2800 #[air])
  t.at_.x.abs < 500 && t.at_.y.abs < 5 && t.at_.z < 2 && 0.99 < t.frame.ez.z && t.velocity.length < 0.5
-- A body with four rotors hangs, flies and lands. Without air it falls.
private def quad : Thing := {block "quad" ⟨0,0,20⟩ ⟨1,1,0.3⟩ 10 with stats := [("quad",1)]}
private def rotor (x y s : Float) : Motor := {at_ := ⟨0.5*x,0.5*y,0⟩,dir := ⟨0,0,1⟩,power := 900,disk := 0.2,quality := 0.7,stick := ⟨0.1*y,0.1*x,0.1*s⟩,turns := 0.02*s}
private def hang := motors [("quad",#[rotor 1 1 1,rotor 1 (-1) (-1),rotor (-1) 1 (-1),rotor (-1) (-1) 1])] ++ hover [{stat := "quad"}] ++
  script [(4,8,{who := 0,verb := "go",aim := ⟨0,1,0⟩}),(12,90,{who := 0,verb := "land"})]
#guard let t := one (after hang #[quad,floor] 460 #[air]); 50 < t.at_.y && (t.at_.z - 21).abs < 4
#guard let t := one (after hang #[quad,floor] 1000 #[air]); t.at_.z < 0.3 && 0.99 < t.frame.ez.z
#guard (one (after hang #[quad,floor] 200)).at_.z < 1
#guard diskThrust 1000 1.2 1 0 > diskThrust 1000 1.2 1 20 && diskThrust 1000 0 1 0 == 0
-- A parachute works only when it is open.
#guard let fall (open_ : Float) := (one (after (foils [{stat := "c",foils := #[{at_ := ⟨0,0,1⟩,area := 40,slope := 0,stall := 0,fade := 1,opens := some "chute"}]}])
    #[{block "c" ⟨0,0,300⟩ ⟨0.5,0.5,1⟩ 80 with stats := [("c",1)],meters := [("chute",⟨open_,1,0⟩)]}] 200 #[air])).velocity.length
  fall 1 < 8 && 40 < fall 0
#guard let behind (x : Float) := (after slipstream #[{car with velocity := ⟨50,0,0⟩,stats := [("wake",0.4)]},
    {car with frame := {at_ := ⟨-x,0,0.6⟩},velocity := ⟨50,0,0⟩,stats := [("wake",0.4)]}] 1 #[] 0).stat 1 "drag" 1
  behind 8 < 0.8 && behind 90 == 1

/-! ## Ships -/

private def rooms : List Room := [{name := "bow",at_ := ⟨10,0,-1⟩,size := ⟨9,8,4⟩,next := ["mid"]},
  {name := "mid",at_ := ⟨0,0,-1⟩,size := ⟨10,8,4⟩,next := ["bow","aft"]},{name := "aft",at_ := ⟨-10,0,-1⟩,size := ⟨9,8,4⟩,next := ["mid"]}]
private def hull (pumps : Float := 0) : Thing := {block "hull" {} ⟨30,8,6⟩ 700000 with stats := [("hulled",1),("pumps",pumps)]}
private def holed (area : Float) := fluid ++ leaks [("hulled",rooms)] ++ Rule.of "hole" fun w => if w.steps == 20 then #[.fill 0 "hole:bow" area] else #[]
-- A whole hull floats level. A hole lowers the bow, and the pumps win against a small one.
#guard let t := one (after (holed 0) #[hull] 400 #[sea]); t.level "water:bow" == 0 && t.at_.z.abs < 0.3
#guard let t := one (after (holed 0.5) #[hull] 1600 #[sea]); t.frame.ex.z < -0.03 && 30 < t.level "water:bow"
#guard (one (after (holed 0.02) #[hull 0.3] 800 #[sea])).level "water:bow" < 0.1
-- A submarine takes in water, goes down and stays at the depth. Deep water breaks a hull.
private def sub : Thing := {block "sub" ⟨0,0,-10⟩ ⟨60,6,6⟩ 2100000 with stats := [("sub",1),("rate:ballast",0.1)],meters := [("ballast",⟨0.5,1,0⟩)]}
#guard let t := one (after (fluid ++ helm [{stat := "sub"}] ++ tanks [("sub",[({},120)])] ++ levers ++ script [(0,200,{who := 0,verb := "depth",amount := 40})]) #[sub] 4800 #[sea])
  (t.at_.z + 40).abs < 3
#guard let box (z : Float) : Thing := {block "a" ⟨0,0,z⟩ ⟨1,1,1⟩ 1000 with stats := [("crush",50)],meters := [("health",⟨5,5,0⟩)]}
  let harm (z : Float) := (events (pressure ++ mortal) {things := #[box z],areas := #[sea],gravity := 0} 80 "gone").length; harm (-80) == 1 && harm (-30) == 0
-- A boat sails across the wind, and it reaches a place against the wind to and fro.
private def boat : Thing where
  name := "boat"
  mass := 15000
  frame := {at_ := ⟨0,0,0⟩}
  parts := #[{shape := .box ⟨12,3.5,1.6⟩,frame := {at_ := ⟨0,0,0.6⟩}}]
  stats := [("boat",1),("drag",0.1),("sleek",0.5)]
  meters := [("canvas",⟨1,1,0⟩)]
private def keel : Foil := {at_ := ⟨0.3,0,-1.2⟩,normal := ⟨0,1,0⟩,area := 6,slope := 4.5}
private def rudder : Foil := {at_ := ⟨-5.5,0,-0.7⟩,normal := ⟨0,1,0⟩,area := 1,slope := 4,flaps := [⟨"yaw",-25,0,0⟩]}
private def sailing (aim : Vec) := fluid ++ foils [{stat := "boat",foils := #[keel,rudder]}] ++
  canvas [("boat",#[{at_ := ⟨0.3,0,6⟩,area := 70}])] ++ helm [{stat := "boat",close := 45,tack := 30}] ++ levers ++ script [(0,300,{who := 0,verb := "go",aim})]
#guard 100 < (one (after (sailing ⟨0,1,0⟩) #[boat] 1600 #[sea,air ⟨8,0,0⟩])).at_.y
#guard let t := one (after (sailing ⟨-1,0,0⟩) #[boat] 3200 #[sea,air ⟨8,0,0⟩]); t.at_.x < -150 && t.at_.y.abs < 200
#guard (one (after (sailing ⟨0,1,0⟩) #[boat] 800 #[sea,air])).velocity.flat.length < 0.2
-- Two bodies with a rope: the car pulls the crate.
#guard let tow (rope : Float) := (one (after (drive [(1,9,lever "gas" 0.4)] ++ Matter.joints [{name := "rope",kind := .rope}])
    #[{car with ties := [(1,"rope",rope)]},block "crate" ⟨-8,0,0.5⟩ ⟨1,1,1⟩ 100,floor] 320) 1).at_.x
  5 < tow 9 && (tow 0 + 8).abs < 0.1

/-! ## Space -/

private def moons : List Well := [{at_ := ⟨0,0,-20000⟩,radius := 20000,gravity := 2}]
private def ground : Thing := {name := "ground",parts := #[{shape := .ball 20000}],frame := {at_ := ⟨0,0,-20000⟩}}
private def near {σ} (r : Rule σ) (things : Array Thing) (ticks : Nat) : World := run r {things,wells := moons,gravity := 0} ticks
private def moon : Thing := {name := "moon",parts := #[{shape := .ball 20000}],frame := {at_ := ⟨0,0,-20000⟩},stats := [("mu",8e8),("radius",20000)]}
private def ship (p v : Vec) : Thing where
  name := "ship"
  mass := 10000
  frame := turned (-90) ⟨0,1,0⟩ p
  velocity := v
  parts := #[{shape := .box ⟨10,4,4⟩}]
  stats := [("ship",1),("gyro",40),("steadies",1),("jets",1),("empty",4000),("full",10000)]
  meters := [("fuel",⟨6000,6000,0⟩)]
private def space := weighs ++ gyro ++ motors [("ship",#[{at_ := ⟨-5,0,0⟩,thrust := 80000,exhaust := 3000}])] ++ jets ++ astro [{stat := "ship",power := 8}]
private def path (w : World) : Orbit := orbit 8e8 ((one w).at_ - ⟨0,0,-20000⟩) (one w).velocity
-- From the ground to a round orbit. Without fuel the ship stays down.
#guard let w := near (space ++ script [(1,300,{who := 0,verb := "orbit",amount := 3000})]) #[ship ⟨0,0,5⟩ {},ground] 6000; 22700 < (path w).low && (path w).high < 23100
#guard (one (near (space ++ script [(1,99,{who := 0,verb := "orbit",amount := 3000})]) #[{ship ⟨0,0,5⟩ {} with meters := [("fuel",⟨0,6000,0⟩)]},ground] 400)).at_.z < 6
#guard let t := one (near (space ++ impacts ++ mortal ++ script [(1,99,{who := 0,verb := "land"})])
    #[{ship ⟨0,0,2000⟩ ⟨60,0,0⟩ with stats := (ship {} {}).stats ++ [("brittle",100),("tough",4)],meters := [("fuel",⟨6000,6000,0⟩),("health",⟨1,1,0⟩)]},ground] 3200)
  !t.gone && t.velocity.length < 0.1 && t.at_.z < 10
#guard let w := after (space ++ script [(0,200,{who := 0,verb := "dock",target := some 1})]) #[ship {} {},{block "b" ⟨1000,200,100⟩ ⟨20,20,20⟩ 1e6 with velocity := ⟨5,0,0⟩}] 6000 #[] 0
  ((one w).at_ - (one w 1).at_).length < 30 && ((one w).velocity - ⟨5,0,0⟩).length < 1
-- The formula and the steps agree, and a flight of Lambert reaches its goal.
#guard let w := after planets #[{ship {} ⟨250,0,0⟩ with frame := {at_ := ⟨0,0,5000⟩}},moon] 4000 #[] 0
  let (p,_) := coast 8e8 ⟨0,0,25000⟩ ⟨250,0,0⟩ 100; ((one w).at_ - ⟨0,0,-20000⟩ - p).length < 30
#guard (lambert 8e8 ⟨25000,0,0⟩ ⟨0,30000,0⟩ 200).any fun (v,_) => ((coast 8e8 ⟨25000,0,0⟩ v 200).1 - ⟨0,30000,0⟩).length < 1
#guard (lambert 8e8 ⟨25000,0,0⟩ ⟨-25000,0,0⟩ 200).isNone && ((escape 8e8 100)/(circular 8e8 100) - 1.41421356).abs < 1e-6
#guard let (a,b,t) := transfer 8e8 25000 30000; 0 < a && 0 < b && (t - orbitPeriod 8e8 27500/2).abs < 1e-6
#guard deltaV 3000 2 1 > 2000 && (swing 8e8 30000 ⟨100,0,0⟩ ⟨0,0,1⟩).length - 100 < 1e-6
-- Fast air burns a body.
#guard let hot (v : Float) := (after (reentry ++ mortal)
    #[{block "a" ⟨0,0,1000⟩ ⟨1,1,1⟩ 1000 with velocity := ⟨v,0,0⟩,stats := [("flux",1e5)],meters := [("health",⟨1,1,0⟩)]}] 40 #[air] 0).all.isEmpty; hot 3000 && !hot 100
-- Power moves from sink to sink, and no sink gets lost.
#guard sharePart [("a",2),("b",3),("c",1)] "a" == [("a",3),("b",2),("c",1)] && sharePart [("a",2)] "z" == [("a",2)]
example (l : List (String × Nat)) : (sharePart l "a").map (·.1) = l.map (·.1) := sharePart_names l "a"
#guard let w := after (reactor [("a",1),("b",1)]) #[{block "s" {} ⟨1,1,1⟩ 1 with stats := [("reactor",10)],meters := [("share:a",⟨3,9,0⟩),("share:b",⟨1,9,0⟩),("a",⟨0,99,0⟩),("b",⟨0,99,0⟩)]}] 40 #[] 0
  ((one w).level "a" - 7.5).abs < 0.01 && ((one w).level "b" - 2.5).abs < 0.01

/-! ## Boards -/

private def board : Thing where
  name := "board"
  mass := 80
  frame := {at_ := ⟨0,0,0.25⟩}
  velocity := ⟨8,0,0⟩
  parts := #[{shape := .box ⟨0.8,0.3,0.1⟩},{shape := .box ⟨0.4,0.4,1⟩,frame := {at_ := ⟨0,0,0.55⟩}}]
  stats := [("board",1),("gyro",400),("gyroforce",4000),("steadies",1),("pop",5),("tricks",1),("grinds",1)]
  meters := [("score",⟨0,1e9,0⟩)]
private def skate := wheels [{stat := "board",mounts := fourWheels 0.6 0.3 (-0.05) 0.2 80,push := [],back := 0}] ++ gyro ++ pops ++ tricks ++ grinds ++ chains
private def spin (until_ : Float) := skate ++ script [(1,1.02,lever "jump" 1),(1.05,until_,{who := 0,verb := "stick",aim := ⟨0,0,1⟩})]
-- A full turn is a trick, and a quarter of a turn is a fall. The name comes from the real turn.
#guard (events (spin 1.9) {things := #[board,floor]} 400 "trick").map (·.what) == ["360"] && (one (after (spin 1.9) #[board,floor] 400)).level "score" == 350
#guard events (spin 1.28) {things := #[board,floor]} 200 "botched" != [] && (one (after (spin 1.28) #[board,floor] 400)).level "score" == 0
#guard events (skate ++ script [(1,2,{who := 0,verb := "stick",aim := ⟨0,0,1⟩})]) {things := #[board,floor]} 200 "trick" == []
-- On a rail it slides along it while the order lasts.
private def slide (stat : String) : World := {things := #[board,floor,{block "rail" ⟨15,0,0.3⟩ {} with parts := #[{shape := .box ⟨12,0.15,0.6⟩,grip := 0.1}],stats := [(stat,1)]}]}
private def hop := skate ++ script [(0.5,0.52,lever "jump" 1),(0.6,3.5,lever "grind" 1)]
#guard (events hop (slide "rail") 200 "ground").any (5 < ·.amount) && events hop (slide "wall") 200 "ground" == []
#guard (AirTurns.name {who := 0,from_ := {},top := 0,turns := ⟨0,350,170⟩}) == "180 flip" && (AirTurns.name {who := 0,from_ := {},top := 0}) == "air"

/-! ## Damage, senses and weather -/

#guard let hurt (v : Float) := (one (after (impacts ++ mortal ++ breakage [{stat := "brittle",name := "front",at_ := ⟨2,0,0⟩,reach := 2,slows := [("drive",0.2)]}])
    #[{car with velocity := ⟨v,0,0⟩,stats := [("brittle",5),("tough",4)],meters := [("health",⟨100,100,0⟩)]},block "wall" ⟨4,0,1⟩ ⟨1,9,4⟩] 40 #[] 0))
  (hurt 15).level "health" < 60 && (hurt 15).level "part:front" < 0.1 && (hurt 2).level "health" == 100 && (hurt 2).level "part:front" == 1
#guard let bears (g : Float) := (after (strain ++ mortal ++ Rule.of "pull" fun _ => #[.push 0 ⟨100,0,0⟩])
    #[{block "a" {} ⟨1,1,1⟩ 1 with stats := [("gees",g)],meters := [("health",⟨1,1,0⟩)]}] 40 #[] 0).all.size
  bears 5 == 0 && bears 20 == 1
private def listen (noise z : Float) (ping : Bool := false) (side : String := "y") : List Event :=
  let layers : Array Area := #[{name := "warm",kind := "water",at_ := ⟨0,0,-25⟩,size := ⟨20000,20000,50⟩,density := 1000},
    {name := "cold",kind := "water",at_ := ⟨0,0,-150⟩,size := ⟨20000,20000,200⟩,density := 1001}]
  let a : Thing := {block "a" ⟨0,0,-20⟩ ⟨20,4,4⟩ 3e5 with side := "x",stats := [("ears",1),("noise",90)]}
  let b : Thing := {block "b" ⟨2000,0,z⟩ ⟨20,4,4⟩ 3e5 with side := side,stats := [("noise",noise),("echo",15)]}
  events (sonar [{stat := "ears",ping := 200}] ++ script (if ping then [(1,1.02,lever "ping" 1)] else [])) {things := #[a,b],areas := layers,gravity := 0} 2400 "contact"
-- A loud ship is heard, a quiet one and one below the layer are not. A ping finds the quiet one with a small error.
#guard 20 < (listen 130 (-20)).length && (listen 120 (-90)).length < (listen 120 (-20)).length && (listen 80 (-20)).isEmpty
#guard (listen 80 (-20) true).any fun e => e.what == "ping" && (e.at_ - ⟨2000,0,-20⟩).length < 200
-- The weather blows a body away, and a calm one does not. Ice grows only in its area.
#guard let blown (sky : String) := (one (after (fluid ++ weather [{name := "calm"},{name := "storm",wind := ⟨25,0,0⟩,gusts := 0.3,waves := 2}])
    #[{block "a" ⟨0,0,50⟩ ⟨2,2,2⟩ 5 with facts := [("sky",sky)]}] 80 #[air])).at_.x
  3 < blown "storm" && blown "calm" == 0
#guard let ice (kind : String) := (one (after icing
    #[{block "a" {} ⟨1,1,1⟩ 1 with meters := [("ice",⟨0,50,0⟩)]}] 2400 #[{name := "c",kind := kind,at_ := {},size := ⟨9,9,9⟩}] 0)).level "ice"; (ice "icing" - 1).abs < 0.01 && ice "air" == 0
#guard let z (n : Nat) := ((after (tide "sea" 2 100) #[] n #[sea]).areas.getD 0 default).at_.z; (z 1000 + 99).abs < 0.02 && (z 3000 + 101).abs < 0.02

-- A strip pushes what is on it. A service fills a tank only while the vehicle stands.
#guard let fast (x : Float) := (one (after pads #[block "a" ⟨x,0,0⟩ ⟨1,1,1⟩ 5] 40 #[{name := "p",kind := "pad",at_ := {},size := ⟨99,9,9⟩,flow := ⟨2,0,0⟩}] 0)).velocity.x
  (fast 0 - 2).abs < 0.1 && fast 90 == 0
#guard let filled (v : Float) := (one (after (pits [("fuel",5)])
    #[{block "a" {} ⟨1,1,1⟩ 5 with velocity := ⟨v,0,0⟩,meters := [("fuel",⟨0,40,0⟩)]}] 40 #[{name := "p",kind := "pit",at_ := {},size := ⟨99,9,9⟩}] 0)).level "fuel"
  (filled 0 - 5).abs < 0.01 && filled 9 == 0
-- A bike with two wheels in a line stands by the hands of its rider. Without them it falls over.
#guard let up (steady_ : Float) := (one (after (wheels [{stat := "bike",mounts := #[{at_ := ⟨0.7,0,-0.1⟩,spring := 20000,damper := 1500},{at_ := ⟨-0.7,0,-0.1⟩,spring := 20000,damper := 1500}]}] ++
    steady)
    #[{block "bike" ⟨0,0,0.7⟩ ⟨1.8,0.3,0.5⟩ 200 with frame := turned 5 ⟨1,0,0⟩ ⟨0,0,0.7⟩,stats := [("bike",1),("steady",steady_)]},floor] 200)).frame.ez.z
  0.99 < up 4000 && up 0 < 0.9
-- A hard touch throws off a rider with a weak hold.
#guard let rider (hold : Float) : Thing := {block "a" ⟨0,0,1.5⟩ ⟨0.5,0.5,1⟩ 70 with on := some (0,{at_ := ⟨0,0,1⟩}),ties := [(0,"seat",1)],stats := [("hold",hold)]}
  let sits (hold : Float) := (events unseat {things := #[{car with velocity := ⟨15,0,0⟩},rider hold,block "wall" ⟨4,0,1⟩ ⟨1,9,4⟩],gravity := 0} 20 "unseated").length
  sits 8 == 1 && sits 40 == 0

/-! ## Races -/

private def gate (n : Nat) (x y head : Float) : Thing where
  name := s!"gate {n}"
  solid := false
  frame := turned head ⟨0,0,1⟩ ⟨x,y,1⟩
  parts := #[{shape := .box ⟨0.5,16,8⟩}]
  facts := [("course","c")]
  stats := [("gate",n.toFloat)]
private def gates := #[gate 1 60 0 0,gate 2 100 40 90,gate 3 60 80 180,gate 4 (-60) 80 180,gate 5 (-100) 40 (-90),gate 6 (-60) 0 0]
private def racing (y : Float) (mind : String) (x : Float) : Thing := {car with name := mind,frame := {at_ := ⟨x,y,0.6⟩},facts := [("course","c"),("mind",mind)]}
private def track := wheels [carSet] ++ race {laps := 2,start := 1} ++ racers [{name := "good"},{name := "slow",trust := 0.5,wobble := 4}]
-- Two drivers go around a wall, and the better one wins. Nobody passes a gate before the start.
#guard let l := events track {things := #[racing 2 "good" (-56),racing (-2) "slow" (-62),floor,block "wall" ⟨0,80,1⟩ ⟨2,8,3⟩] ++ gates} 3200 "finish"
  l.map (·.who) == [some 0,some 1] && l.all fun e => 50 < e.amount && e.amount < 76
-- A body that is faster than a gate is thick still counts, with the time between two ticks. Beside the gate it does not.
#guard let pass (y : Float) (c : Contest) := (after (race c) #[{block "a" ⟨0,y,0⟩ ⟨1,1,1⟩ 1 with velocity := ⟨400,0,0⟩,facts := [("course","c")]},gate 1 50 0 0] 20 #[] 0)
  (one (pass 0 {})).level "gates" == 1 && (one (pass 12 {})).level "gates" == 0 && (one (pass 12 {penalty := some 5})).level "gates" == 1
#guard (events (race {}) {things := #[{block "a" ⟨0,0,0⟩ ⟨1,1,1⟩ 1 with velocity := ⟨400,0,0⟩,facts := [("course","c")]},gate 1 50 0 0],gravity := 0} 20 "finish").map (·.amount) == [0.125]
#guard (crosses (gate 1 0 0 0) ⟨-1,0,0⟩ ⟨1,0,0⟩).any (·.2) && (crosses (gate 1 0 0 0) ⟨1,0,0⟩ ⟨-1,0,0⟩).isNone
-- A hunter aims ahead of a moving enemy, and it does not fire at a friend.
#guard (leadShot ⟨100,0,0⟩ ⟨0,10,0⟩ 100).any (fun (d,t) => 0.09 < d.y && d.y < 0.11 && 1 < t && t < 1.01) && (leadShot ⟨100,0,0⟩ ⟨200,0,0⟩ 100).isNone
#guard let fires (side : String) := ((after (hunters [{name := "h",free := true}])
    #[{block "a" {} ⟨4,4,4⟩ 10 with side := "x",facts := [("mind","h")]},{block "b" ⟨200,0,0⟩ ⟨4,4,4⟩ 10 with side}] 3 #[] 0).orders.filter (·.verb == "fire")).size
  fires "y" == 1 && fires "x" == 0

/-! ## Gears, tires and stops -/

private def box : Gears := {torque := [(1000,250),(3000,350),(6000,350),(7000,300)],ratios := [3.5,2.2,1.6,1.2,1]}
private def boxed (aids : Float) (l : List (Float × Float × Order)) := wheels [{carSet with mounts := fourWheels 2.5 1.6 (-0.1) 0.5 1200,aids,box := some box}] ++ script l
-- The gears change on the way up and on the way down. Without the aids the wheels spin, so the car is slower. The open clutch takes the force away.
#guard (events (boxed 1 [(0,9,lever "gas" 1),(9,14,lever "brake" 1)]) {things := #[car,floor]} 560 "shift").map (·.amount) == [2,3,4,3,2,1]
#guard let way (aids : Float) (l) := (one (after (boxed aids l) #[car,floor] 160)).at_.x
  40 < way 1 [(0,9,lever "gas" 1)] && way 0 [(0,9,lever "gas" 1)] + 5 < way 1 [(0,9,lever "gas" 1)] && (way 1 [(0,9,lever "gas" 1),(0,9,lever "clutch" 1)]).abs < 1 &&
      way 1 [(0,9,lever "gas" (-1))] < -10
#guard let gear (manual : Float) := (after (boxed 1 [(0,9,lever "gas" 1),(0,9,lever "gear" 1)]) #[{car with stats := [("car",1),("manual",manual)]},floor] 280).stat 0 "gear"; gear 1 == 1 && 2 ≤ gear 0
-- A longer change of the gear costs way.
#guard let way (shift : Float) := (one (after (wheels [{carSet with box := some {box with shift}}] ++ script [(0,9,lever "gas" 1)]) #[car,floor] 300)).at_.x; way 0.8 + 3 < way 0.1
-- Each tire has its own heat and wear: the driven one that spins suffers most.
#guard let t := one (after (boxed 0 [(0,9,lever "gas" 1)]) #[{car with meters := [("tread:0",⟨1,1,0⟩),("tread:2",⟨1,1,0⟩),("tire:0",⟨80,500,0⟩),("tire:2",⟨80,500,0⟩)]},floor] 160)
  t.level "tread:2" < t.level "tread:0" && t.level "tire:0" + 2 < t.level "tire:2" && t.level "tread:0" ≤ 1
private def book : Book := {lap := 90,tires := [{name := "soft",wet := 20,wear := [(0,0),(10,1),(20,4)],most := 25},{name := "hard",dry := 0.8,wet := 20,wear := [(0,0),(40,2)]},
    {name := "rain",dry := 8}],load := 0.03,burn := 2}
-- A short race needs no stop, a long one does, and the rule for two kinds makes one. On old soft tires in the rain the plan stops at once.
#guard (book.plan 10).any (fun (p : PitPlan) => p.stints == [("soft",10)]) && (book.plan 60).any (fun (p : PitPlan) => 1 < p.stints.length && (p.stints.map (·.2)).sum == 60)
#guard ({book with kinds := 2}.plan 10).any (fun (p : PitPlan) => p.stints.length == 2) && (book.plan 10 (some ("soft",5,100)) true).any (fun (p : PitPlan) => p.stints.take 2 == [("soft",0),
    ("rain",10)])
#guard ({book with tires := [{name := "a",most := 5}],loss := 20}.plan 12).any (fun (p : PitPlan) => p.stints.length == 3) && ({book with tires := []}.plan 3).isNone
-- Fuel for three laps asks for a stop within three laps.
#guard ({book with pour := 10}.plan 20 (some ("hard",0,6.5))).any fun (p : PitPlan) => p.stints.head?.any fun (q : String × Nat) => q.2 ≤ 3
#guard let t := book.field 10 #[(0.3,[("hard",10)]),(0,[("hard",10)]),(-1.5,[("hard",10)])]; t.getD 1 0 > t.getD 0 0 && t.getD 2 0 < t.getD 0 0
-- The chief calls the car in when it rains, the driver stops, and the car leaves with other tires and with fuel.
private def rainy : List (String × Meter) := [("fuel",⟨30,60,0⟩),("tread",⟨0.9,1,0⟩)]
private def service := wheels [carSet] ++ race {laps := 4} ++ racers [{name := "good",trust := 0.6,top := 25}] ++ stops {book with pour := 10} 5 ++ fits 2 ++ pits [("fuel",10)]
private def serviced (wet : Bool) := (record service {things := #[{racing 0 "good" (-20) with stats := [("car",1),("plans",1)],meters := rainy,facts := [("course","c"),("mind","good"),("tire",
    "hard")]},floor] ++ gates
                                                      areas := #[{name := "pit",kind := "pit",at_ := ⟨-60,-25,0⟩,size := ⟨30,8,9⟩}] ++ if wet
                                                          then #[{name := "rain",kind := "wet",at_ := {},size := ⟨999,999,3⟩}] else #[]} 3000)
#guard let (w,l) := serviced true; (l.toList.map (·.2)).any (fun e => e.kind == "fitted" && e.what == "rain") && (one w).fact? "tire" == some "rain" && 0.95 < (one w).level "tread" &&
    7 < (one w).level "gates"
#guard let (w,l) := serviced false; l.all (·.2.kind != "fitted") && (one w).fact? "tire" == some "hard"
-- Who moves before the start gets seconds. A shorter way with the same number of a gate counts too.
#guard let early (v : Float) := events (race {start := 2,early := some 5}) {things := #[{block "a" {} ⟨1,1,1⟩ 1 with velocity := ⟨v,0,0⟩,facts := [("course","c")]},gate 1 100 0 0],gravity := 0} 480
  (early 10 "early").length == 1 && (early 0 "early").isEmpty && ((early 10 "finish").map (·.amount)).all (fun x => (x - 13).abs < 0.3) && !(early 10 "finish").isEmpty
#guard (events (race {}) {things := #[{block "a" {} ⟨1,1,1⟩ 1 with velocity := ⟨40,0,0⟩,facts := [("course","c")]},gate 1 50 300 0,gate 1 60 0 0,gate 2 90 0 0],gravity := 0} 200 "finish").length == 1

/-! ## Gauges, warnings and whole flights -/

private def thin : Thing := {name := "p",frame := {at_ := ⟨0,0,-1e6⟩},stats := [("air",1.2),("radius",1e6),("airscale",2000),("airtop",50000)]}
private def shows (facts : List (String × String)) : Float :=
  (one (after (gauges "g" [{name := "speed",reads := .speed},{name := "height",reads := .height}])
      #[{block "a" ⟨0,0,1000⟩ ⟨1,1,1⟩ 10 with velocity := ⟨60,0,60⟩,stats := [("g",1)],facts},thin] 400 #[] 0)).level "gauge:speed"
-- On the way up into thin air the gauge shows less and less. With a closed probe it shows more, and a dead one shows zero.
#guard shows [] < 70 && 90 < shows [("fault:speed","blocked")] && shows [("fault:speed","dead")] == 0 && 60 < shows [("fault:speed","stuck")]
#guard let rings (z v : Float) := (events (warnings [("ground",.ground 5),("sink",.sink 10 200),("fuel",.low "fuel" 0.2),("fast",.fast 0.9)])
      {things := #[{block "a" ⟨0,0,z⟩ ⟨1,1,1⟩ 10 with velocity := ⟨0,0,-v⟩,stats := [("warns",1),("never",50)],meters := [("fuel",⟨5,9,0⟩)]},floor],
          areas := #[air],gravity := 0} 10 "warning").map (·.what)
  rings 100 30 == ["ground","sink"] && rings 100 1 == [] && rings 1500 60 == ["fast"]
-- A gauge that shows too little makes the autopilot fly too fast, and one that shows too much makes it stall. A pilot who doubts does not believe it.
#guard let flies (shown doubt : Float) := (one (after (pilot ++ script [(0,90,{who := 0,verb := "go",aim := ⟨0.8,0,0⟩})])
      #[{bird with stats := [("bird",1),("doubts",doubt)],meters := [("gauge:speed",⟨shown,99,0⟩)]}] 1200 #[air])).velocity.length
  flies 99 0 + 5 < flies 99 0.3
private def island := block "island" ⟨0,0,-2⟩ ⟨30000,30000,2⟩
private def field (at_ : Vec) : Thing := {block "field" at_ ⟨1000,30,1⟩ with stats := [("strip",1)]}
private def mission := pilot ++ airmen [{name := "a",climb := 6}]
private def crew (fuel : Float) (at_ v : Vec) (to : Nat) : Thing := {bird with frame := {at_},velocity := v,facts := [("mind","a"),("to",toString to)],meters := [("fuel",⟨fuel,100,0⟩)]}
private def log (w : World) (ticks : Nat) : List (String × String × Option Id) := (((record mission w ticks).2.toList.map (·.2)).filter fun e => ["around","divert",
    "touchdown"].contains e.kind).map fun e => (e.kind,e.what,e.whom)
-- It takes off, goes around the hill and lands on the other strip.
#guard log {things := #[crew 100 ⟨-450,0,1.4⟩ {} 2,field ⟨0,0,-0.5⟩,field ⟨5000,1000,-0.5⟩,island,block "hill" ⟨2500,500,200⟩ ⟨400,500,400⟩],areas := #[air]} 8000 == [("touchdown","",some 2)]
-- Something stands on the strip: the pilot goes around, and then flies to another strip. With little fuel it takes the nearest one at once.
#guard log {things := #[crew 100 ⟨-2500,0,120⟩ ⟨45,0,0⟩ 1,field ⟨0,0,-0.5⟩,field ⟨4000,500,-0.5⟩,island,block "cow" ⟨-300,0,1⟩ ⟨2,2,2⟩ 300],areas := #[air]} 16000 ==
  [("around","blocked",some 1),("around","blocked",some 1),("divert","approach",some 2),("touchdown","",some 2)]
#guard (log {things := #[crew 10 ⟨0,0,500⟩ ⟨45,0,0⟩ 1,field ⟨9000,0,-0.5⟩,field ⟨-3000,0,-0.5⟩,island],areas := #[air]} 400) == [("divert","fuel",some 2)]
#guard let high (ice : Float) := (one (after (pilot ++ script [(0,30,{who := 0,verb := "go",aim := ⟨1,0,0.1⟩})])
    #[{bird with meters := [("ice",⟨ice,50,0⟩)]}] 1000 #[air])).at_.z; high 20 + 40 < high 0

/-! ## Crews, captains and shots under water -/

private def crewed (order : Order) := fluid ++ leaks [("hulled",rooms)] ++ ride ++ script [(1,20,order)]
private def wetHull : Thing := {hull 0.5 with stats := [("hulled",1),("pumps",0.5),("mends",0.01),("seats",3)],meters := [("water:bow",⟨20,200,0⟩),("hole:bow",⟨0.05,9,0⟩),("water:mid",⟨0,200,0⟩)]}
private def sailor : Thing := {block "s" ⟨0,0,3.5⟩ ⟨0.5,0.5,1⟩ 70 with on := some (0,{at_ := ⟨0,0,3.5⟩}),ties := [(0,"seat",2)]}
-- The crew pumps and mends. Without orders the pumps work at the fullest room, and a hole stays. An open hatch below the water lets it in.
#guard let level (o : Order) (m : String) := (one (after (crewed o) #[wetHull,sailor] 400 #[sea])).level m
  level {who := 1,verb := "mend",what := "bow"} "hole:bow" == 0 && level {who := 1,verb := "wave"} "hole:bow" == 0.05 &&
  level {who := 1,verb := "pump",what := "bow"} "water:bow" + 3 < level {who := 1,verb := "pump",what := "mid"} "water:bow"
#guard let water (z : Float) := (one (after (fluid ++ leaks [("hulled",[{name := "mid",at_ := {},size := ⟨10,8,4⟩,hatch := some (⟨0,0,z⟩,1)}])])
    #[hull] 400 #[sea])).level "water:mid"; 10 < water (-1) && water 3 == 0
-- A seat of the crew shares the power of the reactor.
#guard let w := (after (ride ++ reactor [("a",1),("b",1)] ++ script [(0.1,0.12,{who := 1,verb := "share",what := "b"})])
    #[{block "s" {} ⟨9,9,9⟩ 1 with stats := [("reactor",10),("seats",3)],meters := [("share:a",⟨3,9,0⟩),("share:b",⟨1,9,0⟩),("a",⟨0,99,0⟩),("b",⟨0,99,0⟩)]},sailor] 20 #[] 0)
  (one w).level "share:a" == 2 && (one w).level "share:b" == 2
-- A generator fills the battery from fuel, and it needs air.
#guard let full (a : Array Area) := (one (after (generators [{stat := "g",uses := 0.1,gives := 5,breath := 1}])
    #[{block "a" {} ⟨1,1,1⟩ 1 with stats := [("g",1)],meters := [("fuel",⟨9,9,0⟩),("battery",⟨0,50,0⟩)]}] 80 a 0)).level "battery"
  (full #[air] - 10).abs < 0.3 && full #[] == 0
private def vessel (name side mind task : String) (at_ : Vec) : Thing where
  name
  side
  mass := if name == "sub" then 888000 else 450000
  frame := {at_}
  parts := #[{shape := .box ⟨30,6,5⟩,frame := {at_ := ⟨0,0,if name == "sub" then 0.3 else 1⟩}}]
  facts := [("mind",mind),("task",task)]
  stats := [(name,1),("sleek",0.05),("drag",0.5),("ears",1),("noise",100),("noise:way",110),("crush",150),("rate:ballast",0.1),("fish",1),("charge",1)]
  meters := [("health",⟨100,100,0⟩)] ++ if name == "sub" then [("ballast",⟨0.5,1,0⟩)] else []
private def blade : Array Motor := #[{at_ := ⟨-15,0,-1⟩,power := 2e6,disk := 5,quality := 0.7}]
private def plates : Array Foil := #[{at_ := ⟨0,0,-1⟩,normal := ⟨0,1,0⟩,area := 40,slope := 3},{at_ := ⟨-14,0,-1⟩,normal := ⟨0,1,0⟩,area := 6,slope := 4,flaps := [⟨"yaw",-25,0,0⟩]}]
private def afloat := fluid ++ motors [("boat",blade),("sub",blade)] ++ foils [{stat := "boat",foils := plates},{stat := "sub",foils := plates}] ++ helm [{stat := "boat"},{stat := "sub"}] ++
    tanks [("sub",[({},25)])] ++ levers ++
  sonar [{stat := "ears",ping := 200}] ++ captains [{name := "hunter",top := 18,deep := 6,pings := 20,drop := "charge"},{name := "trader",top := 18,deep := 6,cell := 200},
      {name := "wolf",top := 18,deep := 15,scope := 15,arm := "fish",shot := 20,range := 1500}]
/-- A torpedo is a slow shot that turns after a target for a long time. A depth charge sinks and bursts near a hull. The rule `shots` needs no word about water. -/
private def torpedoes := arms [{name := "fish",shot := "fish",every := 60},{name := "charge",shot := "charge",every := 2}] ++
    shots [{name := "fish",amount := 80,kind := "blast",speed := 20,life := 60,density := 1e9,near := 5,blast := 10,flight := .homing 15 300,harm := 100},
  {name := "charge",kind := "blast",speed := 4,life := 30,density := 1e9,near := 12,blast := 20,harm := 60}] ++ mortal
-- From a submarine at 15 meters, a torpedo meets a ship that does not listen. One that listens turns away from it.
#guard let sunk (mind : String) (ticks : Nat) := (record (afloat ++
    torpedoes) {things := #[vessel "boat" "x" mind "go 9000 0" {},vessel "sub" "y" "wolf" "stalk 900 500 400" ⟨900,500,-15⟩],areas := #[sea]} ticks).2.toList.map (·.2)
  let l := sunk "trader" 6000
  (sunk "none" 6000).any (fun e => e.kind == "gone" && e.who == some 0) && l.any (·.kind == "launched") && l.all (·.kind != "gone")
-- The hunter pings, runs over the submarine and drops charges. A friend at the same place is safe.
#guard let hunts (side : String) := ((record (afloat ++ torpedoes) {things := #[vessel "boat" "x" "hunter" "patrol 0 0 500" {},vessel "sub" side "none" "stay" ⟨600,100,-50⟩],areas := #[sea]}
    7000).2.toList.map (·.2)).any fun e => e.kind == "gone" && e.who == some 1
  hunts "y" && !hunts "x"
private def shore : Thing := block "shore" ⟨1000,0,-95⟩ ⟨400,3000,210⟩
-- The chart goes around the land, and a wall from side to side has no way. The captain follows it and keeps enough water below.
#guard let way (long : Float) := chartWay (sailing {things := #[{shore with parts := #[{shape := .box ⟨400,long,210⟩}]}],areas := #[{sea with size := ⟨6000,8000,200⟩}]} 6 8) {} ⟨2500,0,0⟩ 200 8
  (way 3000).any (fun (l,s) => l.any (1500 < ·.y.abs) && 400 < s && s < 600) && (way 9000).isNone
#guard (events afloat {things := #[vessel "boat" "x" "trader" "go 2500 0" {},shore],areas := #[sea]} 18000 "arrived").length == 1
#guard let t := after afloat #[vessel "boat" "x" "trader" "go 9000 0" {},
    vessel "boat" "x" "trader" "escort 0 -100 50" ⟨-300,-100,0⟩] 8000 #[sea]; ((one t 1).at_ - (one t).at_ - ⟨-100,50,0⟩).length < 60
#guard let w : World := {things := #[shore],areas := #[sea]}; (waterDepth w {}).any (150 < ·) && (waterDepth w ⟨1000,0,0⟩).isNone && (profile w {} ⟨2000,0,0⟩ 4).map (·.2) == [10]
#guard refuge {areas := #[{sea with name := "warm",at_ := ⟨0,0,-25⟩,size := ⟨999,999,50⟩},{sea with name := "cold",at_ := ⟨0,0,-125⟩,size := ⟨999,999,150⟩}]} 0 {} == 65
#guard searchSquare {} 10 0 == ⟨5,5,0⟩ && searchSquare {} 10 2 == ⟨-5,-5,0⟩ && (searchLanes {} ⟨100,40,0⟩ 20).length == 4
-- A hunter goes to its enemy and keeps the distance. When it is weak, it flees.
#guard let goes (health x : Float) := ((after (hunters [{name := "h",near := 50}])
    #[{block "a" {} ⟨4,4,4⟩ 10 with side := "x",facts := [("mind","h")],meters := [("health",⟨health,100,0⟩)]},{block "b" ⟨x,0,0⟩ ⟨4,4,4⟩ 10 with side := "y"}] 3 #[] 0).order? 0 "go").map (·.aim)
  (goes 100 200).any (0.9 < ·.x) && (goes 10 200).any (·.x < -0.9) && (goes 100 30).any (0.5 < ·.y.abs)

-- A gunner on another seat shoots and does not steer.
#guard let w := after (hunters [{name := "h",free := true}]) #[{block "a" {} ⟨9,9,1⟩ 10 with side := "x"},{block "d" ⟨2,0,1⟩ ⟨1,1,1⟩ 1 with side := "x",on := some (0,{}),ties := [(0,"seat",1)]},
    {block "g" ⟨-2,0,1⟩ ⟨1,1,1⟩ 1 with side := "x",on := some (0,{at_ := ⟨-2,0,1⟩}),ties := [(0,"seat",2)],facts := [("mind","h")]},{block "b" ⟨0,90,0⟩ ⟨4,4,4⟩ 10 with side := "y"}] 3 #[] 0
  w.orders.map (·.verb) == #["fire"]
-- The harm of a crash comes from the side of the touch.
#guard let hits (r : Rule Unit) (stat : String) := (run r
    {things := #[{car with velocity := ⟨15,0,0⟩,stats := [("brittle",5),(stat,8)]},block "wall" ⟨4,0,1⟩ ⟨1,9,4⟩],gravity := 0} 40 fun w => !w.hits.isEmpty).hits
  !(hits impacts "tough").isEmpty && (hits impacts "tough").all fun h => h.origin.any (1 < ·.x)

/-! ## Farther through space -/

-- Around a planet up is everywhere away from it: a car drives on its side and on its lower half.
#guard let t := one (run (wheels [carSet] ++ script [(1,4,lever "gas" 1)])
    {things := #[{car with frame := turned 180 ⟨1,0,0⟩ ⟨0,0,-200.6⟩},{name := "ball",parts := #[{shape := .ball 200}]}],wells := [{at_ := {},radius := 200}],gravity := 0} 160)
  (t.at_.length - 200.5).abs < 0.3 && 15 < t.at_.x && 0.99 < t.frame.ez.dot t.at_.unit
-- The mass follows the fuel, and an empty stage falls off. The second engine starts after it. `assist` stops a ship without an order.
#guard let staged (n : Nat) := (after (weighs ++ motors [("r",#[{thrust := 20000,exhaust := 2000,fuel := "fuel1"},{thrust := 5000,exhaust := 2000,fuel := "fuel2",after := some "fuel1"}])] ++
    script [(0,99,lever "gas" 1)])
    #[{block "r" {} ⟨1,1,1⟩ 1000 with stats := [("r",1),("empty",100),("dry:fuel1",300)],meters := [("fuel1",⟨50,50,0⟩),("fuel2",⟨100,100,0⟩)]}] n #[] 0)
  (one (staged 20)).mass > 544 && (one (staged 20)).level "fuel2" == 100 && ((one (staged 400)).mass - 100 - (one (staged 400)).level "fuel2").abs < 0.2 && (one (staged 400)).level "fuel2" < 90
#guard let speed (a : Float) := (one (after jets #[{block "a" {} ⟨1,1,1⟩ 5 with velocity := ⟨3,2,0⟩,stats := [("jets",4),("assist",a)]}] 100 #[] 0)).velocity.length; speed 20 < 0.01 && 3 < speed 0
-- The ship waits, flies to a target on another orbit and matches its speed. Nobody plans a flight to an orbit that never comes back.
private def round (r degrees : Float) : Vec × Vec := let (c,s) := ((Angle.radians degrees).cos,(Angle.radians degrees).sin); (⟨r*c,r*s,-20000⟩,(⟨-s,c,0⟩ : Vec).scale (circular 8e8 r))
#guard let ((p,v),(q,u)) := (round 23000 0,round 24000 150)
  let w := near (space ++ hastens ++ script [(0,1e9,{who := 0,verb := "dock",target := some 1}),(0,0.1,{who := 0,verb := "hasten",amount := 100})])
      #[ship p v,{block "b" q ⟨20,20,20⟩ 1e6 with velocity := u}] 10000
  ((one w).at_ - (one w 1).at_).length < 30 && ((one w).velocity - (one w 1).velocity).length < 1 && 4000 < (one w).level "fuel" && 600 < w.time && 2 < w.time/(10000/40)
#guard (meeting 8e8 20000 ⟨23000,0,0⟩ ⟨0,400,0⟩ ⟨24000,0,0⟩ ⟨0,400,0⟩).isNone
#guard let fast (spin : Vec) := (after (gyro ++ hastens ++ script [(0,0.1,{who := 0,verb := "hasten",amount := 10}),(0.1,999,{who := 0,verb := "stick",aim := spin})])
    #[{block "a" {} ⟨1,1,1⟩ 1 with stats := [("gyro",10)]}] 100 #[] 0).time; 20 < fast {} && fast ⟨1,0,0⟩ < 5
-- Flights between two planets around a sun: a window comes again and again, a day between two windows costs more, and more turns are never dearer.
private def orbiting (r turn mu : Float) : Port := {path := fun t => coast 1.3e20 ⟨r*turn.cos,r*turn.sin,0⟩ ((⟨-turn.sin,turn.cos,0⟩ : Vec).scale (circular 1.3e20 r)) t,mu,park := 7e6,floor := 6.6e6}
private def near3 : Port × Port × Port := (orbiting 1.5e11 0 4e14,orbiting 2.3e11 1 4.3e13,orbiting 1.08e11 2 3.2e14)
private def days (n : Float) : Float := 86400*n
#guard let (a,b,_) := near3
  let l := windows 1.3e20 a b 8000 0 (days 1700) (days 25)
  l.length == 3 && l.all (·.cost < 5600) && (l.zip (l.drop 1)).all fun (x,y) => (y.depart - x.depart - again (orbitPeriod 1.3e20 1.5e11) (orbitPeriod 1.3e20 2.3e11)).abs < days 60
#guard let (a,b,_) := near3; (bestVoyage 1.3e20 a b 0 1).any fun v => (bestVoyage 1.3e20 a b 0).all (v.cost ≤ ·.cost)
#guard (lamberts 8e8 ⟨25000,0,0⟩ ⟨0,30000,0⟩ 3000 1).length == 2 && (lamberts 8e8 ⟨25000,0,0⟩ ⟨0,30000,0⟩ 200 1).isEmpty &&
  (lamberts 8e8 ⟨25000,0,0⟩ ⟨0,30000,0⟩ 3000 1).all fun (v,_) => ((coast 8e8 ⟨25000,0,0⟩ v 3000).1 - ⟨0,30000,0⟩).length < 5
-- A tour passes a planet on its way. The pass that a planet can give alone costs nothing.
#guard let (a,b,c) := near3; (bestTour 1.3e20 [a,c,b] 0 6 2).any fun t => t.legs.length == 2 && t.passes.length == 1 && t.passes.all (6.6e6 ≤ ·.low) && t.time < days 900
#guard let (a,_,_) := near3; let v : Vec := ⟨3000,0,0⟩; let s := swingBy a 0 v (swing 4e14 1e7 v ⟨0,0,1⟩); s.burn < 1 && s.late < 1 && (s.low/1e7 - 1).abs < 0.01 && 1000 < (swingBy a 0 v (-v)).late
#guard waysBetween ["c"] "a" "b" 1 == [["a","b"],["a","c","b"]]
#guard (detour 8e8 20000 400000 2e6).1 < (let (x,y,_) := transfer 8e8 20000 400000; x + y) && (chase 8e8 24000 30 2).1 < 24000
-- The chart of fuel finds the place from which nobody comes back.
#guard let c : FuelChart := {places := 3,legs := [⟨0,1,5⟩,⟨1,0,5⟩,⟨1,2,4⟩,⟨2,1,4⟩],pumps := [0],tank := 10}; c.stranded 0 == [2] && c.lasts 0 == [⟨1,2,4⟩] && c.needs 0 30 == some 18
example (c : FuelChart) (start fuel p f : Nat) (h : (p,f) ∈ c.best start fuel) : c.Way start fuel p f := c.best_sound h
-- The tools measure the vehicle in the game itself.
#guard (speedOf (wheels [carSet]) {things := #[car,floor]} 0 [lever "gas" 1] 5).1 > 15 && (stopOf (wheels [carSet]) {things := #[{car with velocity := ⟨20,0,0⟩},floor]}
    0 [lever "brake" 1]).any (fun (m,s) => 15 < m && m < 40 && s < 5) &&
  (stopOf (wheels [carSet]) {things := #[{car with velocity := ⟨20,0,0⟩},floor]} 0 [] 0.1 3).isNone
#guard let (_,r,_) := turnOf (wheels [carSet]) {things := #[{car with velocity := ⟨8,0,0⟩},floor]} 0 [lever "gas" 0.1,lever "steer" 0.5] 6; 4 < r && r < 40
#guard let l := polarOf (fluid ++ foils [{stat := "boat",foils := #[keel,rudder]}] ++ canvas [("boat",#[{at_ := ⟨0.3,0,6⟩,area := 70}])] ++
    helm [{stat := "boat"}]) {things := #[boat],areas := #[sea,air ⟨8,0,0⟩]} 0 [180,90] (fun a => [{who := 0,verb := "go",aim := Vec.heading a}]) 30
  (l.lookup 180).any (· < 0.3) && (l.lookup 90).any (1 < ·)

/-! ## More tricks and a computer rider -/

private def park := skate ++ poses [{name := "grab",marks := [("gyro",0.5)]}] ++ manuals ++ gaps [{name := "ditch",from_ := "a",to := "b"}]
private def grabs (until_ : Float) := events (park ++ script [(1,1.02,lever "jump" 1),(1.2,until_,{who := 0,verb := "pose",what := "grab"})]) {things := #[board,floor]} 200
-- A grab that ends in the air counts, and a longer one counts more. Who still holds it at the landing falls.
#guard let p (t : Float) : Float := (grabs t "pose").foldl (fun n e => n + e.amount) 0; 0 < p 1.5 && p 1.5 < p 1.8 && p 1.3 == 0 && (grabs 2.5 "botched").any (·.what == "grab")
#guard let zones (x : Float) : Array Area := #[{name := "a",kind := "zone",at_ := ⟨8,0,0⟩,size := ⟨4,9,9⟩},{name := "b",kind := "zone",at_ := ⟨x,0,0⟩,size := ⟨8,9,9⟩}]
  let over (x : Float) := events (park ++ script [(1,1.02,lever "jump" 1)]) {things := #[board,floor],areas := zones x} 200 "gap"; (over 18).length == 1 && (over 60).isEmpty
-- A chain multiplies, and the same trick again is worth less. A landing with an error loses points.
#guard let twice := script [(1,1.02,lever "jump" 1),(2.8,2.82,lever "jump" 1),(1.05,1.9,{who := 0,verb := "stick",aim := ⟨0,0,1⟩}),(2.85,3.7,{who := 0,verb := "stick",aim := ⟨0,0,1⟩})]
  (events (skate ++ twice) {things := #[board,floor]} 400 "chain").map (·.amount) == [((350 + 350*0.75)*1.75 : Float).floor]
#guard let fast (k : Float) := (one (after (surges ++ script [(0,9,lever "pump" 1)] ++
    Rule.of "curve" fun w => let v := (one w).velocity; #[.push 0 ((one w).frame.ez.scale (80*v.length)),.mark {who := 0,stat := "wheels",plus := 1}])
    #[{board with stats := [("pumping",k)]}] 20 #[] 0)).velocity.length; fast 0 + 0.3 < fast 0.2
private def spot (n : Nat) (x : Float) (act : String) : Thing := {gate n x 0 0 with facts := [("course","c"),("do",act)]}
private def line := #[spot 1 20 "360",spot 2 40 "grab 180",spot 3 80 "grind",
  {block "rail" ⟨88,0,0.3⟩ ⟨12,0.15,0.6⟩ with parts := #[{shape := .box ⟨12,0.15,0.6⟩,grip := 0.1}],stats := [("rail",1)]},spot 4 1900 ""]
private def rides (judge : Float) := (record (wheels [{stat := "board",mounts := fourWheels 0.6 0.3 (-0.05) 0.2 80,twin := true,push := [(0,280),(7,280),(7.5,0)],back := 0,top := 10}] ++ gyro ++
    pops ++ tricks ++ grinds ++ poses [{name := "grab"}] ++
  boarders [{name := "r",judge}]) {things := #[{board with velocity := ⟨7,0,0⟩,stats := board.stats ++ [("gyro",500)],facts := [("mind","r"),("course","c")]},floor] ++ line} 700).2.toList.map (·.2)
-- The rider does the tricks of the line, holds the rail, and one with a bad eye falls.
#guard let l := rides 0.05; ((l.filter (·.kind == "trick")).map (·.what)).take 2 == ["360","180"] && l.any (·.kind == "pose") && l.any (fun e => e.kind == "ground" && 4 < e.amount) &&
    l.all (·.kind != "botched")
#guard turnsOf ["360","2","flips","grab"] == ⟨0,720,360⟩ && turnsOf ["grab"] == {} && (airTime {things := #[board,floor]} 0 {board with frame := {at_ := ⟨0,0,5⟩},velocity := {}} - 1).abs < 0.1

/-! ## Stages, ports, traffic and guns -/

-- The empty stage flies on behind the rocket with its own parts, and both keep their mass. Without fuel in the next stage nothing pulls ahead.
private def rocket : Thing := {block "r" {} ⟨2,1,1⟩ 1000 with
  parts := #[{shape := .box ⟨2,1,1⟩,frame := {at_ := ⟨2,0,0⟩}},{shape := .box ⟨2,1,1⟩,frame := {at_ := ⟨-1,0,0⟩}}],stats := [("r",1),("empty",100),("dry:fuel1",300),
      ("parts:fuel1",1)],meters := [("fuel1",⟨3,50,0⟩),("fuel2",⟨100,100,0⟩)]}
#guard let w := after (weighs ++ motors [("r",#[{thrust := 20000,exhaust := 2000,fuel := "fuel1"},{thrust := 5000,exhaust := 2000,fuel := "fuel2",after := some "fuel1"}])] ++
    script [(0,99,lever "gas" 1)]) #[rocket] 400 #[] 0
  w.things.size == 2 && (one w).parts.size == 1 && (one w 1).mass == 300 && (one w 1).parts.size == 1 && 5 < (one w 1).velocity.x && (one w 1).at_.x + 100 < (one w).at_.x
#guard (after weighs #[rocket] 40 #[] 0).things.size == 1
-- With a gear in and the clutch closed, a standing car without gas chokes its engine, and with gas it drives off. The order `start` with an open clutch helps.
private def choked (l : List (Float × Float × Order)) := record (wheels [{carSet with mounts := fourWheels 2.5 1.6 (-0.1) 0.5 1200,aids := 1,box := some {box with dies := 500}}] ++ script l)
  {things := #[{car with stats := [("car",1),("manual",1)]},floor]} 320
private def quick := [(0.0,9.0,lever "gas" 0.6),(0,9,lever "gear" 1)]
private def softly (s : Float) : List (Float × Float × Order) := (List.range 20).map fun k => (s + k.real/10,s + (k.real+1)/10,lever "clutch" (0.95 - k.real*0.05))
private def stalls (l : List (Float × Float × Order)) : Nat := ((choked l).2.filter (·.2.kind == "stalled")).size
#guard stalls [(0,9,lever "gear" 1)] == 1 && stalls [(0,9,lever "clutch" 1)] == 0 && stalls (quick ++ softly 0) == 0 && 20 < (one (choked (quick ++ softly 0)).1).at_.x
#guard let way (l : List (Float × Float × Order)) := (one (choked ([(0.0,1.0,lever "gear" 1),(1,9,lever "gear" 1),(1.5,9,lever "gas" 0.6),(1,1.5,lever "clutch" 1)] ++ l ++ softly 1.5)).1).at_.x
  way [] < 3 && 15 < way [(1.2,1.3,{who := 0,verb := "start"})]
-- The autopilot comes from behind, flies around the station and berths with its nose in the port. By hand from the side it is refused.
private def station (v : Vec := {}) : Thing := {block "s" {} ⟨20,8,8⟩ 1e6 with velocity := v,stats := [("port",5)]}
private def berths := space ++ ports ++ Matter.joints [{name := "weld",kind := .weld}]
#guard let (w,l) := (record (berths ++ script [(0,900,{who := 0,verb := "dock",target := some 1})])
    {things := #[{ship ⟨-400,60,20⟩ {} with stats := (ship {} {}).stats ++ [("jets:side",1),("jets:back",1)]},station ⟨3,0,0⟩],gravity := 0} 14000)
  l.any (·.2.kind == "joined") && (one w).frame.ex.dot (one w 1).frame.ex < -0.99 && 0 < ((one w).at_ - (one w 1).at_).x
#guard let asks (p : Vec) (turn : Float) := ((record (berths ++
    script [(0.1,0.12,{who := 0,verb := "berth",target := some 1})])
        {things := #[{block "a" p ⟨10,4,4⟩ 1000 with frame := turned turn ⟨0,0,1⟩ p},station],gravity := 0} 10).2.toList.filter fun (q : Float × Event) => ["joined",
        "refused"].contains q.2.kind).map (·.2.what)
  asks ⟨15.5,0,0⟩ 180 == ["weld"] && asks ⟨15.5,0,0⟩ 160 == ["angle"] && asks ⟨0,7,0⟩ (-90) == ["side"] && asks ⟨25,0,0⟩ 180 == ["far"]
-- Two aircraft on one line pass each other. A pilot who sees nothing comes near.
#guard let nearest (eyes : Float) : Float := Id.run do
    let r := pilot ++ airmen [{name := "a",climb := 6,eyes}]
    let fly (x v : Float) (n : String) : Thing := {bird with frame := if v < 0 then turned 180 ⟨0,0,1⟩ ⟨x,0,600⟩ else {at_ := ⟨x,0,600⟩},velocity := ⟨v,0,0⟩,facts := [("mind","a"),("course",n)]}
    let post (n : String) (x : Float) : Thing := {gate 1 x 0 600 with facts := [("course",n)]}
    let mut w : World := (({things := #[fly (-2000) 45 "c",fly 2000 (-45) "d",post "c" 9000,post "d" (-9000)],areas := #[air]} : World)).ready
    let mut s := r.start w
    let mut m : Float := 1e9
    for _ in [0:2400] do
      (w,s) := step r w s
      m := min m ((one w).at_ - (one w 1).at_).length
    return m
  nearest 0 < 100 && 150 < nearest 8000
-- A captain with a gun sinks an enemy ship that it sees, and keeps off. A friend and a boat deep below get no shot.
private def gunfight (side : String) (z : Float) := (record (afloat ++ captains [{name := "gunner",top := 18,deep := 6,gun := "gun",shell := 300,reach := 2500,error := 0.3}] ++
    arms [{name := "gun",shot := "shell",every := 2}] ++
  shots [{name := "shell",amount := 30,speed := 300,life := 20,density := 1e9,drop := 9.8}] ++ mortal)
  {things := #[{vessel "boat" "x" "gunner" "patrol 0 0 500" {} with stats := ("gun",1) :: (vessel "boat" "x" "gunner" "" {}).stats},vessel (if z < -5 then "sub"
      else "boat") side "none" "stay" ⟨1200,300,z⟩],areas := #[sea]} 4000)
#guard (gunfight "y" 0).2.any (fun e => e.2.kind == "gone" && e.2.who == some 1) && (gunfight "x" 0).2.all (·.2.kind != "fire") && (gunfight "y" (-60)).2.all (·.2.kind != "fire")

/-! ## Errors and needs of the crews -/

-- A probe without a heater freezes, and then the gauge shows more in thin air. A gauge that fails often gets stuck.
#guard let shows (heat : Float) := (one (after (gauges "g" [{name := "speed",reads := .speed,ices := 5}])
    #[{block "a" ⟨0,0,1000⟩ ⟨1,1,1⟩ 10 with velocity := ⟨60,0,60⟩,stats := [("g",1),("heater",heat)],meters := [("ice",⟨9,50,0⟩)]},thin]
    400 #[] 0)).level "gauge:speed"; shows 1 < 70 && 90 < shows 0
#guard let sticks (fails : Float) := (one (after (gauges "g" [{name := "speed",reads := .speed,fails}])
    #[{block "a" {} ⟨1,1,1⟩ 10 with stats := [("g",1)]}] 800 #[] 0)).fact? "fault:speed"; sticks 2000 == some "stuck" && sticks 0 == none
#guard let why (l : List (String × Meter)) := (log
    {things := #[{crew 100 ⟨0,0,500⟩ ⟨45,0,0⟩ 1 with meters := ("fuel",⟨99,100,0⟩) :: l},field ⟨9000,0,-0.5⟩,field ⟨-3000,0,-0.5⟩,island],areas := #[air]} 40)
  why [("ice",⟨20,50,0⟩)] == [("divert","ice",some 2)] && why [("part:engine",⟨0.1,1,0⟩)] == [("divert","engine",some 2)] && why [("ice",⟨2,50,0⟩),("part:engine",⟨0.9,1,0⟩)] == []
-- After its shot the submarine goes below the layer. Without an enemy it stays at the depth of its attack.
#guard let deep (side : String) := -(one (after (afloat ++ torpedoes) #[vessel "sub" "y" "wolf" "stalk 900 500 400" ⟨0,0,-15⟩,vessel "boat" side "none" "stay" ⟨900,0,0⟩] 4000 #[sea])).at_.z
  deep "x" > deep "y" + 20 && (deep "y" - 15).abs < 6
-- The caller prices places: a storm in the middle costs more than the way around it, and a wall of mountains closes the straight way.
#guard let way (storm : Float) := chartWay (fun p _ => if p.x.abs < 1000 && p.y.abs < 1000 then storm else 10) ⟨-3000,0,0⟩ ⟨3000,0,0⟩ 250 10
  (way 1).any (fun (l,_) => l.any (700 < ·.y.abs)) && (way 9).any (fun (l,s) => l.all (·.y.abs < 600) && s < 640) && (way 0).any (fun (l,_) => l.any (700 < ·.y.abs))
-- Errors of the crews cost something.
private def drives (r : Racer) (seed : Nat := 3) : Float := Id.run do
  let l := (record (wheels [carSet] ++ race {laps := 1} ++ racers [{r with name := "good"}]) {things := #[racing 0 "good" (-20),floor] ++ gates,seed} 3200).2
  return ((l.find? (·.2.kind == "finish")).map (·.2.amount)).getD 1e3
#guard let best := drives {name := ""}; best < 40 && best + 3 < drives {name := "",trust := 0.5} && best + 3 < drives {name := "",lapse := 1,late := 1} && best + 3 < drives {name := "",react := 1}
#guard let off (wobble : Float) := (one (after (pilot ++ airmen [{name := "a",climb := 6,wobble}])
    #[{bird with facts := [("mind","a"),("course","c")]},gate 1 9000 0 200] 600 #[air])).at_.y.abs; off 0 < 5 && 8 < off 15

/-! ## Together with the first rules -/

private def person (name side : String) (at_ : Vec) (goods : List (String × Nat) := []) : Thing where
  name
  side
  goods
  mass := 70
  upright := true
  legs := 0.4
  parts := #[{shape := .capsule 0.3 1.4,grip := 0}]
  frame := {at_}
  stats := [("walk",5),("jump",5),("swim",2)]
  meters := [("health",⟨100,100,0⟩)]
private def punch : Attack := {verb := "punch",amount := 10,reach := 1,knock := 2,stop := 0.05}
/-- All rules in one list. Nobody passes anything from one to the other. -/
private def both := walk ++ fluid ++ strikes [punch] ++ ride ++ trade ++ mortal ++ wheels [carSet] ++ foils [] ++ motors [("ferry",#[{at_ := ⟨-20,0,-2⟩,power := 2e6,disk := 6}])] ++ gyro ++
    helm [{stat := "ferry"}] ++
  leaks [("ferry",rooms)] ++ impacts ++ race ++ weather [{name := "calm",waves := 0.3}] ++ levers ++ planets ++ tricks ++
  weighs ++ generators [] ++ gauges "ferry" [] ++ warnings [] ++ captains [] ++ airmen [] ++ stops book ++ fits ++ hastens ++ ports ++ poses [] ++ manuals ++ gaps [] ++ surges ++ boarders []
private def ferry : Thing where
  name := "ferry"
  mass := 1000000
  frame := {at_ := ⟨0,0,1⟩}
  parts := #[{shape := .box ⟨50,12,6⟩}]
  stats := [("ferry",1),("seats",1)]
private def truck : Thing := {car with frame := {at_ := ⟨-15,0,4.6⟩},stats := [("car",1),("seats",2)]}
private def deck := #[ferry,person "a" "x" ⟨15,0,5.2⟩ [("rope",5)],person "b" "y" ⟨15,3,5.2⟩ [("coin",20)],person "c" "z" ⟨14,0.5,5.2⟩,truck]
private def voyage := both ++ script [(1,1.02,{who := 1,verb := "board",target := some 0}),(2,40,{who := 1,verb := "go",aim := ⟨1,0,0⟩}),
  (2,2.02,{who := 1,verb := "offer",target := some 2,what := "3 rope for 12 coin"}),(3,3.02,{who := 2,verb := "accept",target := some 1}),(4,6,{who := 3,verb := "punch",aim := ⟨1,-0.4,0⟩})]
-- One steers the ship and sells rope, another one gets beaten, and a car stands on the deck that moves.
#guard let w := after voyage deck 800 #[sea,air]
  let (ship,car) := (one w,one w 4)
  12 < ship.at_.x && 3 < car.at_.z && (ship.at_.x - car.at_.x - 15).abs < 3 && 3 < (one w 2).at_.z && (one w 2).count "rope" == 3 && (one w 1).count "coin" == 12 && (one w 1).level "health" < 100
-- Somebody gets into the car on the deck and drives it into the sea.
private def parked := #[ferry,person "a" "x" ⟨15,0,5.2⟩,person "b" "y" ⟨-15,1.6,5.2⟩,person "c" "z" ⟨14,0.5,5.2⟩,truck]
#guard let w := after (both ++ script [(1,1.02,{who := 2,verb := "board",target := some 4}),(2,9,{who := 2,verb := "gas",amount := 1})]) parked 400 #[sea,air]
  (one w 2).on.any (·.1 == 4) && 25 < (one w 4).at_.x && (one w 4).at_.z < 3
#guard both.doubles {} == []
