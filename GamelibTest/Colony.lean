import Gamelib.Simulation.Colony

/-! Five different management games in one engine: a camp in the cold, a town with households, a park with guests, a village with porters and a sealed station. -/

namespace GamelibTest.Colony
open Gamelib Gamelib.Colony

/-! ## A camp in the cold: single people, seasons, raids and an illness. A tick is a day -/

namespace Camp
def person (name : String) (skills : Bill := []) : People := {name, skills, learns := 2}
/-- A trait is a function. -/
def hungry (p : People) : People := {p with needs := ("food",150) :: p.needs}
def camp : Colony where
  goods := [{name := "wood", limit := some 200}, {name := "berry", limit := some 120, rots := 20}, {name := "meal", limit := some 60}]
  needs := [{name := "food", falls := 30, seek := 70, harm := 15, weight := 15}, {name := "warmth", falls := 10, seek := 70, harm := 10, rates := [("winter",300),("cold snap",150)], sickens := some ("cough",200)}, {name := "rest", falls := 30, seek := 60}]
  kinds := [
    {name := "fire", serves := [{fills := [("warmth",60)], uses := [("wood",1)]}]},
    {name := "hut", cost := [("wood",20)], labor := 300, homes := 3, serves := [{fills := [("rest",60)], minutes := 420, home := true}]},
    {name := "bushes", on := some "forest", cost := [("wood",5)], labor := 60, slots := 2, job := "gather", recipes := [{gives := [("berry",4)], minutes := 60, rates := [("winter",0)]}]},
    {name := "lumber yard", on := some "forest", cost := [("wood",5)], labor := 60, slots := 2, job := "cut", recipes := [{gives := [("wood",2)], digs := [("tree",1)], minutes := 60}]},
    {name := "kitchen", cost := [("wood",15)], labor := 120, slots := 1, job := "cook", recipes := [{takes := [("berry",2)], gives := [("meal",2)], minutes := 40}]},
    {name := "fence", cost := [("wood",30)], labor := 300, most := some 2, shields := [("raid",30)]},
    {name := "herb bed", cost := [("wood",10)], labor := 60, serves := [{cures := ["cough"], minutes := 60}]}]
  ails := [{name := "cough", harm := 4, lasts := 6, spreads := 30}]
  events := [{name := "raid", odds := fun w => if w.deaths = 0 then 60 else 20, from_ := 20, gap := 15, warn := 2, shield := some "raid", power := fun w => 20+w.time/2, acts := [.hurt 80,.lose "meal" 10]},
    {name := "cold snap", odds := fun w => if w.now "winter" then 50 else 0, gap := 20, lasts := 5}]
  cycles := [[("summer",30),("winter",15)]]
  sites := grid 4 2 ++ grid 3 1 2 ["forest"] (6,0) |>.map fun s => if s.tags == [] then s else {s with holds := [("tree",150)], grows := [("tree",1)]}
  people := [person "Ada" [("cook",150)],person "Bo" [("cut",150),("cook",0)],hungry (person "Cy")]
  stock := [("wood",60),("meal",20)]
  built := [("fire",0)]
  anywhere := [{name := "meal", fills := [("food",40)], uses := [("meal",1)], minutes := 30}, {name := "raw berry", fills := [("food",15)], uses := [("berry",1)], minutes := 20}, {name := "floor", fills := [("rest",30)], minutes := 480}]
  span := 1440
  daily := true
  pace := 2
  limit := 90
def g : Game := game camp
def goals : List Goal := [.build "hut",.build "bushes",.build "lumber yard",.build "kitchen",.build "fence",.build "herb bed",.build "bushes" 2]
def careful : Player := plan g "careful" goals [fun w => [.prefer "cut" (if w.have_ "wood" < 60 then 5 else 2),.prefer "gather" 4,.prefer "cook" 5]]
#guard camp.issues == []
/-- A player who takes over looks at the world at once and then at his own pace. -/
def looks (tick : Nat) : List Nat := (List.range 11).filter fun t => (((idler.until_ {name := "slow", every := 3, think := fun _ d => ([.prefer "cut" 5],d)} tick).think {(g.begin_ 0).world with time := t} default).1.length) = 1
#guard looks 4 == [4,7,10]
#guard looks 0 == [0,3,6,9]
end Camp

/-! ## A town: households in houses, jobs with ways, taxes, a park, a noisy factory, and people who move in and out. A tick is a day of 16 hours -/

namespace Town
def household : People := {name := "household", count := 4, leaves := some 35, patience := 3, purse := 40}
def town : Colony where
  goods := [{name := "coin"},{name := "power", limit := some 0, flow := true},{name := "goods", limit := some 400}]
  needs := [{name := "shopping", falls := 10, seek := 60, weight := 15},{name := "care", falls := 5, seek := 50, weight := 10}]
  kinds := [
    {name := "power station", cost := [("coin",400)], upkeep := [("coin",20)], recipes := [{gives := [("power",60)], minutes := 960}], charm := -10, reach := 3},
    {name := "house", cost := [("coin",60)], homes := 12, upkeep := [("power",1)]},
    {name := "factory", cost := [("coin",200)], slots := 16, wage := 16, outside := true, upkeep := [("power",4)], recipes := [{gives := [("goods",6)], minutes := 960}], charm := -15, reach := 2},
    {name := "office", cost := [("coin",350)], slots := 24, wage := 24, outside := true, upkeep := [("power",3)], recipes := [{minutes := 960}], needs := ["schools"]},
    {name := "shop", cost := [("coin",100)], upkeep := [("power",1),("coin",2)], serves := [{fills := [("shopping",60)], uses := [("goods",1)], price := 3, minutes := 60, seats := 10, reach := some 8}]},
    {name := "clinic", cost := [("coin",250)], upkeep := [("coin",10)], serves := [{fills := [("care",70)], minutes := 60, seats := 8, reach := some 10}]},
    {name := "park", cost := [("coin",80)], upkeep := [("coin",2)], charm := 12, reach := 3}]
  techs := [{name := "schools", cost := [("coin",300)]}]
  sites := grid 10 6
  people := List.replicate 3 household
  arrivals := [{name := "movers", who := household, odds := fun w => if 45 ≤ w.mood then 700 else 100, count := fun w => 1+w.mood/20}]
  stock := [("coin",3000),("goods",100)]
  built := [("power station",0),("house",5),("house",6),("factory",3)]
  levers := [{name := "tax", pull := .tax, start := 25, low := 0, high := 60, mood := fun v => 10-(v : Int)/2}]
  coin := "coin"
  credit := 1000
  interest := 10
  grace := 6
  span := 960
  daily := true
  pace := 5
  limit := 150
  wins := fun w => 200 ≤ w.heads
  survive := false
def g : Game := game town
/-- Houses for the jobs, jobs for the people, and shops and clinics for each part of the town. -/
def mayor (tax : Nat) : Player := {name := "mayor", think := fun w d =>
  let n := w.heads
  let rows := [("power station",(w.planned "house"+4*w.planned "factory"+3*w.planned "office"+w.planned "shop")/52+1),("factory",n/40+1),("house",n/12+2),("shop",n/60+1),("clinic",n/100+1),("park",w.planned "house"/5),("office",n/45)]
  let wish := (rows.filter fun (k,m) => w.planned k < m).map (·.1)
  ([.pull "tax" tax] ++ (if w.have_ "coin" < 700 || w.knows "schools" then [] else [.learn "schools"]) ++ raiseAll g w (wish.take 2),d)}
#guard town.issues == []
end Town

/-! ## A park with guests: taste, price, queues, staff, fame, loans and bankruptcy. A tick is ten minutes -/

namespace Park
def guest (name : String) (likes : List (String × Int)) (purse : Nat) (thrift : Nat) : People :=
  {name, likes, purse, thrift, works := false, visitor := true, leaves := some 25, patience := 3, stays := some 30, haste := 4}
def staff : People := {name := "staff", needs := [("fun",0),("hunger",0)]}
def odds (part : Nat) (w : World) : Nat := w.fame*part/100*(200-min 150 (w.lever "prices"))/100
def park : Colony where
  goods := [{name := "coin"},{name := "snack", limit := some 40}]
  needs := [{name := "fun", start := 40, falls := 6, seek := 90, weight := 40},{name := "hunger", falls := 4, seek := 40, weight := 20}]
  kinds := [
    {name := "gate", holds := [("snack",20)]},
    {name := "coaster", cost := [("coin",900)], upkeep := [("coin",2)], slots := 1, job := "ride", wage := 2, wear := 8, mend := 40, serves := [{fills := [("fun",70)], price := 8, minutes := 5, seats := 12, labor := 1, tag := some "wild"}]},
    {name := "carousel", cost := [("coin",400)], upkeep := [("coin",1)], slots := 1, job := "ride", wage := 2, wear := 3, mend := 20, serves := [{fills := [("fun",45)], price := 4, minutes := 5, seats := 10, labor := 1, tag := some "calm"}]},
    {name := "garden", cost := [("coin",200)], serves := [{fills := [("fun",20)], minutes := 10, tag := some "calm"}]},
    {name := "snack bar", cost := [("coin",250)], slots := 1, job := "sell", wage := 2, serves := [{fills := [("hunger",70)], uses := [("snack",1)], price := 5, minutes := 5, seats := 4, labor := 2}]}]
  deals := [{name := "snacks", takes := [("coin",20)], gives := [("snack",10)]}]
  trades := 3
  sites := grid 5 4 2
  people := List.replicate 3 staff
  arrivals := [{name := "teens", who := guest "teen" [("wild",40),("calm",-20)] 60 2, odds := odds 60},{name := "parents", who := guest "parent" [("calm",30),("wild",-30)] 90 1, odds := odds 60},
    {name := "hire", who := staff, called := true, price := [("coin",50)]}]
  stock := [("coin",700),("snack",30)]
  built := [("gate",2)]
  levers := [{name := "prices", pull := .prices, start := 100, low := 50, high := 300}]
  coin := "coin"
  credit := 1500
  interest := 1
  grace := 12
  rough := 0
  span := 10
  pace := 1
  limit := 1000
  wins := fun w => 4000 ≤ w.have_ "coin" && w.debt = 0
  survive := false
  period := 50
def g : Game := game park
def owner (prices : Nat) : Player := plan g "owner" [.build "carousel",.build "snack bar",.build "coaster",.wait fun w => 600 ≤ w.have_ "coin",.build "garden",.build "carousel" 2,.build "coaster" 2] [
  fun w => if w.time = 0 then [.pull "prices" prices,.borrow 1200] else [], fun w => if w.have_ "snack" < 20 then [.trade "snacks" 3] else [],
  fun w => if w.headsOf "staff" < w.planned "carousel"+w.planned "coaster"+w.planned "snack bar"+1 && 100 ≤ w.have_ "coin" then [.invite "hire"] else [],
  fun w => if 3000 ≤ w.have_ "coin" && 0 < w.debt then [.repay 1500] else []]
#guard park.issues == []
end Park

/-! ## A village with chains and porters. A tick is a day of work -/

namespace Village
def villager : People := {name := "villager"}
def recipe (takes gives : Bill) (minutes : Nat) : Recipe := {takes,gives,minutes}
def carried (name : String) (limit : Nat := 60) : Good := {name,limit := some limit,carried := true}
def village : Colony where
  goods := [carried "log",carried "plank",carried "grain",carried "flour",carried "bread" 200,carried "tool"]
  needs := [{name := "food", falls := 25, seek := 80, harm := 10}]
  kinds := [
    {name := "store", store := true},
    {name := "carrier hut", cost := [("plank",4)], labor := 200, slots := 3, job := "carry", porters := 4},
    {name := "woodcutter", cost := [("plank",3)], labor := 200, slots := 1, job := "cut", recipes := [recipe [] [("log",1)] 60]},
    {name := "sawmill", cost := [("log",5)], labor := 200, slots := 1, job := "saw", recipes := [recipe [("log",1)] [("plank",2)] 60]},
    {name := "farm", cost := [("plank",4)], labor := 300, slots := 3, job := "farm", recipes := [recipe [] [("grain",2)] 60]},
    {name := "mill", cost := [("plank",10)], labor := 400, slots := 1, job := "mill", recipes := [recipe [("grain",2)] [("flour",2)] 30]},
    {name := "bakery", cost := [("plank",10)], labor := 400, slots := 1, job := "bake", recipes := [recipe [("flour",1)] [("bread",2)] 30]},
    {name := "smith", cost := [("plank",12)], labor := 400, slots := 1, job := "smith", recipes := [recipe [("log",2)] [("tool",1)] 200]}]
  sites := grid 6 4 3
  people := List.replicate 14 villager
  stock := [("bread",200),("plank",50),("log",10)]
  built := [("store",8)]
  anywhere := [{fills := [("food",25)], uses := [("bread",1)], minutes := 20}]
  span := 600
  daily := true
  pace := 3
  rough := 0
  limit := 120
  wins := fun w => 20 ≤ w.have_ "tool"
  survive := false
def g : Game := game village
def chain (carriers : Nat) : Player := plan g s!"{carriers} huts" ((if carriers = 0 then [] else [.build "carrier hut"]) ++ [.build "woodcutter",.build "sawmill",.build "farm",.build "mill",.build "bakery",.build "carrier hut" carriers,.build "farm" 2,.build "smith",.build "woodcutter" 2]) [fun _ => [.prefer "carry" 5]]
#guard village.issues ["tool"] == []
end Village

/-! ## A sealed station: power, air and water are pools, and each one needs the others. A tick is an hour -/

namespace Station
def crew (name : String) (skills : Bill) : People := {name,skills}
def station : Colony where
  goods := [{name := "power", limit := some 20},{name := "air", limit := some 200},{name := "water", limit := some 100},{name := "ration", limit := some 80},{name := "part", limit := some 20}]
  needs := [{name := "breath", falls := 50, seek := 100, harm := 25, weight := 0},{name := "thirst", falls := 5, seek := 50, harm := 5},{name := "food", falls := 3, seek := 50, harm := 3},{name := "sleep", falls := 5, seek := 30, weight := 15}]
  kinds := [
    {name := "reactor", recipes := [{gives := [("power",12)], minutes := 60}], wear := 15, mend := 120},
    {name := "solar wing", cost := [("part",6)], labor := 240, recipes := [{gives := [("power",8)], minutes := 60, rates := [("shadow",0)]}]},
    {name := "battery", cost := [("part",3)], labor := 60, holds := [("power",60)]},
    {name := "scrubber", cost := [("part",4)], labor := 120, upkeep := [("power",3)], recipes := [{gives := [("air",8)], minutes := 60}], wear := 10, mend := 90},
    {name := "recycler", cost := [("part",4)], labor := 120, upkeep := [("power",2)], recipes := [{gives := [("water",3)], minutes := 60}], wear := 10, mend := 90},
    {name := "garden", cost := [("part",5)], labor := 180, upkeep := [("power",3)], slots := 1, job := "grow", recipes := [{takes := [("water",1)], gives := [("ration",2),("air",2)], minutes := 60}]},
    {name := "bunk", homes := 6, serves := [{fills := [("sleep",50)], minutes := 240, home := true}]},
    {name := "workshop", cost := [("part",4)], labor := 120, upkeep := [("power",2)], slots := 1, job := "build", recipes := [{gives := [("part",1)], minutes := 300}]}]
  events := [{name := "leak", odds := fun _ => 8, from_ := 24, gap := 48, acts := [.lose "air" 80,.breaks 1]}]
  cycles := [[("light",8),("shadow",4)]]
  sites := grid 4 4
  people := [crew "pilot" [("mend",120)],crew "botanist" [("grow",150)],crew "engineer" [("mend",200),("build",150)],crew "doctor" []]
  stock := [("power",20),("air",150),("water",60),("ration",60),("part",16)]
  built := [("bunk",0),("reactor",1),("scrubber",2),("recycler",3)]
  anywhere := [{name := "air", fills := [("breath",50)], uses := [("air",1)]},{name := "drink", fills := [("thirst",60)], uses := [("water",1)], minutes := 5},{name := "eat", fills := [("food",60)], uses := [("ration",1)], minutes := 30}]
  span := 60
  limit := 480
  period := 24
def g : Game := game station
def goals : List Goal := [.build "garden",.build "workshop",.build "battery",.build "solar wing",.build "scrubber" 2]
def captain (mend : Nat := 8) : Player := plan g "captain" goals [fun _ => [.prefer "mend" mend,.prefer "grow" 5]]
#guard station.issues == []
end Station

-- The numbers in the orders of one tick are those before the tick: Ada and Cy leave, and Bo cuts wood.
#guard let w := Colony.obey Camp.g (start Camp.g) [.dismiss 0,.dismiss 2,.dismiss 0,.assign 1 "cut" 7,.dismiss 9]
  w.folk.toList.map (fun f => (f.kin.name,f.own.map (·.2))) == [("Bo",[7])] && w.notes.toList.countP (fun (_,n) => n matches .left ..) = 2 && w.notes.any fun (_,n) => n matches .refused ..

/-! ## What the trials of the five games show -/

section
open Camp
#guard rate (g.sample careful 24) == 100 && rate (g.sample (steward g goals) 24) == 100 && rate (g.sample idler 24) == 0
-- Less attention wins fewer games.
#guard rate (g.sample (novice.of g careful) 32) < rate (g.sample (usual.of g careful) 32)
-- The report explains the deaths of a player who does nothing: there are no bushes.
#guard let r := g.play idler 1; r.causes == [("food",3)] && r.why g == some (["food","meal","nobody makes meal"],false) && r.reason == "nobody is left"
-- The first two weeks of sleep can be repaired, but not three weeks.
#guard (g.repair idler careful [5,25] 16).map (·.2) == [100,0]
-- A fence lets less of a raid through.
#guard let through (c : Colony) := (((game c).sample (plan (game c) "" goals [fun _ => [.prefer "cook" 5]]) 16).filterMap (·.through "raid")).sum; through camp < through (camp.without "fence")
end

section
open Town
#guard 60 ≤ rate (g.sample (mayor 25) 16) && 200 ≤ mean (g.sample (mayor 25) 16) (·.most)
-- High taxes drive the people away, and low taxes do not pay for the power.
#guard 50 < rate (g.sample (mayor 25) 16) - rate (g.sample (mayor 60) 16) && (reasons (g.sample (mayor 5) 16)).any (·.1 == "bankrupt")
end

section
open Park
#guard rate (g.sample (owner 100) 16) == 100 && rate (g.sample (owner 250) 16) ≤ 10
-- Guests with other tastes choose other rides: a park without teens earns less with the coaster.
#guard let fees (name : String) := let c := {park with arrivals := park.arrivals.filter fun a => a.name == name || a.called}; mean ((game c).sample (owner 100) 8) (·.made "coin"); fees "teens" != fees "parents"
#guard (g.play (owner 100) 1).part "waiting" > 0
end

section
open Village
-- Nobody eats grain that lies in the field: without carriers the village starves in front of its own harvest.
#guard rate (g.sample (chain 1) 4) == 100 && rate (g.sample (chain 0) 4) == 0
#guard ((g.play (chain 0) 0).why g).any fun (l,_) => l.take 3 == ["food","bread","flour"]
#guard (g.play (chain 2) 0).ticks ≤ (g.play (chain 1) 0).ticks
end

section
open Station
#guard rate (g.sample captain 16) == 100 && rate (g.sample (captain 0) 16) == 0
#guard ((causes (g.sample (captain 0) 16)).any (·.1 == "breath")) && (causes (g.sample idler 8)).map (·.1) == ["food"]
end

/-! ## Single rules, on a very small place -/

def one : People := {name := "one"}
/-- One store of bread, one worker and no danger. -/
def tiny : Colony where
  goods := [{name := "bread", limit := some 10},{name := "wood"},{name := "coin"}]
  kinds := [{name := "oven", cost := [("wood",2)], slots := 1, job := "bake", recipes := [{gives := [("bread",1)], minutes := 30}]},{name := "shed", cost := [("wood",1)], labor := 90, homes := 1, holds := [("bread",5)]},
    {name := "big shed", cost := [("wood",1)], over := some "shed", homes := 4}]
  sites := grid 3 1
  people := [one]
  stock := [("wood",10)]
  coin := "coin"
  limit := 50
  rough := 0
def after (c : Colony) (n : Nat) (orders : List Order := []) : World := let g := c.game; (g.run {think := fun w d => (if w.time = 0 then orders else [],d)} n (g.begin_ 0)).world
#guard tiny.issues ["bread"] == []
-- An hour makes two loaves on the spot. The full store stops the oven, and more room starts it again.
#guard (after tiny 1 [.build "oven" 0]).have_ "bread" == 2 && (after tiny 20 [.build "oven" 0]).have_ "bread" == 10 && (after tiny 20 [.build "oven" 0,.build "shed" 1]).have_ "bread" == 15
#guard (after tiny 20 [.build "oven" 0,.ceiling "bread" (some 4)]).have_ "bread" == 4 && (after tiny 20 [.build "oven" 0,.prefer "bake" 0]).have_ "bread" == 0 && (after tiny 20 [.build "oven" 0,.shut 0 true]).have_ "bread" == 0
-- The worker walks one cell and builds for the rest of the time: 90 minutes need two ticks of 60 minutes.
#guard (after tiny 1 [.build "shed" 1]).count "shed" == 0 && (after tiny 1 [.build "shed" 1]).planned "shed" == 1 && (after tiny 2 [.build "shed" 1]).count "shed" == 1
-- An upgrade needs the old building. A wrong site, an unknown name and a missing good are refused.
def refusals (orders : List Order) : List (String × Nat) := (after tiny 1 orders).report.refused
#guard refusals [.build "big shed" 0] == [("site",1)] && refusals [.build "oven" 0,.build "oven" 0] == [("site",1)] && refusals [.build "tower" 0] == [("unknown kind",1)] && refusals [.build "oven" 7] == [("unknown site",1)]
#guard refusals ((List.range 3).map (.build "oven" ·)) == [] && (after {tiny with stock := [("wood",3)]} 1 [.build "oven" 0,.build "oven" 1]).report.refused == [("wood",1)]
#guard let g := tiny.game; let p : Player := {think := fun w d => (if w.time = 0 then [.build "shed" 1] else if w.time = 5 then [.build "big shed" 1] else [],d)}
  let w := (g.run p 10 (g.begin_ 0)).world; w.count "shed" == 0 && w.count "big shed" == 1 && w.folk.all (·.home == some 1) && w.limit[0]! == some 10
-- A loan costs interest in each tick. Without coins the bills stay open, and after the grace the game is lost.
#guard let c := {tiny with credit := 100, interest := 50, grace := 3}; (after c 1 [.borrow 100]).have_ "coin" == 95 && (after c 1 [.borrow 101]).report.refused == [("credit",1)] && (after c 40 [.borrow 100]).report.reason == "bankrupt"
#guard let c := {tiny with credit := 100, interest := 50}; let w := after c 5 [.borrow 100,.repay 100]; w.debt == 0 && w.have_ "coin" == 0 && w.arrears == 0
-- A flow over its limit is lost at the end of the tick, and a building without its upkeep stands still.
def lamps (most : Nat) : Colony := {tiny with goods := tiny.goods ++ [{name := "power", limit := some most, flow := true}], built := [("mill",0),("lamp",1),("lamp",2)], kinds := tiny.kinds ++ [{name := "mill", recipes := [{gives := [("power",5)], minutes := 60}]},{name := "lamp", upkeep := [("power",3)], shields := []}]}
#guard let w := after (lamps 0) 4; w.have_ "power" == 0 && w.report.waste "power" == 8 && w.report.blocks "lamp" == [(.works,4),(.upkeep 3,4)]
#guard let w := after (lamps 100) 4; w.have_ "power" == 2 && w.report.waste "power" == 0
-- A group uses its people for several places, and one minute goes for the way to the second oven. It loses a quarter of them at a time.
def crowd (n : Nat) : Colony := {tiny with people := [{one with count := n}], needs := [{name := "food", falls := 60, harm := 50}], built := [("oven",0),("oven",1)]}
#guard (after (crowd 1) 1).have_ "bread" == 2 && (after (crowd 8) 1).have_ "bread" == 3
#guard (after (crowd 1) 3).deaths == 1 && (after (crowd 8) 3).heads == 6 && (after (crowd 8) 3).over.isNone && (after (crowd 8) 3).report.causes == [("food",1)]
-- An event acts after its warning. The shield takes its part of the power away.
def storm (shield : Nat) : Colony := {tiny with events := [{name := "storm", odds := fun _ => 1000, from_ := 2, most := some 1, warn := 3, shield := some "wind", power := fun _ => 40, acts := [.hurt 80,.lose "wood" 10]}], people := [{one with shields := [("wind",shield)]}]}
#guard (after (storm 0) 3).due "storm" == some 2 && (after (storm 0) 5).have_ "wood" == 10 && (after (storm 0) 6).have_ "wood" == 0 && (after (storm 30) 6).have_ "wood" == 7 && (after (storm 40) 6).have_ "wood" == 10
#guard (after (storm 0) 6).folk.all (·.health < 60) && (after (storm 40) 6).folk.all (·.health == 100) && (after (storm 30) 6).report.through "storm" == some 25
-- The seasons change needs and recipes.
#guard let c := {tiny with cycles := [[("dry",2),("wet",2)]], built := [("oven",0)], goods := [{name := "bread"},{name := "wood"},{name := "coin"}], kinds := [{name := "oven", slots := 1, recipes := [{gives := [("bread",1)], minutes := 30, rates := [("wet",0)]}]}]}
  (after c 4).have_ "bread" == 4 && (after c 5).have_ "bread" == 6 && (after c 4).now "wet" && (after c 4).report.blocks "oven" == [(.works,2),(.season,2)]
-- An ailment ends by itself, or earlier in a bed.
def sick (cured : Bool) : Colony := {tiny with ails := [{name := "cold", harm := 5, lasts := 6}], events := [{name := "rain", odds := fun _ => 1000, most := some 1, acts := [.ill "cold" 1]}], built := [("bed",0)], heal := 0, kinds := tiny.kinds ++ [{name := "bed", serves := if cured then [{cures := ["cold"], minutes := 30}] else []}]}
#guard (after (sick true) 10).folk.all (·.health == 100) && (after (sick false) 10).folk.all fun f => f.health < 80 && 60 < f.health
-- The same seed gives the same game, and a pause changes nothing.
#guard toString (repr (Camp.g.play Camp.careful 5)) == toString (repr (Camp.g.play Camp.careful 5)) && toString (repr (Camp.g.play Camp.careful 5)) != toString (repr (Camp.g.play Camp.careful 6))
example (g : Game) (p : Player) (x : Run) : g.run p 90 x = g.run p 50 (g.run p 40 x) := g.run_append p 40 50 x

/-! ## Mistakes in the data -/

/-- The problems of the small place after a change. Bread is for the goal only. -/
def wrong (c : Colony) : List Issue := c.issues ["bread"]
def more (k : Kind) : Colony := {tiny with kinds := k :: tiny.kinds}
#guard wrong {tiny with stock := [("wood",10),("wod",1)]} == [.unknown "start" "wod"] && wrong {tiny with goods := tiny.goods ++ [{name := "wood"}]} == [.repeated "goods" "wood"]
#guard tiny.issues == [.unused "bread"] && wrong (more {name := "statue"}) == [.useless "statue"]
-- A chain that needs its own product cannot start.
#guard let mill (first : Bill) : Colony := {tiny with goods := tiny.goods ++ [{name := "yeast"}], stock := tiny.stock ++ first, kinds := {name := "tub", slots := 1, recipes := [{name := "grow yeast", takes := [("yeast",1)], gives := [("yeast",2)]}]} :: tiny.kinds}
  wrong (mill []) == [.blocked "recipe" "grow yeast"] && wrong (mill [("yeast",1)]) == []
#guard wrong {tiny with stock := []} == [.blocked "kind" "oven",.blocked "kind" "shed",.blocked "kind" "big shed"] && wrong (more {name := "pier", homes := 1, on := some "water"}) == [.blocked "kind" "pier"]
#guard wrong {tiny with techs := [{name := "steam", cost := [("coal",1)]}]} == [.unknown "steam" "coal",.blocked "tech" "steam"] && wrong {tiny with needs := [{name := "sleep", falls := 1}]} == [.unserved "sleep"]
#guard wrong {tiny with goods := [{name := "bread"},{name := "wood", limit := some 1},{name := "coin"}]} == [.tooDear "oven" "wood"] && (wrong {tiny with people := [{one with skills := [("bake",0)]}]}).contains (.nobody "bake")
#guard wrong {tiny with events := [{name := "raid", shield := some "walls"}]} == [.bare "raid" "walls"] && wrong {tiny with levers := [{name := "tax", start := 200}]} == [.range "tax"] && (wrong {tiny with span := 0, sites := []}).contains (.range "span")
-- The labor for one person. A person who needs more than a whole tick for bread cannot live here, and without an oven the store ends one day.
def eater (falls : Nat) : Colony := {tiny with needs := [{name := "food", falls}], anywhere := [{fills := [("food",10)], uses := [("bread",1)]}]}
#guard (eater 10).burden one == some 50 && (eater 30).burden one == some 150 && ({eater 10 with kinds := []}).burden one == none && (eater 10).care one == [("food",some 30)]
#guard unbuilt Camp.camp [Camp.g.play idler 0] == ["hut","bushes","lumber yard","kitchen","fence","herb bed"] && unbuilt Camp.camp [Camp.g.play Camp.careful 0] == []

/-! ## A shortage that feeds itself -/

/-- Hungry people do not work, so an empty store never fills again. -/
def spiral : Colony := {tiny with needs := [{name := "food", falls := 20, seek := 90, weight := 60}], people := [{one with breaks := 20}], stock := [("bread",3)], built := [("oven",0)], anywhere := [{fills := [("food",20)], uses := [("bread",1)]}], limit := 60}
#guard let g := spiral.game; let p : Player := {think := fun w d => ([.prefer "bake" (if w.time < 12 then 0 else 5)],d)}
  let r := g.play p 0; r.empty "food" == 53 && r.spirals g == [(0,["food","bread","hands","food"])] && (g.play idler 0).empty "food" == 0

/-! ## The colony with a player of `Lab` and with an own rule around a tick -/

section
open Camp
/-- The game on the shared driver. -/
def shared (seed : Nat) (g : Lab.Party Run (List Order) World := Camp.g.party careful.every) (p : Player := careful) : Lab.Party.Run Run := g.play #[p.lab] (Camp.g.begin_ seed) (.ofSeed seed) Camp.g.rules.limit
-- The driver plays the same games as `play`, tick for tick.
#guard (List.range 4).all fun k => (shared k).state.world.report.notes == (g.play careful k).notes && ((shared k).won == some [0]) == (g.play careful k).won
/-- A curse takes all food each fifth tick. The engine does not know this rule. -/
def cursed : Lab.Party Run (List Order) World := let p := g.party careful.every; {p with step := fun x l => let y := p.step x l; if y.world.time%5 = 0 then {y with world := {y.world with stock := y.world.stock.map fun _ => 0}} else y}
#guard (List.range 4).all fun k => (shared k cursed).won != some [0]
end

end GamelibTest.Colony
