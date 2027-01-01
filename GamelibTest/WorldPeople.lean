import Gamelib.World
import Gamelib.World.Rules.PeopleDays
import Gamelib.World.Rules.PeopleNeeds
import Gamelib.World.Rules.PeopleWork
import Gamelib.World.Rules.PeopleMarket
import Gamelib.World.Rules.PeopleGroups
import Gamelib.World.Rules.PeopleTalk
import Gamelib.World.Rules.PeopleCase
import Gamelib.World.Rules.PeopleVotes
import Gamelib.World.Rules.PeopleStates
import Gamelib.World.Rules.PeopleArmies
import Gamelib.World.Rules.PeopleHomes
import Gamelib.World.Rules.PeopleMoney
import Gamelib.World.Rules.PeopleJustice
import Gamelib.World.Rules.PeopleHabits
import Gamelib.World.Rules.PeopleRealm
import Gamelib.World.Rules.PeopleLetter
import Gamelib.World.Rules.PeopleBluff
import Gamelib.World.Rules.Turns

/-! Rules about people: days, needs, work, homes, money, markets, groups, habits, reports, talk, letters, votes, hidden cards, nations and armies.
Each rule has a case that works and a case that it refuses. The last group puts them next to the rules for walking, water, blows, vehicles and trade on a ship under way. The cases are single runs
and no proof about all runs. -/

open Gamelib Gamelib.World Gamelib.World.Rules Gamelib.World.Rules.People Gamelib.World.Rules.Fight Gamelib.World.Rules.Turns
open Blockout (Vec)

private def person (name : String) (at_ : Vec) (side : String := "") (goods : List (String × Nat) := []) (stats : List (String × Float) := []) (meters : List (String × Meter) := []) : Thing where
  name
  side
  goods
  kind := "person"
  mass := 70
  upright := true
  legs := 0.4
  parts := #[{shape := .capsule 0.3 1.4,grip := 0}]
  frame := {at_}
  stats := stats ++ [("walk",5),("swim",2)]
  meters := meters ++ [("health",⟨100,100,0⟩)]
private def head (name : String) (kind : String := "group") (stats : List (String × Float) := []) (goods : List (String × Nat) := []) (ties : List (Id × String × Float) := []) (meters : List
    (String × Meter) := []) : Thing :=
  {name,kind,stats,goods,ties,meters}
private def block (name : String) (at_ size : Vec) (mass : Float := 0) : Thing := {name,mass,frame := {at_},parts := #[{shape := .box size}]}
private def floor : Thing := block "floor" ⟨0,0,-0.5⟩ ⟨200,200,1⟩

private def script (l : List (Float × Order)) : Rule Unit := .of "script" fun w =>
  (l.filter fun (t,_) => w.time ≤ t + 1e-9 && t < w.time + w.tick - 1e-9).toArray.map fun (_,o) => .order o
private def one (w : World) (r : Rule α) (o : Order) (ticks : Nat := 3) : World := World.run (script [(0,o)] ++ r) w ticks
private def get (w : World) (i : Id) : Thing := w.things.getD i {name := ""}
/-- All events of a run. -/
private def log (r : Rule α) (w : World) (ticks : Nat) : Array Event := (World.record r w ticks).2.map (·.2)
private def saw (l : Array Event) (kind : String) (what : String := "") : Bool := l.any fun e => e.kind == kind && (what == "" || e.what == what)
/-- Things without land or bodies, with big ticks. -/
private def map (things : Array Thing) (tick : Float := 1) (seed : Nat := 1) : World := {things,tick,seed,gravity := 0}

/-! ## Days -/

private def seasons : List (Almanac.Season String) := [{name := "warm",days := 1,sky := [("sun",1)]},{name := "cold",days := 1,sky := [("snow",1)]}]
private def year : Calendar where
  start := 6
  week := ["one","two"]
  phases := [("day",6),("night",20)]
  named := [("open",{from_ := 480,to := 1080})]
  almanac := {seasons,week := 2}
private def clock : Thing := head "clock" "clock" [("day",240)]

#guard let w := World.run (calendar year) (map #[clock]) 1
  (get w 0).fact? "phase" == some "day" && (get w 0).fact? "season" == some "warm" && (get w 0).fact? "open" == some "no" && (get w 0).fact? "sky" == some "sun"
#guard let w := World.run (calendar year) (map #[clock]) 50; (get w 0).fact? "open" == some "yes" && hour w == 10.9
#guard let w := World.run (calendar year) (map #[clock]) 200; (get w 0).fact? "season" == some "cold" && (get w 0).fact? "weekday" == some "two" && (get w 0).fact? "sky" == some "snow"
-- Without a calendar nothing happens.
#guard (World.run (calendar year) (map #[head "a"]) 50).things.all (·.facts.isEmpty)
-- The last phase goes on over midnight.
#guard year.phase 2 == "night" && year.phase 6 == "day"

-- People go home at night and to the nearest table by day.
private def plan : List Visit := [{when_ := Ask.hours 20 6,spot := .to "home"},{when_ := Ask.any,spot := .near "table",does := fun _ i j => [{who := i,verb := "sit",target := j}]}]
private def street : World := {things := #[floor,clock,{person "a" ⟨0,0,1⟩ with stats := [("walk",5),("routine",1)],ties := [(3,"home",1)]},block "house" ⟨10,0,0.5⟩ ⟨1,1,1⟩,
    {block "table" ⟨-10,0,0.5⟩ ⟨1,1,1⟩ with stats := [("table",1)]}]}
#guard let w := World.run (walk ++ calendar year ++ routines "plain" 1 plan) street 160; (get w 2).at_.x < -7 && (w.order? 2 "sit").isSome
#guard let w := World.run (walk ++ calendar {year with start := 21} ++ routines "plain" 1 plan) street 160; 7 < (get w 2).at_.x
#guard let w := World.run (walk ++ calendar year ++ routines "plain" 2 plan) street 160; (get w 2).at_.x.abs < 0.1

private def omen : Fate := {name := "storm",who := Ask.stat "town",daily := none,gap := 20,warn := 5,does := fun _ i => [.fill i "health" (-10)]}
#guard let w := World.run (fates "sky" 100 1 [omen]) (map #[person "a" {} "" [] [("town",1)],person "b" {}]) 10; (get w 0).level "health" == 90 && (get w 1).level "health" == 100
#guard saw (log (fates "sky" 100 1 [omen]) (map #[person "a" {} "" [] [("town",1)]]) 3) "omen" "storm"
#guard ((log (fates "sky" 100 1 [{omen with daily := some 0.5,gap := 0,warn := 0}]) (map #[person "a" {} "" [] [("town",1)]]) 2000).filter (·.kind == "fate")).size |> fun n => 8 ≤ n && n ≤ 22
private def wool : List Sway := [{holds := Ask.has "wool",marks := [("walk",2,0)]},{holds := Ask.has "law",marks := [("skill",1,1)],whole := true}]
#guard let w := World.run (sways "goods" wool) (map #[head "red" "state" [] [("law",1)],person "a" {} "red" [("wool",1)],person "b" {} "blue"]) 2
  w.stat 1 "walk" == 10 && w.stat 1 "skill" 1 == 2 && w.stat 2 "walk" == 5 && w.stat 2 "skill" 1 == 1

/-! ## Needs, mood and illness -/

private def full (x : Float := 100) : Meter := ⟨x,100,0⟩
private def hunger : List Need := [{meter := "food",falls := 50,harm := 20}]
#guard let w := World.run (lacks 100 10 hunger) (map #[person "a" {} "" [] [] [("food",full)],person "b" {} "" [] [("falls:food",0)] [("food",full)],person "c" {}]) 100
  (get w 0).level "food" == 50 && (get w 1).level "food" == 100 && (get w 2).level "health" == 100
#guard let w := World.run (lacks 100 10 hunger) (map #[person "a" {} "" [] [] [("food",full 0)]]) 50; (get w 0).level "health" == 90
#guard let w := World.run (moods 100 10 {base := 50,weights := [("food",30)]}) (map #[person "a" {} "" [] [] [("food",full),("mood",full 50)],person "b" {} "" [] [] [("food",full 0),
    ("mood",full 50)]]) 100; (get w 0).level "mood" == 80 && (get w 1).level "mood" == 20
private def flu : Ail := {name := "flu",days := 2,harm := 10,spreads := 0.9,marks := [("walk",0.5,0)],once := true}
private def ward : World := map #[person "a" {} "" [] [] [("ill:flu",⟨2,2,0⟩)],person "b" ⟨1,0,0⟩,person "c" ⟨50,0,0⟩]
#guard let w := World.run (ills 10 1 [flu]) ward 15; w.stat 0 "walk" == 2.5 && ((get w 1).meter? "ill:flu").isSome && ((get w 2).meter? "ill:flu").isNone
#guard let w := World.run (ills 10 1 [flu]) ward 60; ((get w 0).meter? "ill:flu").isNone && (get w 0).count "cured:flu" == 1 && (get w 0).level "health" == 80 && (get w 1).count "cured:flu" == 1

/-! ## Work and payments -/

private def bake : Task := {name := "bake",seconds := 4,place := "oven",seats := 1,uses := [("flour",2)],yields := [("bread",1)],pays := [("coin",3)]}
private def eat : Task := {name := "eat",seconds := 1,takes := [("bread",1)],fills := [("food",40)]}
private def spring : Task := {name := "flow",seconds := 2,who := Ask.stat "well",gives := [("water",1)],self := true}
private def bakery (flour : Nat := 10) : World := map (tick := 0.5) #[{block "oven" {} ⟨1,1,1⟩ with stats := [("oven",1)],goods := [("flour",flour),("coin",50)]},person "a" ⟨1,0,0⟩,
    person "b" ⟨-1,0,0⟩ "" [] [("skill",2)],person "c" ⟨30,0,0⟩]
private def asks (i : Id) (what : String) (target : Option Id := some 0) : Order := {who := i,verb := "do",what,target}
#guard let w := one (bakery) (tasks [bake]) (asks 1 "bake") 12; (get w 0).count "bread" == 1 && (get w 0).count "flour" == 8 && (get w 1).count "coin" == 3 && (get w 0).count "coin" == 47
-- Twice the skill takes half the time. Too little flour, a place that is too far, and a seat that is taken stop the work.
#guard (get (one bakery (tasks [bake]) (asks 2 "bake") 6) 2).count "coin" == 3 && (get (one bakery (tasks [bake]) (asks 1 "bake") 6) 1).count "coin" == 0
#guard (get (one (bakery 1) (tasks [bake]) (asks 1 "bake") 12) 1).count "coin" == 0 && (get (one bakery (tasks [bake]) (asks 3 "bake") 12) 3).count "coin" == 0
#guard let w := World.run (script [(0,asks 1 "bake"),(0,asks 2 "bake")] ++ tasks [bake]) bakery 12; (get w 1).count "coin" == 3 && (get w 2).count "coin" == 0
#guard let w := World.run (tasks [spring]) (map #[{block "well" {} ⟨1,1,1⟩ with stats := [("well",1)]},person "a" {}]) 20; (get w 0).count "water" == 10 && (get w 1).count "water" == 0
-- A computer worker eats when it is hungry and bakes when it is not.
private def hand (food : Float) : World := map (tick := 0.5) #[(get bakery 0),person "a" ⟨1,0,0⟩ "" [("bread",1)] [("worker",1)] [("food",full food)]]
private def jobs := [bake,eat]
#guard (get (World.run (workers jobs ++ tasks jobs) (hand 10) 8) 1).level "food" == 50
#guard let w := World.run (workers jobs ++ tasks jobs) (hand 90) 16; (get w 1).count "bread" == 1 && 3 ≤ (get w 1).count "coin"

private def rent : Due := {name := "rent",every := 10,who := Ask.tied "home",payee := .to "home",bill := [("coin",5)],fails := fun _ i => [.learn i "debt" "yes"]}
private def tax : Due := {name := "tax",every := 10,who := Ask.stat "citizen",payee := .state,part := [("coin",10,0.5)]}
private def flat : World := map #[head "red" "state",{person "a" {} "red" [("coin",30)] [("citizen",1)] with ties := [(0,"home",1)]},{person "b" {} "red" [("coin",3)] with ties := [(0,"home",1)]}]
#guard let w := World.run (dues [rent,tax]) flat 10
  (get w 1).count "coin" == 18 && (get w 0).count "coin" == 12 && (get w 2).count "coin" == 3 && (get w 2).fact? "debt" == some "yes" && (get w 1).fact? "debt" == none
#guard let w := World.run (dues [rent,tax]) flat 9; (get w 1).count "coin" == 30

private def skills : List Unlock := [{name := "wheel",price := fun _ _ _ => [("idea",10)]},{name := "cart",price := Unlock.rising "idea" 10 0.5,needs := Ask.has "wheel",most := 3}]
private def learn (i : Id) (what : String) (target : Option Id := none) : Order := {who := i,verb := "acquire",what,target}
#guard (get (one (map #[person "a" {} "" [("idea",12)]]) (unlocks skills) (learn 0 "wheel")) 0).goods == [("idea",2),("wheel",1)]
#guard (get (one (map #[person "a" {} "" [("idea",12)]]) (unlocks skills) (learn 0 "cart")) 0).goods == [("idea",12)]
#guard let w := World.run (script [(0,learn 0 "cart"),(1,learn 0 "cart"),(3,learn 0 "cart")] ++ unlocks skills) (map #[person "a" {} "" [("idea",40),("wheel",1)]]) 6
  (get w 0).count "cart" == 2 && (get w 0).count "idea" == 15
-- Only somebody with the rank decides for a nation.
private def land (r : Float) : World := map #[head "red" "state" [] [("idea",10)],{person "a" {} "red" with ties := [(0,"member",r)]}]
#guard (get (one (land 3) (unlocks skills) (learn 1 "wheel" (some 0))) 0).count "wheel" == 1 && (get (one (land 1) (unlocks skills) (learn 1 "wheel" (some 0))) 0).count "wheel" == 0
#guard let w := World.run (buyers skills ++ unlocks skills) (map #[head "red" "state" [("buyer",1)] [("idea",100)]]) 60; (get w 0).count "wheel" == 1 && 2 ≤ (get w 0).count "cart"

/-! ## Markets -/

private def shop : Thing := {block "shop" {} ⟨1,1,1⟩ with stats := [("price:rope",4),("pays:rope",2)],goods := [("rope",5),("coin",9)],meters := [("price:rope",⟨4,1000,0⟩)]}
private def buy (n : Float) (verb : String := "buy") : Order := {who := 1,verb,target := some 0,what := "rope",amount := n}
private def street2 (at_ : Vec := ⟨1,0,0⟩) : World := map #[shop,person "a" at_ "" [("coin",20),("rope",1)]]
#guard let w := one street2 (shops) (buy 3); (get w 1).count "rope" == 4 && (get w 1).count "coin" == 8 && (get w 0).count "coin" == 21
#guard (get (one street2 (shops) (buy 6)) 1).count "coin" == 20 && (get (one (street2 ⟨9,0,0⟩) (shops) (buy 1)) 1).count "coin" == 20 &&
    (get (one street2 (shops (needs := fun _ => Ask.has "pass")) (buy 1)) 1).count "coin" == 20
#guard (get (one street2 (shops) (buy 1 "sell")) 1).count "coin" == 22
#guard let w := one street2 (shops (step := 0.1)) (buy 2); ((get w 0).level "price:rope" - 4.8).abs < 1e-9
#guard let w := one street2 (shops (step := 0.1) (back := 1) (every := 10)) (buy 2) 12; (get w 0).level "price:rope" == 4

private def hall : World := map #[head "hall" "market" [("market",1),("cut",0.1)],person "a" {} "" [("rope",10)],person "b" {} "" [("coin",100)],person "c" {} "" [("rope",10)]]
private def put (who : Id) (verb what : String) : Order := {who,verb,what,target := some 0}
-- The best price comes first, the market keeps its cut, and the rest of the order waits.
#guard let w := World.run (script [(0,put 1 "ask" "4 rope for 40 coin"),(1,put 3 "ask" "2 rope for 10 coin"),(2,put 2 "bid" "4 rope for 40 coin")] ++ markets) hall 5
  (get w 2).count "rope" == 4 && (get w 2).count "coin" == 70 && (get w 3).count "coin" == 9 && (get w 1).count "coin" == 18 && (get w 0).count "coin" == 3
#guard let w := World.run (script [(0,put 1 "ask" "4 rope for 40 coin"),(2,put 2 "bid" "4 rope for 36 coin")] ++ markets) hall 5; (get w 2).count "rope" == 0 && (get w 2).count "coin" == 100
#guard saw (log (script [(0,put 1 "ask" "40 rope for 40 coin")] ++ markets) hall 3) "unable"
#guard let w := World.run (script [(0,put 1 "ask" "5 rope for 50 coin"),(2,put 2 "bid" "2 rope for 20 coin")] ++ markets (every := 10)) hall 11; ((get w 0).level "price:rope" - 9.7).abs < 1e-6
private def dealers : World := map #[head "hall" "market" [("market",1)],person "a" {} "" [("rope",20),("coin",50)] [("trader",1)],person "b" {} "" [("coin",500)] [("trader",1)]]
#guard let w := World.run (traders (fun _ _ => [("rope",8)]) (fun _ => 10) (every := 5) ++ markets (lasts := 20) (every := 50)) dealers 400
  (get w 1).count "rope" < 20 && 0 < (get w 2).count "rope" && (get w 1).count "coin" + (get w 2).count "coin" == 550

private def bids (l : List (Float × Id × Float)) := script ((0,{who := 0,verb := "auction",what := "1 map for 10 coin",amount := 10}) :: l.map fun (t,i,x) =>
    (t,{who := i,verb := "raise",target := some 0,amount := x}))
private def room : World := map #[person "a" {} "" [("map",1)],person "b" {} "" [("coin",50)],person "c" {} "" [("coin",20)]]
#guard let w := World.run (bids [(1,1,10),(2,2,15),(3,1,20),(4,2,21)] ++ auctions) room 20; (get w 1).count "map" == 1 && (get w 1).count "coin" == 30 && (get w 0).count "coin" == 20
#guard let w := World.run (bids [(1,1,9)] ++ auctions) room 20; (get w 0).count "map" == 1
-- A late bid makes the auction longer.
#guard (get (World.run (bids [(1,1,10),(9,2,15),(12,1,20)] ++ auctions) room 20) 1).count "map" == 1

/-! ## Groups -/

private def put2 (who : Id) (verb : String) (target : Option Id := none) (what : String := "") (amount : Float := 1) : Order := {who,verb,target,what,amount}
private def three : World := map #[person "a" {} "" [("coin",10)],person "b" {},person "c" {}]
private def club (more : List (Float × Order)) (ticks : Nat := 12) := World.run (script ((0,put2 0 "found" none "club") :: more) ++ groups {cost := [("coin",10)],side := true}) three ticks
#guard let w := club []; w.things.size == 4 && rank w 0 3 == 3 && (get w 0).side == "club" && (get w 0).count "coin" == 0
#guard (World.run (script [(0,put2 1 "found" none "club")] ++ groups {cost := [("coin",10)]}) three 5).things.size == 3
#guard let w := club [(4,put2 0 "invite" (some 1)),(6,put2 1 "enlist" (some 3)),(6,put2 2 "enlist" (some 3))]; rank w 1 3 == 1 && rank w 2 3 == 0
#guard let w := club [(4,put2 0 "invite" (some 1)),(6,put2 1 "enlist" (some 3)),(7,put2 1 "expel" (some 0)),(8,put2 0 "promote" (some 1) "" 2)]; rank w 1 3 == 2 && rank w 0 3 == 3
#guard let w := club [(4,put2 0 "invite" (some 1)),(6,put2 1 "enlist" (some 3)),(8,put2 0 "expel" (some 1)),(9,put2 0 "resign" (some 3))]; (members w 3).isEmpty && (get w 1).side == ""

private def member (name : String) (rank : Float) (likes : List (Id × Float) := []) : Thing := {person name {} with ties := (0,"member",rank) :: likes.map fun (j,x) => (j,"liking",x)}
#guard let w := World.run (unions {every := 5}) (map #[head "a",member "b" 1,member "c" 1 [(1,10)],member "d" 1 [(1,10)]]) 7; rank w 1 0 == 3 && rank w 2 0 == 1
#guard (get (World.run (unions {every := 5,least := 2}) (map #[head "a",member "b" 3]) 7) 0).gone
-- The members like `c` more than their leader, and `c` founds a new group with those.
#guard let w := World.run (unions {every := 5,breaks := 0}) (map #[head "a",member "b" 3,member "c" 1 [(1,-50)],member "d" 1 [(1,-50),(2,40)],member "e" 1 [(1,20)]]) 9
  w.things.size == 6 && rank w 2 5 == 3 && rank w 3 5 == 1 && rank w 4 0 == 1 && rank w 1 0 == 3 && rank w 2 0 == 0

private def rules2 : List Pact := [{axis := "friend",clears := ["foe"]},{axis := "lord",name := "serve",back := 0,state := true},{axis := "peace",there := 1,state := true,truce := 50},
  {axis := "peace",name := "war",there := -1,state := true,alone := true,needs := fun w i j => ((w.thing? i).map (·.tie j "league")).getD 0 == 0},{axis := "league",state := true,broken := 40}]
#guard let w := World.run (script [(0,put2 0 "propose" (some 1) "friend"),(3,put2 1 "propose" (some 0) "friend")] ++ pacts rules2) three 6
  (get w 0).tie 1 "friend" == 1 && (get w 1).tie 0 "friend" == 1
#guard let w := World.run (script [(0,put2 0 "propose" (some 1) "friend"),(3,put2 2 "consent" (some 0) "friend")] ++ pacts rules2) three 6; (get w 0).ties.isEmpty && (get w 2).ties.isEmpty
private def realms : World := map #[head "red" "state" [] [("coin",30)],head "blue" "state" [] [("deed:port",1)],{person "a" {} "red" with ties := [(0,"member",3)]},
    {person "b" {} "blue" with ties := [(1,"member",1)]},
  {block "port" {} ⟨1,1,1⟩ with side := "blue",stats := [("land",1)]}]
private def say2 (l : List (Float × Id × String × Id × String)) := script (l.map fun (t,i,v,j,x) => (t,put2 i v (some j) x))
-- A treaty moves coins and a town in one deal. A member without the rank cannot sign it.
private def terms := "peace with 20 coin for 1 deed:port"
#guard let w := World.run (say2 [(0,2,"propose",1,terms),(3,1,"consent",0,"peace")] ++ pacts rules2 ++ deeds) realms 9; (get w 4).side == "red" && (get w 1).count "coin" == 20 && !w.hostile 2 3
#guard let w := World.run (say2 [(0,2,"propose",1,terms),(3,3,"consent",0,"peace")] ++ pacts rules2 ++ deeds) realms 9; (get w 4).side == "blue" && w.hostile 2 3
#guard let w := World.run (say2 [(0,2,"propose",1,"peace with 90 coin"),(3,1,"consent",0,"peace")] ++ pacts rules2) realms 9; w.hostile 2 3
-- War needs no consent, but a truce stops it for some time, and friends cannot begin one.
private def peace : List (Float × Id × String × Id × String) := [(0,0,"propose",1,"peace"),(1,1,"propose",0,"peace")]
#guard (World.run (say2 (peace ++ [(60,0,"propose",1,"war")]) ++ pacts rules2) realms 63).hostile 2 3 && !(World.run (say2 (peace ++ [(20,0,"propose",1,"war")]) ++ pacts rules2) realms 63).hostile 2 3
#guard let w := World.run (say2 [(0,0,"propose",1,"league"),(1,1,"consent",0,"league"),(4,0,"propose",1,"war"),(6,0,"withdraw",1,"league")] ++ pacts rules2) realms 9
  (get w 0).tie 1 "peace" == 0 && (get w 0).tie 1 "league" == 0 && (get w 1).tie 0 "liking" == -40

-- The usual treaties: a league brings peace, friends cannot attack, and a vassal can attack only its lord.
private def court (l : List (Float × Id × String × Id × String)) := World.run (say2 l ++ pacts treaties) (map #[head "red",head "blue",head "green"]) 20
#guard let w := court [(0,0,"propose",1,"league"),(1,1,"consent",0,"league"),(3,0,"propose",1,"war")]; (get w 0).tie 1 "peace" == 1 && (get w 1).tie 0 "league" == 1
#guard let w := court [(0,0,"propose",1,"serve"),(1,1,"consent",0,"serve"),(3,0,"propose",2,"war"),(4,1,"propose",0,"war")]
  (get w 0).tie 1 "lord" == 1 && (get w 1).tie 0 "lord" == 0 && (get w 0).tie 2 "peace" == 0 && (get w 0).tie 1 "peace" == 1
#guard (get (court [(0,0,"propose",1,"trade"),(1,1,"consent",0,"trade"),(3,0,"propose",1,"war")]) 1).tie 0 "trade" == 0

private def kind : Rule Unit := .of "kind" fun w => #[.event {kind := "help",who := some 0,whom := some 1,at_ := (get w 0).at_}]
#guard let w := World.run (kind ++ regards [{kind := "help",amount := 10,back := 2,daily := 3}] 100) three 20; (get w 1).tie 0 "liking" == 30 && (get w 0).tie 1 "liking" == 6
#guard let w := World.run (kind ++ regards [{kind := "harm",amount := 10}]) three 20; (get w 1).ties.isEmpty
#guard let w := World.run (drifts "near" {every := 1,goal := fun _ _ _ => 50,step := 5,meets := 3}) (map #[person "a" {},person "b" ⟨1,0,0⟩,person "c" ⟨40,0,0⟩]) 20
  (get w 0).tie 1 "liking" == 50 && (get w 0).tie 2 "liking" == 0

private def guest (w : World) (_ : Option Id) : Option Thing := some (person s!"n{w.things.size}" {} "" [] [] [("mood",full 50)])
private def crew (m : Float) : World := map #[person "a" {} "" [] [] [("mood",full m)],{person "b" {} "" [] [] [("mood",full 90)] with ties := [(0,"liking",100)]}]
#guard let w := World.run (crowd {day := 10,every := 10,quits := 1,returns := 0}) (crew 10) 12; away (get w 0) && !away (get w 1) && (get w 0).tie 1 "liking" == 0 && (get w 1).level "mood" == 90
#guard let w := World.run (crowd {day := 10,every := 10,quits := 1,returns := 1}) {crew 10 with things := (crew 10).things.modify 0 fun t => {t with ties := [(1,"liking",100)]}} 12
  away (get w 0) && (get w 1).level "mood" == 80
#guard let w := World.run (crowd {day := 10,every := 10,quits := 1,returns := 1}) {crew 10 with things := (crew 10).things.modify 0 fun t => {t with ties := [(1,"liking",100)]}} 22; !away (get w 0)
#guard let w := World.run (crowd {day := 10,every := 10,quits := 1}) (crew 60) 50; !away (get w 0)
#guard (World.run (crowd {day := 10,every := 10,quits := 0,comes := fun _ => 2,next := guest}) (crew 60) 31).things.size == 8

private def pool (l : List Float) : World := map (l.toArray.map fun x => person "a" {} "" [] [("rating",x)])
private def queue (n : Nat) (at_ : Float := 0) (what : String := "duel") := (List.range n).map fun i => (at_,put2 i "queue" none what)
#guard let w := World.run (script (queue 3) ++ queues [{name := "duel"}]) (pool [1000,1040,1500]) 20
  ((get w 0).fact? "match").isSome && (get w 0).fact? "match" == (get w 1).fact? "match" && (get w 0).fact? "team" != (get w 1).fact? "team" && ((get w 2).fact? "match").isNone
-- The gap grows with the time that somebody has waited.
#guard ((get (World.run (script (queue 2) ++ queues [{name := "duel",grows := 10}]) (pool [1000,1200]) 10) 0).fact? "match").isNone &&
    ((get (World.run (script (queue 2) ++ queues [{name := "duel",grows := 10}]) (pool [1000,1200]) 20) 0).fact? "match").isSome

/-! ## Talk -/

private def talker (name : String) (at_ : Vec) (facts : List (String × String) := []) (stats : List (String × Float) := []) (goods : List
    (String × Nat) := []) : Thing := {person name at_ "" goods stats with facts}
private def say (who : Id) (what : String) (target : Option Id := some 1) : Order := {who,verb := "say",target,what}
private def circle (a : Thing) : World := map #[a,talker "b" ⟨2,0,0⟩,talker "c" ⟨3,0,0⟩ [("knows:thief","d")],talker "d" ⟨90,0,0⟩]
private def knower := talker "a" {} [("knows:thief","d")]
#guard words? "claim thief=c; warm 5 | It was C!" == some ([.claim "thief" "c",.warm 5],"It was C!") && words? "Hello there" == some ([],"Hello there") && words? "claim thief | no" == none
#guard let w := one (circle knower) (talk) (say 0 "claim thief=d | Look at D.")
  (get w 1).fact? "hears:thief" == some "d" && (get w 2).fact? "hears:thief" == none && (get w 0).fact? "said:thief" == some "d"
-- Without a target all in reach hear it.
#guard saw (log (script [(0,say 0 "claim thief=d" none)] ++ talk) (circle knower) 3) "told" && !saw (log (script [(0,say 0 "claim thief=d" (some 3))] ++ talk) (circle knower) 3) "told"
private def reason (a : Thing) (what : String) (m : Manners := {}) : Option String := ((log (script [(0,say 0 what)] ++ talk m) (circle a) 3).find? (·.kind == "unsaid")).map (·.what)
#guard reason knower "claim thief=c" == some "lie" && reason (talker "a" {}) "claim thief=c" == some "ignorant" && reason (talker "a" {} [("knows:thief","d")] [("lies",1)]) "claim thief=c" == none
#guard reason (talker "a" {}) "guess thief=c" == none && reason knower "reveal thief=d" == some "unproved" &&
    reason (talker "a" {} [("knows:thief","d")] [] [("proof:thief",1)]) "reveal thief=d" == none
#guard reason (talker "a" {} [("knows:thief","d"),("said:thief","c")]) "claim thief=d" == some "turned" && reason knower "claim x | Hi" == some "unclear" && reason knower "warm 900" == some "too much"
private def hush : Manners := {secrets := [{key := "thief",spoken := ["Mr. D","stole it"],opens := fun w _ j => 0 < ((w.thing? j).map (·.count "badge")).getD 0}]}
#guard reason knower "claim thief=d" hush == some "secret" && reason knower "I saw that Mr D was there" hush == some "secret" && reason knower "I know nothing." hush == none
-- A phrase matches whole words only, and a hint gets through.
#guard phrase (tidy "You stole  it!") "stole it" && !phrase (tidy "my heart") "art" && reason knower "The one with the fourth letter" hush == none
-- A listener who knows better trusts a liar less, and kind words do not help.
#guard let w := one (circle (talker "a" {} [] [("lies",1)])) (talk) (say 0 "claim thief=b; warm 50" (some 2)); (get w 2).tie 0 "liking" == -20 && (get w 2).fact? "hears:thief" == none
#guard (get (one (circle knower) (talk) (say 0 "warm 50 | You are kind.")) 1).tie 0 "liking" == 5
#guard let w := World.run (script [(0,say 1 "ask thief" (some 2))] ++ talk ++ answers) (map #[head "x",talker "b" {},talker "c" ⟨2,0,0⟩ [("knows:thief","d")] [("answers",1)]]) 5
  (get w 1).fact? "hears:thief" == some "d"
-- A group passes words on to its members.
#guard let w := one (map #[head "a",member "b" 1,member "c" 1,person "d" {}]) (talk) (say 1 "guess x=1" (some 0)); (get w 2).fact? "hears:x" == some "1" && (get w 3).fact? "hears:x" == none

private def theft : Rule Unit := .of "theft" fun w => if w.steps == 1 then #[.event {kind := "steal",who := some 1}] else #[]
private def sees2 : List Witness := [{kind := "steal",learns := fun w e => e.who.map fun i => ("thief",named w i)}]
#guard let w := World.run (theft ++ witnesses sees2) {things := #[floor,person "a" ⟨0,0,1⟩,person "b" ⟨5,0,1⟩,block "wall" ⟨0,5,1⟩ ⟨9,1,4⟩,person "c" ⟨0,9,1⟩]} 4
  (get w 2).fact? "knows:thief" == some "a" && (get w 4).fact? "knows:thief" == none
#guard let w := World.run (rumors {every := 1,about := ["thief"],tells := 1}) (circle knower) 30; (get w 1).fact? "hears:thief" == some "d" && (believes? (get w 3) "thief").isNone
#guard let w := World.run (rumors {every := 1,about := ["x"],tells := 1}) (circle knower) 30; (believes? (get w 1) "thief").isNone
private def lines : List Line := [{text := "one",who := Ask.any,rest := 100},{text := "two",who := Ask.has "hat"}]
#guard let l := log (chatter lines (apart := 5)) (map #[person "a" {},person "b" ⟨2,0,0⟩]) 30; (l.filter (·.kind == "line")).size == 2 && !saw l "line" "two"

/-! ## Evidence -/

private def way (a b : String) : Nat := if a == b then 0 else 10
#guard clashes way [⟨"hall",0,40⟩,⟨"yard",45,60⟩,⟨"yard",70,80⟩] == [(⟨"hall",0,40⟩,⟨"yard",45,60⟩)]
#guard People.chance way [⟨"hall",0,40⟩] "yard" 51 && !People.chance way [⟨"hall",0,40⟩] "yard" 45 && People.chance way [] "yard" 45
/-- Nobody can have been at a place during a stay at another one. -/
example (way : String → String → Nat) (s : Stay) (place : String) (t : Nat) (h : s.place ≠ place) (a : s.from_ ≤ t) (b : t < s.to) : People.chance way [s] place t = false := by
  simp [People.chance,Stay.clash,h]; omega
private def house : World := {things := #[floor,{block "hall" ⟨0,0,0⟩ ⟨1,1,0.1⟩ with stats := [("chamber",3)]},
  {block "yard" ⟨20,0,0⟩ ⟨1,1,0.1⟩ with stats := [("chamber",3)]},person "a" ⟨0,2,1⟩]}
#guard let l := staysOf (get (World.run (script ((List.range 400).map fun n => (1 + n.real/40,{who := 3,verb := "go",aim := ⟨1,0,0⟩})) ++ walk ++ stays) house 240) 3)
  l.map (·.place) == ["hall","yard"] && (clashes (fun _ _ => 1) l).isEmpty
#guard let w := one (map #[talker "a" {} [] [("lies",1)],talker "b" ⟨1,0,0⟩ [("knows:at:a:60","hall")]]) (talk ++ doubts {against := Logic.ways way}) (say 0 "claim at:a:65=yard") 5
  (get w 1).tie 0 "suspect" == 20
#guard let w := one (map #[talker "a" {} [] [("lies",1)],talker "b" ⟨1,0,0⟩ [("knows:at:a:60","hall")]]) (talk ++ doubts {against := Logic.ways way}) (say 0 "claim at:a:90=yard") 5
  (get w 1).tie 0 "suspect" == 0

/-! ## Votes and roles -/

private def council (n : Nat) (stats : List (String × Float) := []) : World := map (#[head "a"] ++ (Array.range n).map fun i => {member s!"m{i+1}" (if i == 0 then 3 else 1) with stats})
private def out_ : Motion := {name := "out",people := true,more := 0.5,does := fun _ _ r => match r.toNat? with | some i => [.learn i "out" "yes"] | none => []}
private def poll (what : String) (l : List (Id × Id)) := script ((0,{who := 1,verb := "convene",target := some 0,what,amount := 10}) :: l.map fun (i,j) =>
    (2,{who := i,verb := "vote",target := some j}))
#guard (get (World.run (poll "out" [(1,3),(2,3),(3,1)] ++ votes [out_]) (council 3) 6) 3).fact? "out" == some "yes"
#guard (World.run (poll "out" [(1,3),(2,1)] ++ votes [out_]) (council 3) 20).things.all fun t => t.fact? "out" == none
-- A stranger and a member without the rank cannot begin or vote.
#guard saw (log (script [(0,{who := 2,verb := "convene",target := some 0,what := "out",amount := 10})] ++ votes [out_]) (council 3) 3) "unable" &&
    !saw (log (script [(0,{who := 2,verb := "convene",target := some 0,what := "out",amount := 10})] ++ votes [out_]) (council 3) 3) "convened"
private def quest : Motion := {name := "quest",words := ["yes","no"],hidden := true,need := some (Motion.fails 1)}
private def cards (l : List (Id × String)) := script ((0,{who := 1,verb := "convene",target := some 0,what := "quest",amount := 10}) :: l.map fun (i,x) => (2,{who := i,verb := "vote",what := x}))
#guard let l := log (cards [(1,"yes"),(2,"no"),(3,"yes")] ++ votes [quest]) (council 3) 6; saw l "voted" "quest=no" && !l.any fun e => e.kind == "vote" && e.who != some 0
#guard saw (log (cards [(1,"yes"),(2,"yes"),(3,"yes")] ++ votes [quest]) (council 3) 6) "voted" "quest=yes"
#guard tally (fun i => if i == 1 then 3 else 1) [(1,"x"),(2,"y"),(3,"y"),(4,"")] == [("x",3),("y",2)]

private def team : List Role := [{name := "wolf",team := "night",count := 2,sees := ["night"]},{name := "seer",team := "day",count := 1},{name := "folk",team := "day"}]
private def dealt := one (council 6) (roles team) {who := 1,verb := "cast",target := some 0}
private def with_ (w : World) (role : String) : List Id := (List.range 7).filter fun i => (get w i).fact? "role" == some role
#guard (with_ dealt "wolf").length == 2 && (with_ dealt "seer").length == 1 && (with_ dealt "folk").length == 3
-- Wolves know each other, and the others know only themselves.
#guard (with_ dealt "wolf").all (fun i => ((get dealt i).facts.filter fun (k,_) => k.startsWith "knows:").length == 2) &&
    (with_ dealt "folk").all fun i => ((get dealt i).facts.filter fun (k,_) => k.startsWith "knows:").length == 1
private def powers : List Power := [{verb := "bite",role := "wolf",deed := .strike 1000,first := 50},{verb := "gaze",role := "seer",deed := .look false,first := 30},
    {verb := "ward",role := "folk",deed := .guard,first := 20,again := false}]
private def dark (w : World) : Bool := w.time < 10
private def night (l : List (Id × String × Id)) : World := World.run (script (l.map fun (i,v,j) => (2,{who := i,verb := v,target := some j})) ++
    nights powers dark) (map #[head "a",{member "b" 1 with facts := [("role","wolf")]},{member "c" 1 with facts := [("role","seer")]},{member "d" 1 with facts := [("role","folk")]}]) 15
#guard (get (night [(1,"bite",3)]) 3).level "health" == 0 && (get (night [(1,"bite",2),(3,"ward",2)]) 2).level "health" == 100 && (get (night [(2,"gaze",1)]) 2).fact? "knows:role:1" == some "wolf"
#guard (get (night [(2,"bite",3)]) 3).level "health" == 100
-- Honest voters use claims: the one who is accused in public goes out.
private def jury := map (#[head "a"] ++ (Array.range 5).map fun i =>
  let t := person s!"m{i+1}" ⟨i.real,0,0⟩ "" [] [("voter",1)]
  {t with ties := [(0,"member",if i == 0 then 3 else 1)],facts := if i == 0 then [("knows:team:4","night")] else []})
#guard let w := World.run (script [(0,say 1 "claim team:4=night | It is 4." none),(3,{who := 1,verb := "convene",target := some 0,what := "out",amount := 10})] ++ talk ++ suspicions ["night"] ++
    voters "out" ["night"] (slips := 0) ++ votes [out_]) jury 15; (get w 4).fact? "out" == some "yes" && (get w 3).fact? "out" == none
-- A whole game by computer players: in the night the wolf strikes and the seer looks, and by day all vote.
private def moon (w : World) : Bool := w.steps % 20 < 10
private def village (seed : Nat) : World := map (seed := seed) (#[head "a"] ++ (Array.range 7).map fun i =>
  let t := person s!"m{i+1}" ⟨i.real,0,0⟩ "" [] [("voter",1),("lies",1)]
  {t with ties := [(0,"member",1)],facts := [("role",["wolf","seer","folk"].getD i "plain"),("team",if i == 0 then "night" else "day")]})
private def gameOf (reach : Float) := schemers powers moon ["night","wolf"] "a" (bluffs := 0) ++ nights powers moon ++ talk {reach} ++ suspicions ["night","wolf"] ++
    voters "out" ["night","wolf"] (least := -1000) ++ mortal ++
  votes [{out_ with more := 0,draw := .chance,does := fun _ _ r => match r.toNat? with | some i => [.remove i] | none => []}] ++
    Rule.of "day" fun w => if w.steps % 20 == 13 then #[.order {who := 0,verb := "convene",target := some 0,what := "out",amount := 5}] else #[]
private def end_ (w : World) : Bool := (w.thing? 1).isNone || (members w 0).size ≤ 2
private def game := gameOf 20
private def won (reach : Float) := (List.range 40).countP fun n => ((World.run (gameOf reach) (village n) 400 end_).thing? 1).isNone
#guard (List.range 40).all fun n => end_ (World.run game (village n) 400 end_)
-- The village wins more often when its members hear each other.
#guard 5 ≤ won 0 && won 0 < won 20 && won 20 < 40
#guard evidence 0.05 0.5 == 0 && 0 < evidence 0.05 0.2 && evidence 0.05 0.8 < 0

/-! ## Nations and armies -/

private def town (name side : String) (at_ : Vec) (people : Float := 3) (food : Nat := 100) : Thing :=
  let t := block name at_ ⟨1,1,1⟩
  {t with side,stats := [("land",1),("supply",10)],goods := [("food",food)],meters := [("people",⟨people,50,0⟩)]}
private def conquer : Rule Unit := .of "conquer" fun w => if w.steps == 5 then #[.side 2 "blue"] else #[]
#guard let w := World.run (conquer ++ deeds) (map #[head "red" "state",head "blue" "state",town "port" "red" {}]) 9; (get w 1).count "deed:port" == 1 && (get w 0).count "deed:port" == 0
#guard let l := log (conquer ++ deeds) (map #[head "red" "state",head "blue" "state",town "port" "red" {}]) 9; saw l "lost" "blue" && saw l "fallen"
#guard let w := World.run (towns 10 1) (map #[town "port" "red" {} 3,town "farm" "red" {} 3 0]) 10; 3 < (get w 0).level "people" && (get w 0).count "food" < 100 && (get w 1).level "people" ≤ 3
#guard let w := World.run (towns 10 1 {revolt := 1}) (map #[{town "port" "red" {} with meters := [("people",⟨3,50,0⟩),("mood",full 10)]},town "farm" "red" {}]) 30
  (get w 0).side == "" && (get w 1).side == "red"

private def crowns (ties : List (Id × Id × String × Float)) : World :=
  let w := map ((#["red","blue","green"].map fun n => head n "state" [] [] [] [("weary",⟨10,100,0⟩)]) ++ #["red","blue","green"].map fun n => person n {} n)
  {w with things := w.things.mapIdx fun i t => {t with ties := ties.filterMap fun (a,b,x,v) => if a == i then some (b,x,v) else none}}
private def strife := say2 [(0,0,"propose",1,"war")] ++ pacts rules2 ++ wars 10 1
-- The friend of the attacked nation joins the war, and the attacker gets tired faster.
#guard let w := World.run strife (crowns [(1,2,"league",1),(2,1,"league",1),(1,2,"peace",1),(2,1,"peace",1),(0,2,"peace",1),(2,0,"peace",1)]) 20; w.hostile 3 5 && !w.hostile 4 5
#guard let w := World.run strife (crowns [(0,2,"peace",1),(2,0,"peace",1),(1,2,"peace",1),(2,1,"peace",1)]) 20
  w.hostile 3 4 && !w.hostile 3 5 && (get w 1).level "weary" < (get w 0).level "weary" && (get w 2).level "weary" < 10

private def family (extra : List (Id × String × Float) := []) : World := map #[head "red" "state" [] [] ((1,"ruler",1) :: extra),
  {name := "a",ties := [(0,"member",3)],meters := [("age",⟨90,200,0⟩)]},{name := "b",ties := [(0,"member",1),(1,"parent",1)],meters := [("age",⟨20,200,0⟩)]},
  {name := "c",ties := [(0,"member",1),(1,"parent",1)],meters := [("age",⟨18,200,0⟩)]}]
private def line : House := {year := 10,every := 10,dies := 1,next := fun _ _ => {name := "child"},crisis := 0,born := 1}
#guard let w := World.run (houses line) (family) 12; (get w 1).gone && (get w 0).tie 2 "ruler" == 1 && (get w 0).tie 1 "ruler" == 0
#guard let w := World.run (houses line) (family [(3,"heir",1)]) 12; (get w 0).tie 3 "ruler" == 1 && (get w 0).tie 2 "ruler" == 0
#guard let w := World.run (houses line) (family) 25; 4 < w.things.size && (get w 4).tie 2 "parent" == 1 && 0 < rank w 4 0
#guard line.risk true false 30 == 0 && line.risk false false 30 == 0.5 && line.risk true false 10 == 0.3

-- Two computer nations: the strong one that hates attacks, and the tired weak one asks for peace and gets it.
private def board (hate : Float) : World := map #[head "red" "state" [("statesman",1)] [] [(1,"liking",hate),(1,"peace",1)] [("weary",⟨0,100,0⟩)],
    head "blue" "state" [("statesman",1)] [("coin",40)] [(0,"peace",1)] [("weary",⟨0,100,0⟩)],
  {town "x" "red" {} with stats := [("land",1),("might",200)]},{town "y" "blue" ⟨50,0,0⟩ with stats := [("land",1),("might",50)]}]
#guard (World.run (rulers {every := 5} ++ pacts rules2) (board (-60)) 12).hostile 2 3 && !(World.run (rulers {every := 5} ++ pacts rules2) (board 0) 12).hostile 2 3
#guard let w := World.run (rulers {every := 5} ++ pacts rules2 ++ wars 10 1 {attacker := 5,defender := 10}) (board (-60)) 75; !w.hostile 2 3 && 0 < (get w 0).count "coin"
#guard opinion 100 (w := board 0) (i := 0) (j := 1) == -4

-- Armies walk over a road around a lake, fight and need food.
private def node (name : String) (at_ : Vec) (to : List Id) : Thing := {name,frame := {at_},ties := to.map (·,"road",1)}
private def troop (name side : String) (at_ : Vec) (stats : List (String × Float) := []) (food : Nat := 50) : Thing := {person name at_ side [("food",food)]
    (("troop",1) :: stats) with kind := "troop"}
private def roads : World := {things := #[floor,node "a" ⟨0,0,1⟩ [2],node "b" ⟨0,20,1⟩ [3],node "c" ⟨20,20,1⟩ [],troop "t" "red" ⟨0,1,1⟩]}
#guard route roads 1 3 == some [1,2,3] && route roads 1 4 == none
#guard let w := World.run (script [(0,{who := 4,verb := "march",target := some 3})] ++ marches ++ walk) roads 220; 12 < (get w 4).at_.y && (get w 4).at_.x < 12
#guard let w := World.run (script [(0,{who := 4,verb := "march",target := some 3})] ++ marches ++ walk) roads 400; ((get w 4).at_ - ⟨20,20,1⟩).length < 2
#guard let w := World.run (script [(0,{who := 4,verb := "march",target := some 3}),(1,{who := 4,verb := "halt"})] ++ marches ++ walk) roads 400; (get w 4).at_.y < 9
#guard let w := World.run (grounds [("wood",[("walk",0.5,0)])]) {things := #[troop "t" "red" {}],areas := #[{name := "w",kind := "wood",at_ := {},size := ⟨9,9,9⟩}]} 2; w.stat 0 "walk" == 2.5
private def field (a b : Vec) (x y : List (String × Float)) : World := {things := #[floor,troop "a" "red" a x,troop "b" "blue" b y]}
#guard let w := World.run (battles ++ mortal) (field ⟨0,0,1⟩ ⟨2,0,1⟩ [("attack",20)] [("attack",10)]) 400; (get w 2).gone && !(get w 1).gone
#guard (get (World.run battles (field ⟨0,0,1⟩ ⟨20,0,1⟩ [] []) 200) 2).level "health" == 100
#guard ({} : Battle).blow 10 10 1 0 false == 30 && ({} : Battle).blow 10 10 0 0 false == 15 && ({} : Battle).blow 10 10 1 2 false == 36
#guard let w := World.run (supplies 10 1) (map #[troop "a" "red" {} [] 0,troop "b" "red" ⟨50,0,0⟩ [] 0,town "x" "red" ⟨52,0,0⟩]) 20
  ((get w 0).level "health" - 76).abs < 1e-6 && (get w 1).level "health" == 100 && (get w 2).count "food" == 98
#guard let w := World.run (generals ++ marches ++ walk) {things := #[floor,troop "a" "red" ⟨0,0,1⟩ [("general",1)],
  town "x" "blue" ⟨15,0,0.5⟩,town "y" "red" ⟨-15,0,0.5⟩]} 360; 12 < (get w 1).at_.x

/-! ## Limits of work, buildings and more market rules -/

-- At most two a day, a harvest that comes later, and a field that feeds one worker well and two slowly.
private def press_ : Task := {name := "press",seconds := 1,gives := [("oil",1)],daily := 2,day := 20}
private def again (k : Task) (n : Nat) (i : Id := 0) := script ((List.range n).map fun t => (t.real*2,asks i k.name none)) ++ tasks [k]
#guard (get (World.run (again press_ 9) (map #[person "a" {}]) 18) 0).count "oil" == 2 && (get (World.run (again press_ 15) (map #[person "a" {}]) 30) 0).count "oil" == 4
private def sow : Task := {name := "sow",seconds := 2,takes := [("seed",1)],gives := [("corn",5)],after := 10}
#guard let r (n : Nat) := get (one (map #[person "a" {} "" [("seed",1)]]) (tasks [sow]) (asks 0 "sow" none) n) 0; (r 8).count "corn" == 0 && (r 8).count "seed" == 0 && (r 15).count "corn" == 5
private def reap : Task := {name := "reap",seconds := 4,place := "oven",gives := [("corn",1)],room := 1}
#guard let r (l : List Id) := World.run (script (l.map fun i => (0,asks i "reap")) ++ tasks [reap]) bakery 12; (get (r [1]) 1).count "corn" == 1 && (get (r [1,2]) 1).count "corn" == 0

-- A town buys buildings. Only one town of the world gets the wonder, and the leader of its state can order it.
private def works : List Unlock := [{name := "mill",price := fun _ _ _ => [("work",5)],needs := Ask.state (Ask.has "wheel")},{name := "tower",price := fun _ _ _ => [("work",5)],only := 1}]
private def towns2 (good : String) : World := map #[head "red" "state" [] [(good,1)],{block "x" {} ⟨1,1,1⟩ with side := "red",goods := [("work",10)]},
  {block "y" {} ⟨1,1,1⟩ with side := "blue",goods := [("work",10)]},{person "a" {} "red" with ties := [(0,"member",3)]}]
#guard (get (one (towns2 "wheel") (unlocks works) (learn 3 "mill" (some 1))) 1).count "mill" == 1 && (get (one (towns2 "x") (unlocks works) (learn 3 "mill" (some 1))) 1).count "mill" == 0
#guard let w := World.run (script [(0,learn 1 "tower"),(0,learn 2 "tower")] ++ unlocks works) (towns2 "x") 4; (get w 1).count "tower" == 1 && (get w 2).count "tower" == 0 &&
  (get w 2).count "work" == 10
#guard (get (one (towns2 "x") (unlocks works) (learn 3 "tower" (some 2))) 2).count "tower" == 0

-- The market holds what an open order needs, takes its post, and gives the rest back.
private def vault : World := {hall with things := hall.things.modify 0 fun t => {t with stats := [("market",1),("cut",0.1),("post",0.05)]}}
private def held (l : List (Float × Order)) (n : Nat) := World.run (script l ++ markets (holds := true) (lasts := 20)) vault n
#guard let w := held [(0,put 1 "ask" "4 rope for 40 coin")] 3; (get w 1).count "rope" == 10  -- the post of 2 coins cannot be paid
#guard let w := held [(0,put 2 "bid" "4 rope for 40 coin")] 3; (get w 2).count "coin" == 58 && (get w 0).count "coin" == 42
#guard let w := held [(0,put 2 "bid" "4 rope for 40 coin")] 30; (get w 2).count "coin" == 98 && (get w 0).count "coin" == 2
#guard let w := held [(0,put 2 "bid" "4 rope for 40 coin"),(3,{who := 2,verb := "recall",target := some 0,what := "rope"})] 6; (get w 2).count "coin" == 98
#guard let w := held [(0,put 2 "bid" "4 rope for 40 coin"),(3,put 1 "ask" "3 rope for 24 coin")] 30
  (get w 2).count "rope" == 3 && (get w 2).count "coin" == 68 && (get w 1).count "coin" == 27 && (get w 0).count "coin" == 5 && (get w 1).count "rope" == 7
#guard let w := held [(0,put 2 "bid" "4 rope for 40 coin"),(3,put 1 "ask" "3 rope for 24 coin"),(5,put 3 "ask" "5 rope for 5 coin")] 30
  (w.things.foldl (fun n t => n + t.count "coin") 0) == 100 && (w.things.foldl (fun n t => n + t.count "rope") 0) == 20 && (get w 0).count "rope" == 0

/-! ## Homes, money and trust -/

private def hut (n : Float) (at_ : Vec := {}) (side : String := "") : Thing := {block "hut" at_ ⟨1,1,1⟩ with side,stats := [("homes",n)]}
private def folk2 (n : Nat) (side : String := "") : Array Thing := (Array.range n).map fun i => person s!"p{i}" ⟨i.real,0,0⟩ side [] [("settler",1)]
#guard let w := World.run (homes) (map (#[hut 2,hut 1 ⟨9,0,0⟩ "red"] ++ folk2 4)) 3; [2,3].all (homeOf? w · == some 0) && [4,5].all (homeOf? w · == none) && roomIn w == 1 && roomIn w "red" == 1
#guard let w := World.run (homes ++ script [] ++ Rule.of "fire" fun w => if w.steps == 5 then #[.remove 0] else #[]) (map (#[hut 2,hut 1 ⟨9,0,0⟩] ++ folk2 1)) 9; homeOf? w 2 == some 1
private def ferry : Arrival := {name := "folk",daily := fun _ => 5,side := "red",home := true,price := some [("coin",5)],next := fun _ n => person s!"n{n}" {} "red" [] [("settler",1)]}
#guard let w := World.run (arrivals 10 1 [ferry] ++ homes) (map #[hut 3 {} "red"]) 40; w.things.size == 4 && roomIn w "red" == 0
#guard let w := World.run (script [(0,{who := 0,verb := "summon",what := "folk"}),(1,{who := 0,verb := "summon",what := "folk"})] ++
  arrivals 10 1 [{ferry with daily := fun _ => 0,home := false,stays := 3}]) (map #[head "red" "state" [] [("coin",7)]]) 4
  w.things.size == 2 && (get w 0).count "coin" == 2
#guard let w := World.run (script [(0,{who := 0,verb := "summon",what := "folk"})] ++
    arrivals 10 1 [{ferry with daily := fun _ => 0,home := false,stays := 3}]) (map #[head "red" "state" [] [("coin",7)]]) 9; (get w 1).gone
-- A bad mood for long enough makes somebody leave, and the town loses fame.
private def sad (m : Float) : World := map #[{head "red" "state" with meters := [("fame",full 50)]},person "a" {} "red" [] [] [("mood",full m)]]
private def patience : Endure := {name := "sad",who := fun w i => (w.thing? i).any (0 < ·.legs),holds := Ask.below "mood" 20,seconds := 5,does := fun _ i =>
  [.event {kind := "departed",who := some i},.remove i]}
private def leaving (m : Float) (n : Nat) := World.run (endures "a" 1 [patience] ++ fames 0.5) (sad m) n
#guard !(get (leaving 10 4) 1).gone && (get (leaving 10 4) 1).level "since:sad" == 4 && (get (leaving 10 8) 1).gone && (get (leaving 10 8) 0).level "fame" == 30 && !(get (leaving 30 20) 1).gone
-- A goal that somebody must hold, and the best score at the end.
private def throne (at_ : Nat) : Rule Unit := .of "throne" fun w => if w.steps == at_ then #[.deal [⟨some 0,none,"crown",1⟩]] else #[]
private def reign : Endure := {name := "crown",holds := Ask.has "crown",seconds := 6,does := fun _ i => [.event {kind := "won",who := some i}]}
#guard saw (log (endures "a" 1 [reign] ++ throne 9) (map #[person "a" {} "" [("crown",1)]]) 20) "won" && !saw (log (endures "a" 1 [reign] ++ throne 4) (map #[person "a" {} "" [("crown",1)]]) 20) "won"
#guard ((log (deadline 5 Ask.any fun w i => ((get w i).count "coin").real) (map #[person "a" {} "" [("coin",3)],person "b" {} "" [("coin",7)]]) 20).filter (·.kind == "won")).map (·.who) == #[some 1]
-- Machines break and get repaired, and goods rot.
private def mend : Task := {name := "mend",seconds := 2,place := "broken",takes := [("iron",1)],does := fun _ _ j => (j.toList.map fun j => .stat j "broken" none)}
private def oven2 : World := map #[{block "oven" {} ⟨1,1,1⟩ with stats := [("oven",1),("breaks",1)]},person "a" ⟨1,0,0⟩ "" [("iron",1)]]
#guard let w := World.run (wears 10 10 ["oven"]) oven2 14; (get w 0).base "broken" == 1 && w.stat 0 "oven" == 0
#guard let w := World.run (wears 10 10 ["oven"] ++ script [(12,asks 1 "mend")] ++ tasks [mend]) oven2 18; (get w 0).base "broken" == 0 && w.stat 0 "oven" == 1 && (get w 1).count "iron" == 0
#guard let w := World.run (wears 10 10 ["oven"]) {oven2 with things := oven2.things.modify 0 fun t => {t with stats := [("oven",1)]}} 40; w.stat 0 "oven" == 1
#guard let w := World.run (rots 10 1 [{good := "fish",part := 0.5,into := some "dirt"}]) (map #[person "a" {} "" [("fish",1000),("iron",9)] [("cap:iron",4)],
  person "b" {} "" [("fish",1000)] [("rot",0)]]) 11
  430 < (get w 0).count "fish" && (get w 0).count "fish" < 570 && (get w 0).count "fish" + (get w 0).count "dirt" == 1000 && (get w 1).count "fish" == 1000 && (get w 0).count "iron" == 4

private def bank (rate : Float := 0.1) (back : Float := 0) : Loan := {every := 10,rate,back,grace := 2,fails := fun _ i _ => [.learn i "broke" "yes"]}
private def lender : World := map #[head "bank" "bank" [("credit",50)] [("coin",100)],person "a" {} "" [("coin",1)]]
private def borrow (n : Float) (verb : String := "borrow") : Order := {who := 1,verb,target := some 0,amount := n}
#guard let w := one lender (loans bank) (borrow 40); (get w 1).count "coin" == 41 && (get w 1).count "debt:bank" == 40 && (get w 0).count "coin" == 60
#guard (get (one lender (loans bank) (borrow 51)) 1).count "coin" == 1
#guard let w := World.run (script [(0,borrow 40),(12,borrow 99 "repay")] ++ loans bank) lender 15; (get w 1).count "debt:bank" == 3 && (get w 1).count "coin" == 0 && (get w 0).count "coin" == 101
#guard let w := World.run (script [(0,borrow 40),(1,{who := 1,verb := "give",target := some 0,what := "coin",amount := 41})] ++ trade ++ loans bank) lender 25
  (get w 1).fact? "broke" == some "yes" && (get w 1).count "debt:bank" == 49

private def honest (x : Float) : World := map #[person "a" {} "" [("rope",3)],person "b" ⟨1,0,0⟩ "" [("coin",9)] [("honest",x)]]
private def trust (x : Float) (n : Nat) := World.run (script [(0,{who := 0,verb := "entrust",target := some 1,what := "3 rope for 5 coin"})] ++ promises (patience := 10) ++ debtors ++
  regards [{kind := "cheated",amount := -40},{kind := "honored",amount := 10}]) (honest x) n
#guard let w := trust 1 15; (get w 0).count "coin" == 5 && (get w 1).count "rope" == 3 && (get w 0).tie 1 "liking" == 10
#guard let w := trust 0 15; (get w 0).count "coin" == 0 && (get w 1).count "rope" == 3 && (get w 0).tie 1 "liking" == -40 && (get w 1).fact? "owes:0" == some ""

private def over (l : List (Float × Float)) : Rule Unit := .of "end" fun w => (l.filter fun (t,_) => w.time == t).toArray.map fun (_,x) => .event {kind := "over",who := some 0,amount := x}
private def purse_ (l : List (Float × Float)) : Nat := (get (World.run (over l ++ incomes {win := 30,loss := [14,19,24],ease := 1,most := 100}) (map #[head "red",person "a" {} "red",
  person "b" {} "blue"]) 12) 1).count "coin"
#guard purse_ [(0,1)] == 14 && purse_ [(0,1),(2,1)] == 33 && purse_ [(0,1),(2,1),(4,0)] == 63 && purse_ [(0,1),(2,1),(4,0),(6,1)] == 82 && purse_ [(0,0),(2,0),(4,0),(6,0)] == 100

/-! ## Reports, habits and relations -/

private def court2 (crime : Nat) : Justice := {guilty := fun _ i => i == crime,finds := 1,errs := 0,bars := 5}
private def accuse (l : List (Float × Id × Id)) := script (l.map fun (t,i,j) => (t,{who := i,verb := "report",target := some j,what := "theft"}))
private def four : World := map #[person "a" {},person "b" {},person "c" {},person "d" {}]
#guard let w := World.run (accuse [(0,0,3),(1,1,3)] ++ justice (court2 3)) four 4; w.stat 3 "act" 1 == 0 && w.stat 0 "act" 1 == 1
#guard let l := log (accuse [(0,0,3),(1,0,3),(2,0,3)] ++ justice (court2 3)) four 6; !saw l "punished"  -- one reporter counts once
#guard let l := log (accuse [(0,0,3),(1,1,3)] ++ justice (court2 3)) four 12; saw l "punished" "theft" && saw l "freed"
-- Two wrong reports in a row, and nobody hears these reporters any more.
#guard let l := log (accuse [(0,0,2),(1,1,2),(3,0,2),(4,1,2),(6,0,3),(7,1,3)] ++ justice (court2 3)) four 12; (l.filter (·.kind == "cleared")).size == 2 && !saw l "punished"
#guard !saw (log (accuse [(0,0,3),(1,1,3)] ++ justice {court2 3 with most := 0}) four 6) "punished"
private def angry : World := {four with things := four.things.mapIdx fun i t => if i < 2 then {t with stats := ("reporter",1) :: t.stats,ties := if i == 1 then [(0,"liking",80)] else []} else t}
private def theft2 : Rule Unit := .of "theft" fun w => if w.steps == 1 then #[.event {kind := "cheated",who := some 3,whom := some 0}] else #[]
#guard saw (log (theft2 ++ accusers {kinds := ["cheated"],mob := 1} ++ justice (court2 3)) angry 9) "punished" &&
  !saw (log (theft2 ++ accusers {kinds := ["cheated"]} ++ justice (court2 3)) angry 9) "punished"

private def style_ (name plan : String) (ties : List (Id × String × Float) := []) : Thing := {person name {} with facts := [("build",plan)],ties}
private def best_ (_ : World) (_ : Id) (s : String) : Float := if s == "good" then 10 else 5
private def look : Fashion := {key := "build",every := 1,worth := best_,looks := 1,error := 0}
#guard let w := World.run (fashions look) (map #[style_ "a" "bad" [(1,"liking",10)],style_ "b" "good",style_ "c" "bad"]) 3; (get w 0).fact? "build" == some "good" &&
  (get w 2).fact? "build" == some "bad"
-- A channel learns from one follower and teaches another one. Somebody loyal stays.
#guard let w := World.run (fashions look) (map #[style_ "channel" "bad",style_ "b" "good" [(0,"guide",1)],style_ "c" "bad" [(0,"guide",1)]]) 5; (get w 2).fact? "build" == some "good"
#guard let w := World.run (fashions {look with loyal := 9}) (map #[style_ "channel" "bad",style_ "b" "good" [(0,"guide",1)],style_ "c" "bad" [(0,"guide",1)]]) 5; (get w 2).fact? "build" == some "bad"

private def seeker (ties : List (Id × String × Float)) : Thing := {person "s" {} "" [] [("joiner",1)] with ties}
private def clubs (free : Float) : World := map #[head "a" "group" [("free",free)],head "b" "group" [("free",free)],member "c" 3,{member "d" 3 with ties := [(1,"member",3)]},
  {member "e" 1 with ties := [(1,"member",1)]},seeker [(0,"member",1)]]
private def size_ (w : World) (_ g : Id) : Float := (members w g).size.real
#guard let w := World.run (joiners {every := 2,worth := size_} ++ groups) (clubs 1) 9; rank w 5 1 == 0 && rank w 5 0 == 1  -- both have two members
#guard let w := World.run (joiners {every := 2,worth := fun w i g => size_ w i g + if g == 1 then 5 else 0} ++ groups) (clubs 1) 9; rank w 5 1 == 1 && rank w 5 0 == 0
#guard let w := World.run (joiners {every := 2,worth := fun w i g => size_ w i g + if g == 1 then 5 else 0} ++ groups) (clubs 0) 9; rank w 5 0 == 1
#guard perk 2 3 "group" (clubs 1) 5 == 3 && perk 1 3 "group" (clubs 1) 5 == 2
-- A group that is too small goes into the one with the most friends, and a member who is away falls out.
#guard let w := World.run (unions {every := 2,merge := 3}) (map #[head "a" "group" [] [("coin",5)],head "b",member "c" 3 [(4,1)],{member "d" 3 with ties := [(1,"member",3)]},
  {member "e" 1 with ties := [(1,"member",1)]},{member "f" 1 with ties := [(1,"member",1)]}]) 5; (get w 0).gone && rank w 2 1 == 1 && (get w 1).count "coin" == 5 && (members w 1).size == 4
#guard let w := World.run (unions {every := 2,drops := Ask.knows "away" "yes"}) (map #[head "a",member "c" 3,{member "d" 1 with facts := [("away","yes")]}]) 4; (members w 0).size == 1

private def bond (x : Float) (n : Nat) : Rule Unit := .of "bond" fun w => if w.steps == n then #[.tie 0 1 "liking" x] else #[]
#guard let w := World.run (bond 25 0 ++ levels "liking" [10,20,30] 5) three 4; (get w 0).tie 1 "level:liking" == 2
#guard let r (x : Float) := (get (World.run (bond 25 0 ++ Rule.of "fall" (fun w => if w.steps == 5 then #[.tie 0 1 "liking" x] else #[]) ++
  levels "liking" [10,20,30] 5) three 9) 0).tie 1 "level:liking"
  r (-8) == 2 && r (-12) == 1
-- In one scene, kind deeds can raise a relation by 15 at most.
#guard (get (World.run (kind ++ regards [{kind := "help",amount := 10}] 100 (rise := 15)) three 20) 1).tie 0 "liking" == 15
#guard let w := World.run (crowd {day := 10,every := 10,quits := 1,leaves := fun _ i => [.deal [⟨some i,some 1,"hat",1⟩]]}) {crew 10 with things := (crew 10).things.modify 0 fun t =>
  {t with goods := [("hat",1)]}} 12
  (get w 1).count "hat" == 1

/-! ## Turns and deals in a talk, and letters -/

-- The words and the deal come together. An order that is not listed is no part of a talk.
private def sellers : World := map #[{talker "a" {} with goods := [("rope",1)]},{talker "b" ⟨1,0,0⟩ with goods := [("coin",5)]}]
#guard let w := World.run (script [(0,say 0 "warm 3; do offer 1 rope for 4 coin | For you only four."),(3,say 1 "do accept | Fine." (some 0))] ++ talk ++
  trade) sellers 7; (get w 1).count "rope" == 1 && (get w 0).count "coin" == 4
#guard reason (talker "a" {}) "do punch | Ha!" == some "forbidden" && (Act.read? "do say x").isNone
#guard (get (one (circle knower) (talk) (say 0 "feel -3 | Hm.")) 0).tie 1 "liking" == -3
-- One speaks after the other by a scene of turns.
private def table2 : World := map #[talker "a" {},talker "b" ⟨1,0,0⟩,scene "each talk" [0,1] [] [("by","said")]]
private def words2 (l : List (Float × Id × String)) := (log (script (l.map fun (t,i,s) => (t,say i s (some (1-i)))) ++ turns ++ talk) table2 30).filterMap fun e => if e.kind == "said" ||
  e.kind == "unsaid" then some (e.who,e.what) else none
#guard words2 [(5,1,"Me first."),(8,0,"No."),(12,0,"And more."),(16,1,"Yes.")] == #[(some 1,"turn"),(some 0,"No."),(some 0,"turn"),(some 1,"Yes.")]
-- Everybody can tell where a belief comes from.
#guard let w := one (circle knower) (talk) (say 0 "claim thief=d"); source? (get w 1) "thief" == some "0" && source? (get w 0) "thief" == some "own" && source? (get w 3) "thief" == none
#guard let w := World.run (theft ++ witnesses sees2) {things := #[floor,person "a" ⟨0,0,1⟩,person "b" ⟨5,0,1⟩]} 4; source? (get w 2) "thief" == some "saw"

private def json (s : String) : Lean.Json := (Lean.Json.parse s).toOption.getD .null
private def answer (to words : String) (acts : List (String × String × String)) : Lean.Json := .mkObj [("to",to),("words",words),
  ("acts",.arr (acts.map fun (k,t,v) => .mkObj [("kind",.str k),("topic",.str t),("value",.str v)]).toArray)]
private def letter (to words : String) (acts : List (String × String × String)) : Option String := (Letter.read (circle knower) 0 (answer to words acts)).toOption.map (·.what)
#guard letter "b" "It was D." [("claim","thief","d"),("warm","","0")] == some "claim thief=d | It was D."
-- A stranger, a hidden second act, and an unknown act are errors.
#guard (letter "d" "Hi" []).isNone && (letter "b" "Hi" [("claim","x","1; warm 9")]).isNone && (letter "b" "Hi" [("kill","b","")]).isNone && (Letter.read (circle knower) 0 (json "{}")).toOption.isNone
#guard let w := circle knower
  ((Letter.read w 0 (answer "" "D!" [("claim","thief","d")])).toOption.map (one w talk)).any fun w => believes? (get w 1) "thief" == some "d"
-- A view holds the own knowledge and nothing of the others.
#guard let s := (Letter.view (circle knower) 1).compress; !s.contains "thief" && s.contains "\"c\"" && !s.contains "\"d\"" && (Letter.view (circle knower) 0).compress.contains "thief"
#guard !(Letter.view (circle knower) 0 (hide := ["thief"])).compress.contains "thief" && (Letter.schema ["b"]).compress.contains "claim"
#guard ((Letter.readVote (council 3) 1 0 (json "{\"vote\":\"m2\"}")).toOption.map (·.target)) == some (some 2) && (Letter.readVote (council 3) 1 0 (json "{\"vote\":\"m9\"}")).toOption.isNone
#guard ((Letter.people (json "[{\"name\":\"a\",\"facts\":{\"knows:x\":\"1\"},\"liking\":{\"b\":-5}},{\"name\":\"b\",\"goods\":{\"coin\":3}}]")).toOption.any fun l => l.size == 2 &&
  (get (map l) 0).tie 1 "liking" == -5 && (get (map l) 1).count "coin" == 3)
#guard (Letter.people (json "[{\"name\":\"a\",\"liking\":{\"c\":1}}]")).toOption.isNone && (Letter.people (json "[{\"name\":\"a\",\"role\":\"x\"}]")).toOption.isNone

/-! ## Possible roles, and claims about cards -/

private def deal_ : List Role := [{name := "wolf",team := "night",count := 2},{name := "seer",team := "day",count := 1},{name := "folk",team := "day"}]
#guard (casts deal_ [1,2,3,4,5,6]).length == 60 && (casts deal_ [1,2,3,4,5,6] (most := 59)).isEmpty
#guard let l := (casts deal_ [1,2,3,4,5,6] fun i r => i != 1 || r.name == "folk").map fun x => ((1 : Float),x); (chanceOf l 2 ["night"] - 0.4).abs < 1e-9 && chanceOf l 1 ["night"] == 0
-- Two accuse the same one: it becomes more suspect, and the two a little less than by chance alone.
private def thinkers : World := map (#[head "a"] ++ (Array.range 6).map fun i => {person s!"m{i+1}" ⟨i.real,0,0⟩ "" [] [("thinker",1)] with ties := [(0,"member",1)],facts := [("role",
  if i == 0 then "folk" else "x")]})
private def thought := World.run (script [(0,say 2 "guess team:4=night" none),(0,say 3 "guess team:4=night" none)] ++ talk {reach := 20} ++ deductions deal_ ["night"]) thinkers 5
#guard let s (i : Id) := (get thought 1).tie i "suspect"; 0 < s 4 && s 2 < s 5 && s 5 < s 4 && s 5 < 0

private def cardsIn (l : List String) : List (String × Nat) := (l.eraseDups).map fun c => (s!"card:{c}",l.count c)
private def moves : List Ploy := [{verb := "tithe",card := "duke",stops := ["duke"],does := fun _ i _ => [.deal [⟨none,some i,"coin",3⟩]]},
  {verb := "earn",does := fun _ i _ => [.deal [⟨none,some i,"coin",1⟩]]},
  {verb := "rob",card := "thief",aims := true,stops := ["thief","guard"],does := fun w _ j => j.toList.map fun j => .deal [⟨some j,some 1,"coin",min 2 ((get w j).count "coin")⟩]},
  {verb := "strike",price := [("coin",7)],aims := true,costs := true,must := some ("coin",10)},{verb := "swap",card := "clerk",swap := 2}]
private def cardTable (a b : List String) (coins : Nat := 2) (stats : List (String × Float) := []) (seed : Nat := 1) : World :=
  map (seed := seed) #[{head "ring" with goods := cardsIn ["duke","duke","clerk","guard"]},
  {person "a" {} "" (("coin",coins) :: cardsIn a) stats with ties := [(0,"member",1)]},{person "b" {} "" (("coin",2) :: cardsIn b) stats with ties := [(0,"member",1)]}]
private def play_ (w : World) (l : List (Float × Id × String × Option Id × String)) (n : Nat := 12) := World.run (script (l.map fun (t,i,v,j,x) => (t,put2 i v j x)) ++ ploys moves (wait := 3)) w n
private def hand_ (w : World) (i : Id) : Nat := (cardsOf (get w i)).foldl (fun n (_,k) => n + k) 0
-- Nobody doubts, so a lie works. A doubt costs the liar a card, and a wrong doubt costs the other one.
#guard (get (play_ (cardTable ["guard"] ["clerk"]) [(0,1,"tithe",none,"")]) 1).count "coin" == 5
#guard let w := play_ (cardTable ["guard","guard"] ["clerk"]) [(0,1,"tithe",none,""),(1,2,"doubt",some 1,"")]; (get w 1).count "coin" == 2 && hand_ w 1 == 1 && (get w 1).count "shown:guard" == 1
#guard let w := play_ (cardTable ["duke","guard"] ["clerk","clerk"]) [(0,1,"tithe",none,""),(1,2,"doubt",some 1,"")]; (get w 1).count "coin" == 5 && hand_ w 1 == 2 && hand_ w 2 == 1 && hand_ w 0 == 4
#guard let w := play_ (cardTable ["thief"] ["guard"]) [(0,1,"rob",some 2,""),(1,2,"block",some 1,"guard")]; (get w 1).count "coin" == 2
#guard let w := play_ (cardTable ["thief","thief"] ["clerk","clerk"]) [(0,1,"rob",some 2,""),(1,2,"block",some 1,"guard"),(2,1,"doubt",some 2,"")]; (get w 1).count "coin" == 4 && hand_ w 2 == 1
#guard let w := play_ (cardTable ["duke"] ["clerk"] 12) [(0,1,"tithe",none,""),(5,1,"strike",some 2,"")]; (get w 1).count "coin" == 5
#guard let w := play_ (cardTable ["clerk","duke"] ["guard"]) [(0,1,"swap",none,"")]; hand_ w 1 == 2 && hand_ w 0 == 4
#guard let w := play_ (cardTable ["clerk"] ["guard"]) [(0,1,"rob",none,""),(1,2,"doubt",some 1,"")]; hand_ w 1 == 1 && hand_ w 2 == 1
#guard (holdsOne 4 2 2 - 5/6).abs < 1e-9 && holdsOne 4 0 2 == 0 && holdsOne 4 4 1 == 1
-- Computer players take their best move, and the one who sees all copies of a card doubts it for sure.
private def copies : List (String × Nat) := [("duke",3),("guard",2),("clerk",2),("thief",2)]
private def minds (bluffs doubts : Float) : Bluffer := {copies,bluffs,doubts,worth := fun _ _ p _ => if p.verb == "tithe" then 3 else if p.verb == "earn" then 1 else 0}
#guard let l := log (bluffers moves (minds 0 0) ++ ploys moves (wait := 2)) (cardTable ["duke"] ["clerk"] (stats := [("bluffer",1)])) 9; saw l "carried" "tithe" &&
  1 < (l.filter (·.kind == "claims")).size
#guard saw (log (script [(0,put2 1 "tithe")] ++ bluffers moves {minds 0 0.25 with worth := fun _ _ _ _ => 0} ++
  ploys moves (wait := 2)) ((fun w : World => {w with things := w.things.modify 2 fun t => {t with stats := [("bluffer",1)]}}) (cardTable ["guard"] ["duke","duke","duke"])) 9) "doubted"

-- A whole game in turns by computer players ends with one owner of cards, and no card gets lost.
private def turnsOf (n : Nat) : World :=
  let w := cardTable ["duke","guard"] ["thief","clerk"] (stats := [("bluffer",1)]) (seed := n)
  {w with things := w.things.push (scene "each move" [1,2] [] [("by","carried,countered,foiled")])}
private def rival : Bluffer := {copies := [("duke",3),("guard",2),("clerk",2),("thief",1)],worth := fun _ _ p _ => if p.verb == "strike" then 9 else if p.verb == "tithe" then
  3 else if p.verb == "rob" then 2 else 1}
private def last_ (w : World) : Bool := [1,2].countP (fun i => 0 < hand_ w i) ≤ 1
#guard (List.range 10).all fun n =>
  let w := World.run (bluffers moves rival ++ ploys moves (wait := 2) ++ turns) (turnsOf n) 600 last_
  last_ w && w.things.foldl (fun n t => n + t.goods.foldl (fun n (g,k) => if g.startsWith "card:" || g.startsWith "shown:" then n + k else n) 0) 0 == 8

/-! ## A realm that grows, and the fog of war -/

private def camp : Founding := {next := fun _ _ => {town "new" "" {} with meters := [("people",⟨1,50,0⟩)]}}
private def wagon (mind : String := "") : Thing := {troop "w" "red" ⟨0,0,1⟩ [("settler",1)] with facts := [("mind",mind)]}
#guard let w := one {things := #[floor,wagon]} (foundings camp) {who := 1,verb := "settle",what := "home"}; (get w 1).gone && (w.find? "home").any fun i => (get w i).side == "red" &&
  (get w i).level "people" == 1
#guard (one {things := #[floor,wagon,town "x" "blue" ⟨9,0,0⟩]} (foundings camp) {who := 1,verb := "settle",what := "home"}).find? "home" == none
#guard let w := World.run (settlers "auto" 30 (fun _ _ => [⟨15,0,1⟩,⟨-12,0,1⟩,⟨60,0,1⟩]) (fun _ _ p => p.x) ++ foundings camp ++ marches ++
  walk) {things := #[floor,wagon "auto",town "x" "blue" ⟨70,0,0⟩]} 300
  (get w 1).gone && (lands w "red").size == 1 && (lands w "red").all fun i => 11 < (get w i).at_.x && (get w i).at_.x < 19
#guard let w := one realms (claims [("coin",10)]) {who := 2,verb := "demand",target := some 4}; (get w 0).fact? "claim:port" == some "yes" && (get w 0).count "coin" == 20
#guard (get (one realms (claims [("coin",10)]) {who := 3,verb := "demand",target := some 4}) 1).facts.isEmpty
private def kin : World := map #[head "red" "state" [("statesman",1)] [] [(1,"ruler",1)],{person "a" {} with stats := [("might",3)],ties := [(0,"member",3)]},
  {person "b" {} with stats := [("might",1)],ties := [(0,"member",1),(1,"parent",1)]},{person "c" {} with stats := [("might",5)],ties := [(0,"member",1),(1,"parent",1)]},person "d" {} "red"]
#guard (get (one kin (heirs) {who := 0,verb := "entitle",target := some 2}) 0).tie 2 "heir" == 1 && (get (one kin (heirs) {who := 2,verb := "entitle",target := some 2}) 0).tie 2 "heir" == 0
#guard (get (World.run (heirs (some fun w i => w.stat i "might") 2) kin 4) 0).tie 3 "heir" == 1
#guard let w := World.run (reigns [("might","attack",10)]) kin 2; w.stat 4 "attack" 1 == 31 && w.stat 0 "attack" == 30 && w.stat 3 "attack" == 0
#guard let (l,_) := inherit (get kin 1) (get kin 3) ["might"] 0 {state := 5}; l.all fun (_,x) => x == 3 || x == 4 || x == 5
-- A nation knows foreign land only after a look, and the map stays old when the land changes later.
private def coast (x : Float) : World := {things := #[floor,head "red" "state",troop "a" "red" ⟨x,0,1⟩ [("sight",20),("general",1)],town "y" "blue" ⟨15,0,0.5⟩]}
#guard ((charted? (get (World.run (maps) (coast 0) 60) 1) 3).any fun (p,side,_,_) => p.x == 15 && side == "blue") && (charted? (get (World.run (maps) (coast (-20)) 60) 1) 3).isNone
#guard let w := World.run (maps ++ Rule.of "jump" fun w => if w.steps == 50 then #[.place 2 {at_ := ⟨-60,0,1⟩},.side 3 "green"] else #[]) (coast 0) 90; (charted? (get w 1) 3).any fun (_,side,_,
  t) => side == "blue" && t ≤ 2
#guard (get (World.run (maps ++ generals (fog := true) ++ marches ++ walk) (coast 0) 400) 2).at_.x > 5 &&
  (get (World.run (maps ++ generals (fog := true) ++ marches ++ walk) (coast (-20)) 400) 2).at_.x < -19
-- On a small planet, the way to somebody leads along the ground and not through it.
private def planet : World := {things := #[person "a" ⟨21,0,0⟩,person "b" ⟨0,0,21⟩],gravity := 0,wells := [{at_ := {},radius := 20}]}
#guard let d := steer planet 0 ⟨0,0,21⟩; d.x.abs < 1e-9 && 0.99 < d.z

/-! ## One world -/

-- Three sides on a ship under way: the captain drives, one person buys at the shop on the deck and talks, two enemies fight until a treaty of their nations, and a passenger pays for the trip by
-- work. The sea and the ship need no line in any rule for people.
private def hull : Thing where
  name := "ship"
  side := "red"
  mass := 20000
  frame := {at_ := ⟨0,0,0.5⟩}
  parts := #[{shape := .box ⟨14,6,2⟩}]
  stats := [("seats",1),("engine",30000),("rudder",60000),("draft",1),("price:rope",4),("oven",1)]
  goods := [("rope",9),("flour",20),("coin",50)]
private def punch : Attack := {verb := "punch",amount := 10,reach := 1,knock := 0,stop := 0}
private def trip : World := {
  things := #[head "red" "state",head "blue" "state",head "green" "state",hull,person "a" ⟨-5,0,2.5⟩ "red",person "b" ⟨0,1,2.5⟩ "blue" [("coin",20)],
    person "c" ⟨1.2,1,2.5⟩ "green" [] [] [("food",full)],clock]
  areas := #[{name := "sea",kind := "water",at_ := ⟨0,0,-20⟩,size := ⟨400,400,40⟩,density := 1000,drag := 0.3}]}
private def crewOrders := script ([(0,{who := 4,verb := "board",target := some 3}),(1,{who := 5,verb := "buy",target := some 3,what := "rope",amount := 2}),
    (1,{who := 6,verb := "do",target := some 3,what := "bake"}),
  (2,{who := 5,verb := "say",target := some 6,what := "guess port=north | Land is north."}),(6,{who := 5,verb := "offer",target := some 6,what := "1 rope for 2 coin"}),
    (7,{who := 6,verb := "accept",target := some 5}),
  (8,{who := 5,verb := "punch",aim := ⟨1,0,0⟩}),(9,{who := 1,verb := "propose",target := some 2,what := "peace"}),(9.5,{who := 2,verb := "consent",target := some 1,what := "peace"}),
    (11,{who := 5,verb := "punch",aim := ⟨1,0,0⟩})] ++
  (List.range 400).map fun n => (1 + n.real/40,{who := 4,verb := "go",aim := ⟨1,0,0⟩}))
private def both := walk ++ fluid ++ strikes [punch] ++ ride ++ trade ++ mortal
private def folk := calendar year ++ lacks 240 1 hunger ++ tasks [bake] ++ shops ++ talk ++ groups {} ++ pacts rules2 ++ deeds ++ wars 240 1 ++ markets ++ stays ++ battles ++ supplies 240 1 ++
unlocks skills ++ homes ++ arrivals 240 1 [ferry] ++ fames ++ endures "a" 1 [patience] ++ wears 240 1 ["oven"] ++ rots 240 1 [] ++ loans bank ++ promises ++ debtors ++
  incomes {win := 1,loss := [1]} ++ justice (court2 0) ++
accusers {kinds := []} ++ fashions look ++ joiners {every := 1,worth := size_} ++ levels "liking" [10] ++ foundings camp ++ claims [] ++ heirs ++ reigns [] ++ maps ++
  deductions deal_ ["night"] ++ ploys moves
private def sailed := World.run (crewOrders ++ both ++ folk) trip 500
#guard 5 < (get sailed 3).at_.x && [5,6].all fun i => 1 < (get sailed i).at_.z && ((get sailed i).at_ - (get sailed 3).at_).length < 6
#guard (get sailed 5).count "rope" == 1 && (get sailed 5).count "coin" == 14 && (get sailed 6).count "coin" == 1 && (get sailed 6).count "rope" == 1 && (get sailed 3).count "bread" == 1
-- One blow before the peace hits. The blow after it does nothing.
#guard (get sailed 6).level "health" == 90 && !sailed.hostile 5 6 && sailed.hostile 4 5 && (get sailed 6).fact? "hears:port" == some "north" && (get sailed 6).level "food" < 100
-- The order of the rules in the list does not matter.
#guard let w := World.run (folk ++ both ++ crewOrders) trip 500; w.things.map (·.goods) == sailed.things.map (·.goods) && (get w 3).at_.x == (get sailed 3).at_.x
-- Somebody who falls off the ship swims and cannot buy any more.
#guard let w := World.run (script [(4,{who := 5,verb := "buy",target := some 3,what := "rope"})] ++ both ++
    folk) {trip with things := trip.things.modify 5 fun t => {t with frame := {at_ := ⟨0,15,0⟩}}} 200; (get w 5).count "rope" == 0 && (get w 5).count "coin" == 20
