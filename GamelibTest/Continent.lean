import Gamelib.Space.Continent

/-! Tests of large open worlds on a small island: the build of the land, travel with gear, places and quests, the audits, sight, loading and travellers. -/
namespace GamelibTest.Continent
open Gamelib Gamelib.Continent

/-- An island of 2400 by 1600 meters: a flat west, a wall from north to south at 1200 meters, a river in the east and a rock in the sea. -/
def land : Land where
  wide := 2400
  deep := 1600
  forms := [.raise (.area [(200,200),(2000,200),(2000,1400),(200,1400)]) 20 5 10,.raise (.line [(1200,0,100),(1200,1600,100)]) 150,.level (.line [(1000,400,10),(1400,400,10)]) 0 50 60,
    .carve (.line [(1700,1500,4),(1700,100,0)]) 40 0 30 (some 25),.raise (.ball 2250 800 60) 100 8 8]
  covers := [{name := "grass"},{name := "road",walk := 120,ride := 150},{name := "wood",walk := 80,ride := 50,tall := 15,weight := 200}]
  paints := [{cover := "wood",on := some (.ball 600 1000 150)}]
  roads := [{name := "South Road",points := [(400,400),(1900,400)]}]
  zones := [{name := "gate",on := .ball 1200 400 100,opens := ["key"]}]
def mover (held : List String) : Mover :=
  {climbs := if held.contains "hooks" then 20000 else 1500,swims := 0,sail := if held.contains "boat" then 800 else 0,ride := if held.contains "horse" then 900 else 0}
def world_ : Continent where
  land
  regions := [⟨"West",(600,800),1,""⟩,⟨"East",(1800,800),4,""⟩]
  places := [{name := "Harbor",kind := "town",at_ := (300,400),post := true,gains := [("coin",5)]},{name := "Hill Tower",kind := "tower",at_ := (900,1000),tall := 30,grants := ["key"]},
    {name := "Far House",kind := "house",at_ := (1500,400),level := 4,foes := [("wolf",2)],post := true},{name := "Pier",kind := "pier",at_ := (1950,800),siting := .shore 200,dock := true},
    {name := "Rock",kind := "rock",at_ := (2250,800),siting := .high 100,notice := 60}]
  rules := [{make := fun r n => {name := s!"chest {n} of {r.name}",kind := "chest",notice := 50},count := 3,keep := ["grass"]}]
  quests := [{name := "Way East",main := true,steps := [⟨"Hill Tower","Look.",30⟩,⟨"Far House","Knock.",30⟩],grants := ["boat"],gains := [("coin",20)]},
      {name := "Rock",needs := ["boat"],steps := [⟨"Rock","Land.",10⟩],grants := ["end"]}]
  start := "Harbor"
  mover
def world : Continent.World := world_.build
def g : Ground := world.ground
def rebuilt (f : Gamelib.Continent → Gamelib.Continent) : Continent.World := (f world_).build

/-! ## Land -/

#guard g.size = 60*40 && land.issues == []
#guard ({land with paints := [{cover := "ice"}]} : Land).issues == [.unknownCover "ice"]
#guard ({land with cell := 0} : Land).issues.contains .badSize
#guard ({land with roads := [{name := "short",points := [(1,1)]}]} : Land).issues == [.badRoad "short"]
#guard ({land with zones := [{name := "shut",on := .ball 1 1 1,opens := []}]} : Land).issues == [.locked "shut"]
-- The sea is under water, the west is dry, and the river lies under a bridge where the road crosses it.
#guard g.depth (g.at_ 20 20) = 3000 && g.depth (g.at_ 600 600) = 0 && g.made[g.at_ 1700 400]! = 2 && g.made[g.at_ 600 400]! = 1
#guard 5000 ≤ g.height[g.at_ 1200 1000]! && g.height[g.at_ 1200 400]! ≤ 1500
-- A point outside gives the nearest cell, and the middle of a cell lies in it.
#guard g.at_ (-50) 99999 = 39*60 && (List.range g.size).all fun i => let (x,y) := g.middle i; g.at_ x y = i
#guard (Trace.area [(0,0),(10,0),(10,10),(0,10)]).holds 5 5 && !(Trace.area [(0,0),(10,0),(10,10),(0,10)]).holds 15 5 && (Trace.area [(0,0),(10,0),(10,10),(0,10)]).holds 15 5 5
#guard land.shut [] = 1 && land.shut ["key"] = 0

/-! ## Travel -/

-- The gate shuts the only gap in the wall. A key opens it, and hooks lead over the wall.
#guard world.way [] "Harbor" "Far House" == [] && world.way ["key"] "Harbor" "Far House" != [] && world.way ["hooks"] "Harbor" "Far House" != []
def time (held : List String) (a b : String) : Nat := ((world.way held a b).getLast?.map fun (p : Nat × Nat) => p.2).getD never
-- A horse is quicker, and the hill road costs more than the time on flat land.
#guard time ["key","horse"] "Harbor" "Far House" < time ["key"] "Harbor" "Far House"
#guard 1200*1000/480 ≤ time ["key"] "Harbor" "Far House"
-- Only a boat leads to the rock, and it starts at the pier.
#guard time ["key"] "Harbor" "Rock" = never && time ["key","boat"] "Harbor" "Rock" < never && time ["key","boat"] "Pier" "Rock" < time ["key","boat"] "Harbor" "Rock"
-- A way begins at its start with zero and never goes back in time.
#guard let w := world.way ["key"] "Harbor" "Far House"; w.head? == some (world.cell "Harbor",0) && (w.zip (w.drop 1)).all fun (a,b) => a.2 < b.2
/-- A cliff of 60 meters between two flat parts. -/
def cliff : Ground := ({wide := 800,deep := 400,bed := 5,forms := [.raise (.area [(400,-100),(900,-100),(900,500),(400,500)]) 1000 65 65],covers := [{name := "grass"}]} : Land).build
def over (m : Mover) (from_ to : Int × Int) : Option Nat := (cliff.flood m 0 #[] [(cliff.at_ from_.1 from_.2,0)]).time? (cliff.at_ to.1 to.2)
#guard (over {climbs := 12000} (100,200) (700,200)).isSome && over {climbs := 1500} (100,200) (700,200) == none
-- A long fall leads down a wall that is too high for a climb. Without it nobody comes down. A glider also comes down, and never up.
#guard over {climbs := 4000} (700,200) (100,200) == none && (over {climbs := 4000,drop := 7000} (700,200) (100,200)).isSome && over {climbs := 4000,drop := 7000} (100,200) (700,200) == none
#guard (over {climbs := 4000,glide := 1300} (700,200) (100,200)).isSome && over {climbs := 4000,glide := 1300} (100,200) (700,200) == none
-- The search stops at its limit.
#guard (cliff.flood {} 0 #[] [(0,0)] 50).cost.countP (· < never) = 1

/-! ## Places and quests -/

#guard world.issues == [] && world.places.size = 11
#guard world.place "Rock" |>.kind |> (· == "rock")
#guard (rebuilt fun c => {c with start := "Nowhere"}).issues == [.unknown "Nowhere"]
#guard (rebuilt fun c => {c with places := c.places.map fun p => {p with grants := []}}).issues == [.noSource "gate"]
#guard (rebuilt fun c => {c with places := c.places ++ [{name := "Reef",kind := "rock",at_ := (30,30),siting := .flat 100}]}).issues == [.noSite "Reef"]
#guard (rebuilt fun c => {c with quests := c.quests ++ [{name := "Empty",steps := []}]}).issues == [.badQuest "Empty"]
#guard (rebuilt fun c => {c with regions := c.regions ++ [⟨"South",(1000,-5000),1,""⟩]}).issues == [.bareRegion "South"]
#guard (rebuilt fun c => {c with places := c.places ++ [{name := "Rock",kind := "rock",at_ := (900,600)}]}).issues == [.repeated "Rock"]
-- The finds keep their gap and their ground.
#guard (List.range' 5 6).all fun i => g.covers[g.cover[world.spots[i]!]!]!.name == "grass" && (List.range i).all fun k => 120 ≤ g.far world.spots[i]! world.spots[k]!

/-! ## Audits -/

#guard world.lost world.rounds == [] && world.lost (world.rounds ["boat"]) == ["Rock"]
#guard (world.lost (world.rounds ["key"])).contains "Far House"
#guard world.rounds.any (·.held.contains "end")
-- Nobody leaves the rock without a dock.
#guard world.traps ["key"] == [] && world.traps ["key","boat"] == ["Rock"]
def mended : Continent.World := rebuilt fun c => {c with places := c.places.map fun p => if p.name == "Rock" then {p with siting := .shore 100,dock := true} else p}
#guard mended.traps ["key","boat"] == []
#guard world.close 100 == [] && (world.close 100000).length = 55 && (world.crowd 0).1 = 1 && (world.crowd 100000).1 = 11
#guard let l := world.empties ["key"]; !l.isEmpty && l.any (·.2 = 0) && l.all fun (i,_) => g.land i
def atlas : Atlas := world.atlas ["key"]
#guard (atlas.links[world.find "Harbor"]!.lookup (world.find "Hill Tower")).isSome
-- The wall makes a long way between neighbors, and an endless factor finds nothing.
#guard (world.detours atlas 150).any (fun (a,_,_) => a.startsWith "chest") && world.detours atlas 100000 == []
#guard let w := world.way ["key"] "Harbor" "Far House"; let q := (world.quiet w).1; 0 < q && q ≤ (w.getLast?.map fun (p : Nat × Nat) => p.2).getD 0
#guard world.danger 1 (world.way ["key"] "Harbor" "Far House") == (3,"East") && world.danger 4 (world.way ["key"] "Harbor" "Far House") == (0,"")

/-! ## Sight and loading -/

-- The wall hides the tower from the east, and a very high camera sees it.
#guard world.landmarks (world.cell "Harbor") == ["Hill Tower"] && world.landmarks (world.cell "Far House") == [] && world.landmarks (world.cell "Far House") 20000 == ["Hill Tower"]
#guard world.landmarks (world.cell "Harbor") 300 100 == []
#guard world.views[world.find "Harbor"]!.contains (world.find "Hill Tower") && !world.views[world.find "Far House"]!.contains (world.find "Hill Tower")
#guard let l := world.sights (world.way ["key"] "Harbor" "Hill Tower"); l.head?.map (·.1) == some 0 && l.any (·.2.2)
def slow : Stream := {tile := 5,ring := 1,near := 1,rate := 5,budget := 20000}
#guard (world.tiles slow).size = 12*8 && (world.tiles slow).sum = g.cover.foldl (fun n c => n+g.covers[c]!.weight) 0+(world.places.map (·.weight)).sum
#guard let way := world.way ["key","horse"] "Harbor" "Far House"; let t := world.tiles slow; 0 < (world.stream slow t way).late && (world.stream {slow with rate := 100000} t way).late ≤ 9
#guard let t := world.tiles slow; world.stream slow t [] == {} && world.loading slow t 0 < world.loading slow t (world.cell "Hill Tower") && world.loading slow t 0*5 ≤ world.heap slow t 0

/-! ## Detailed maps -/

def detail (up : Float) : Detail :=
  let (x,y) := g.middle (world.cell "Harbor")
  {place := "Harbor",door := ⟨0,0,g.smooth (Float.ofInt x) (Float.ofInt y)/100+up⟩,level := {things := #[g.patch (x,y) 20]}}
#guard world.detailIssues [detail 0] == [] && world.detailIssues [detail 3] == [.offGround "Harbor" 300] && world.detailIssues [{detail 0 with place := "Moon"}] == [.unknown "Moon"]
#guard world.detailIssues [{detail 0 with level := {(detail 0).level with things := #[Blockout.Solid.box "flat" ⟨0,0,0⟩ ⟨0,1,1⟩]}}] == [.badLevel "Harbor"]

/-! ## Travellers -/

def views : Array (List Nat) := world.views
def shelf : Shelf := world.shelf [[],["key"],["key","boat"]]
def person : Traveller := {name := "person",value := fun _ => 100}
def journey (t : Traveller) : Walker := world.travel t views shelf
def names (s : Walker) : List String := s.log.toList.map fun e => world.places[e.place]!.name
#guard shelf.length = 3
-- Somebody who wants only the story takes its three steps in their order and stops at the goal.
#guard names (journey {name := "hurried",knows := true,goal := "end"}) == ["Hill Tower","Far House","Rock"]
-- The trap catches somebody who wants everything. With the dock, this person finishes the whole world.
#guard let s := journey {person with knows := true}; s.over && !s.done.all id && (names s).getLast? == some "Rock"
#guard let s := mended.travel {person with knows := true} mended.views (mended.shelf [[],["key"],["key","boat"]]); s.over && s.done.all id && s.has "coin" = 25 && World.longestWait s*10 ≤ s.time &&
    World.onTheWay s ≤ 100
-- A fight that nobody can win closes the east.
#guard let s := journey {name := "weak",knows := true,goal := "end",fight := fun _ p => if p.foes.isEmpty then some 0 else none}; s.over && !s.held.contains "end" && names s == ["Hill Tower"]
#guard world.worstGap (journey {name := "hurried",knows := true,goal := "end",level := fun _ => 1}) == (3,"Far House")
#guard world.unseenRegions (journey {name := "weak",knows := true,fight := fun _ p => if p.foes.isEmpty then some 0 else none}) == ["East"]
#guard (journey {person with hours := 0}).log.isEmpty
#guard let s : Walker := (default : Walker).gain [("coin",5),("coin",2)]; s.has "coin" = 7 && (s.pay "coin" 9).has "coin" = 0 && ((s.learn ["a"]).learn ["a","b"]).held.length = 2
end GamelibTest.Continent
